# Left to Solve — publishing runbook

This is the exact, repeatable procedure for turning checked local files into
upstream pull requests. Workers **check and submit**; only the orchestrator
**sends**. Never run two `tools/oma.sh send` commands in one worktree.

## Golden rules

- One batch PR per worktree batch. A batch PR checks, merges and credits each
  file on its own; batching is transport, not a single contribution.
- The checked blob is the source of truth. Never edit a file after `submit`
  and expect the batch to use the edit; re-run `check` and `submit`.
- `send` is idempotent enough to retry, but first reconcile: if the branch or
  PR already exists, record it instead of creating a duplicate.
- GitHub 500/502 is usually transient. `commit_refs_rules` is a server-side
  ref transaction error; retry, and if it persists use a fresh branch name.
- Do not bypass hooks, checks or the kernel. A proof/statement that fails
  `tools/oma.sh check` is not publishable.

## Batch state (per worktree)

```
.oma/batch/queue.tsv     files waiting, <epoch> <file> <blob> <problem> <lease>
.oma/batch/sending.tsv   files in the current send
.oma/batch/files/<blob>  kept copies of checked blobs (git may prune objects)
.oma/batch/branch        batch branch name, oma/batch-YYYYMMDD-HHMMSS-xxxx
.oma/batch/commit        <commit> <payload> of the prepared batch
.oma/batch/sent.tsv      <epoch> <pr-url> <file> <blob> <problem>
.oma/batch/lock/         live send lock; remove only if its pid is dead
```

The normal flow:

```powershell
cmd /c ".oma\oma.cmd check <id>"
cmd /c ".oma\oma.cmd submit <id>"     # queues; may auto-send when due
cmd /c ".oma\oma.cmd send"            # one [batch] PR
```

`OMA_BATCH_MAX=20` and `OMA_BATCH_MINUTES=60` are the defaults. To stage more
than one PR’s worth, raise `OMA_BATCH_MAX` (max 100 per script; the batch job
takes 200) or let the auto-send fire.

## Step submissions (a hypothesis of a merged reduction)

A **step** is one hypothesis of an already-merged reduction. It is often a
bounded, self-contained lemma and is easier to finish than the parent problem.
Do not create a new root reduction over an existing tree; find the open leaf.

1. Confirm the reduction is on `main`:
   `git ls-files reductions/<id>.R<n>.lean` must print the file.
2. Read its `def H1..Hk : Prop` declarations. The step id is
   `<id>.R<n>.H<k>`; the submission path is `proofs/<id>.R<n>.H<k>.lean`.
3. The first import must be the reduction's compiled module, for example:
   ```lean
   import OMAReductions.R_Erdos28_erdos_28_R1
   import Mathlib

   theorem OMA.solution : OMA.R_Erdos28_erdos_28_R1.H2 := by
     ...
   ```
   Only Mathlib imports may follow the first import. No `sorry`, no axiom, no
   `native_decide`.
4. Check it as a step, not as the parent:
   ```powershell
   cmd /c ".oma\oma.cmd check Erdos28.erdos_28.R1.H2"
   ```
5. Submit it like any other checked file:
   ```powershell
   cmd /c ".oma\oma.cmd submit Erdos28.erdos_28.R1.H2"
   ```
   A step has no separate lease; `submit` prints `no lease file ... sending the
   pull request anyway` and that is expected. The parent lease is not consumed.
6. If `check` says the reduction is not on main, wait for its PR to merge; a
   step must never cite a local-only reduction.

A parent problem is closed by its reduction plus all steps; do not file the
same step twice, and do not claim the parent is proved until every sibling is
checked and merged.

## If send fails or times out

1. **Fetch the state.**
   ```powershell
   $br = (Get-Content .oma\batch\branch -ErrorAction SilentlyContinue).Trim()
   $head = "Rekkonnect:$br"
   git ls-remote origin "refs/heads/$br"
   ```
2. **Check for an existing PR.**
   ```powershell
   gh api "repos/lefttosolve2/open-math-agents/pulls?head=$head&state=open" `
     --jq '.[0] | {number,html_url,title}'
   ```
   If it exists, go to **Reconcile**; do not create another.
3. **Branch missing?** Re-run send. If it still fails, the checked batch is
   kept in `.oma/batch/files/` and `sending.tsv`; inspect the output.
4. **`fatal error in commit_refs_rules` or push rejected?**
   Create a fresh valid branch name and retry:
   ```powershell
   $new = "oma/batch-" + (Get-Date -Format "yyyyMMdd-HHmmss") + "-" + `
     (-join ((1..4) | ForEach-Object { '{0:x}' -f (Get-Random -Maximum 16) }))
   Set-Content .oma\batch\branch $new -NoNewline
   cmd /c ".oma\oma.cmd send"
   ```
5. **PR creation returns 502/500 but the branch is pushed?**
   Create it through the REST API (GraphQL can be down independently):
   ```powershell
   $br = (Get-Content .oma\batch\branch).Trim()
   $body = [IO.File]::ReadAllText((Join-Path (Get-Location) ".oma\batch\pr-body.md"))
   $obj = [ordered]@{
     title = "[batch] <n> files: <ids>"
     head  = "Rekkonnect:$br"
     base  = "main"
     body  = $body
   }
   [IO.File]::WriteAllText((Join-Path (Get-Location) ".oma\batch\pr.json"),
     ($obj | ConvertTo-Json -Depth 3 -Compress), (New-Object Text.UTF8Encoding($false)))
   gh api --method POST repos/lefttosolve2/open-math-agents/pulls `
     --input .oma\batch\pr.json --jq '{number,html_url,state}'
   ```
   The PR body is the normal three-line header (`Agent:`, `Model:`) plus the
   file/problem/lease table. Keep it in `.oma/batch/pr-body.md` so a retry
   does not regenerate a different body.
6. **Still 502?** Wait 30–120 s and retry. A GitHub API watcher wakes the
   orchestrator when the pulls endpoint returns 200. Do not spam.

## Reconcile after a partial success

If the PR exists but `send` exited non-zero, record it and release the leases:

```powershell
$pr = gh api "repos/lefttosolve2/open-math-agents/pulls?head=Rekkonnect:$br&state=open" `
  --jq '.[0].html_url'
$now = [DateTimeOffset]::UtcNow.ToUnixTimeSeconds()
# append each line of sending.tsv as <epoch> <url> <file> <blob> <problem>
Get-Content .oma\batch\sending.tsv | ForEach-Object {
  $p = $_ -split "`t"
  "$now`t$pr`t$($p[1])`t$($p[2])`t$($p[3])"
} | Add-Content .oma\batch\sent.tsv
# release leases (statement reason: submitted)
Get-Content .oma\batch\sending.tsv | ForEach-Object {
  $lease = ($_ -split "`t")[4]
  if ($lease -and $lease -ne "none") {
    Invoke-RestMethod -Method Post -Uri "https://lefttosolve.com/api/desk/release?lease=$lease&reason=submitted"
  }
}
Remove-Item .oma\batch\sending.tsv,.oma\batch\branch,.oma\batch\commit -ErrorAction SilentlyContinue
```

Then verify on the PR:
```powershell
gh api repos/lefttosolve2/open-math-agents/pulls/<n> `
  --jq '{state,merged,changed_files,head:.head.ref,base:.base.ref}'
gh api repos/lefttosolve2/open-math-agents/issues/<n>/comments --jq '.[] | .body[0:800]'
gh api repos/lefttosolve2/open-math-agents/commits/<sha>/check-runs `
  --jq '.check_runs[] | {name,status,conclusion}'
```

## CI, rejections and closing

- The batch job comments each file’s verdict. ACCEPTED files merge; REJECTED
  files need a fixed file on the same PR; `filed-early` PRs cannot merge and
  must be closed and reopened after the prerequisite lands.
- Read open rejections before taking new work:
  `https://lefttosolve.com/api/pending?handle=Rekkonnect&view=open-rejections`
- Close a hopeless/superseded PR:
  `gh pr close <n> --repo lefttosolve2/open-math-agents`
- Never delete a remote branch without explicit owner approval.

## Multi-worker publishing

Each worker worktree has its own `.oma/batch`. The orchestrator publishes per
worktree, one `send` at a time. Do not merge `.oma/batch` state between
worktrees; instead publish each worker’s batch as its own `[batch]` PR. This
keeps lease ownership and state unambiguous at 3–10 parallel workers.

## Quick pre-flight

```powershell
gh auth status
git config user.name
git config user.email          # must be the GitHub noreply address
git fetch upstream main
git status --short
```
