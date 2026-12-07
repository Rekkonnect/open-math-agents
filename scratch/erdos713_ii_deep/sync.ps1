$src = "C:\Users\kalfa\source\repos\.worktrees\erdos713-ii-deep\scratch\ii_deep"
$dst = "C:\Users\kalfa\source\repos\open-math-agents\.oma\formal-conjectures\ThetaDev"
New-Item -ItemType Directory -Force $dst | Out-Null
$utf8 = New-Object System.Text.UTF8Encoding($false)
$mods = @("Theta33Copy", "Count", "Upper", "Main")
Get-ChildItem $src -Filter "*.lean" | ForEach-Object {
  $text = [IO.File]::ReadAllText($_.FullName)
  foreach ($m in $mods) {
    $text = $text -replace ("(?m)^import " + $m + "$"), ("import ThetaDev." + $m)
  }
  [IO.File]::WriteAllText((Join-Path $dst $_.Name), $text, $utf8)
}
Write-Output "synced"
