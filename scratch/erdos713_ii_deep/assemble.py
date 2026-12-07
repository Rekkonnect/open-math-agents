import io, os, re
base = r"C:\Users\kalfa\source\repos\.worktrees\erdos713-ii-deep\scratch\ii_deep"
files = ["Theta33Copy.lean", "Count.lean", "Upper.lean", "Main.lean"]
imports = [
    "import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1",
    "import OMAReductions.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H1_R1",
    "import Mathlib",
]
body = []
for f in files:
    text = open(os.path.join(base, f), encoding="utf-8").read()
    lines = text.splitlines()
    # drop import lines and blank-only first block
    lines = [l for l in lines if not l.startswith("import ")]
    # drop the namespace opening and the final end Theta33
    text = "\n".join(lines)
    text = text.replace("namespace Theta33\n", "", 1)
    # remove the last occurrence of "end Theta33"
    idx = text.rfind("end Theta33")
    if idx >= 0:
        text = text[:idx] + text[idx+len("end Theta33"):]
    body.append(text)
out = "\n".join(imports) + "\n\n/-! Verified special case of Erdős 713(ii): the theta graph with three paths of length three has exponent 4/3. -/\n\nnamespace Theta33\n\n" + "\n\n".join(body) + "\n\nend Theta33\n"
open(os.path.join(base, "Theta33Final.lean"), "w", encoding="utf-8", newline="\n").write(out)
print("wrote", len(out), "bytes")
