"""Small independent guards. The actual proof check is Lake Comparator's kernel replay."""
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = "Doubled327.upperBound"
ALLOW = {"propext", "Quot.sound", "Classical.choice"}
CHALLENGE = "a1358e79eee29927ec2fcd28b5aa388539ac73388cca655ea734f1dbc0ef16bc"


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def sources():
    config = json.loads(Path("comparator.json").read_text())
    require(config == dict(challenge_module="Challenge", solution_module="Solution",
                           theorem_names=[ROOT], definition_names=[],
                           permitted_axioms=["propext", "Quot.sound", "Classical.choice"]),
            "Unexpected comparison or axiom policy")
    statement = Path("Challenge.lean").read_bytes().replace(b"\r\n", b"\n")
    require(hashlib.sha256(statement).hexdigest() == CHALLENGE, "Challenge changed")
    files = list(Path(".").rglob("*.lean"))
    require(len(files) == 275, "Incomplete or unexpected source tree")
    for path in files:
        data = path.read_bytes()
        require(not path.is_symlink() and data.startswith(b"module"), str(path))
        require(data.count(b"\n") + int(not data.endswith(b"\n")) <= 10000, str(path))
        if path != Path("Challenge.lean"):
            require(not re.search(rb"\b(sorry|admit|axiom|sorryAx|native_decide|ofReduceBool)\b", data),
                    f"Forbidden proof token in {path}")
    print("Pinned statement, configuration and proof sources checked")


def audit_export():
    names = {0: ""}
    axioms, roots = [], []
    with open("Solution.ndjson", "rb") as stream:
        for line in stream:
            if not line.startswith((b'{"in":', b'{"axiom":', b'{"thm":')):
                continue
            r = json.loads(line)
            if "in" in r:
                node = r.get("str") or r["num"]
                prefix = names[node["pre"]]
                names[r["in"]] = (prefix + "." if prefix else "") + str(node.get("str", node.get("i")))
            elif "axiom" in r:
                axioms.append(names[r["axiom"]["name"]])
            elif names[r["thm"]["name"]] == ROOT:
                roots.append(r["thm"])
    require(len(roots) == 1 and "value" in roots[0], "Missing proof of " + ROOT)
    require(sorted(axioms) == sorted(ALLOW), f"Unexpected exported axioms {axioms}")
    print("Solution export contains the proved root and exactly the three standard axioms")


if __name__ == "__main__":
    {"sources": sources, "export": audit_export}[sys.argv[1]]()
