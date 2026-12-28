"""Verify the LF checkout against the distribution manifest."""
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re

ROOT = Path(__file__).resolve().parents[1]


def verify():
    rows = (ROOT/"MANIFEST.sha256").read_text(encoding="utf8").splitlines()
    found = set()
    for line in rows:
        match = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9._/-]+)", line)
        if not match:
            raise ValueError("Malformed digest line")
        sig, path = match.groups()
        target = ROOT / PurePosixPath(path)
        if path in found or path == "MANIFEST.sha256" or target.resolve().relative_to(ROOT).as_posix() != path:
            raise ValueError("Invalid or repeated path")
        if not target.is_file() or sha256(target.read_bytes()).hexdigest() != sig:
            raise ValueError("Content mismatch for " + path)
        found.add(path)
    if not {"README.md", "paper/main.pdf", "lean/verify.log", "audit/results.txt"} <= found:
        raise ValueError("Missing core files")
    print("SHA-256 matched for", len(found), "listed files")


if __name__ == "__main__":
    verify()
