"""Run the exact checks and compare their output with the shipped transcript."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def run():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    output = []
    for name in ("geometry", "levels", "descent", "cover", "normal", "fibres", "decic", "scroll",
                 "construction", "frontier", "twosided", "flags",
                 "rational", "spectrum", "exponential", "inputs", "orbits", "frequency", "first", "poles", "regular", "fields", "odd", "prime", "joint",
                 "positive", "nine", "degree18", "digits", "deep", "invariants", "marked", "supply", "steps", "factors", "conormal",
                 "octic", "partner", "equivalent", "classbound", "analytic", "classgroups",
                 "density", "layers", "norms", "triples", "inertia", "sections", "capitulation", "transfer", "least",
                 "places", "capacities", "which", "ramified", "detection",
                 "optimum", "dyadic", "binary", "realclasses", "moving", "twoplaces", "laws",
                 "twins", "tables",
                 "branch", "agreement", "statements"):
        result = subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", "-c",
                                 f"import sys,runpy;sys.path.insert(0,'.');"
                                 f"runpy.run_path('{name}.py',run_name='__main__')"],
                                cwd=HERE, encoding="utf8", capture_output=True)
        if result.returncode or result.stderr:
            raise RuntimeError(result.stderr + result.stdout)
        output.append(result.stdout)
    return "".join(output)


if __name__ == "__main__":
    report = run()
    print(report, end="")
    if report != (HERE/"results.txt").read_text(encoding="utf8"):
        raise RuntimeError("Different transcript")
    print("Transcript matched")
