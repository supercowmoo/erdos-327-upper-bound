# Checking the theorem

Use an unprivileged Linux account and the official Lean distribution pinned in
[lean-toolchain](lean-toolchain), commit `f0762daa887268d43a6198ba4c4eed7f8e3ad59b`.
Elan can select it from this file. The project has no package dependencies.
A source build uses only the compiler distribution's own prebuilt libraries.

```bash
bash verify.sh
```

The script uses a temporary directory, ignores existing project objects, and
builds Challenge and Solution with Lake. It pins the short statement by SHA-256,
checks the comparison configuration and scans the proof files for unfinished
proofs. It exports both declarations using the target list for this Lean
release, runs `#print axioms`, then invokes `lake comparator` on those exports.
Comparator compares the statements, checks the permitted axioms and runs
a fresh `leanchecker --from-export`. A separate Python check reads the proof
root and axiom declarations from the Solution export. The only accepted axioms
are propext, Classical.choice and Quot.sound. The script prints PASS only
after all stages succeed. A failed run exits nonzero. Consult the preceding
diagnostic to distinguish a resource or setup failure from a rejected proof.

The statement module follows the Palomar template with one deliberate
`sorry`. Its only purpose is to give Comparator an independent target. Solution
does not import Challenge. No such placeholder occurs in the proof development.
For development, `LEAN_NUM_THREADS=3 lake build` alone checks elaboration but
omits comparison and fresh replay. Lower the thread count on a smaller machine.

**Restricted Linux containers.** The default script runs the kernel under
Comparator's Bubblewrap sandbox. On a trusted local checkout where user
namespaces are unavailable, an explicit alternative is

```bash
bash verify.sh --local-exports
```

This uses the same exports and checks, passing `--inadvisably-no-sandbox`
only to the export comparison. It gives up process isolation. Both variants
compile the local source outside the Comparator sandbox. Use a separate
sandbox for unfamiliar code. The normal command for a fully sandboxed
Comparator build is `LEAN_NUM_THREADS=3 lake comparator` in a clean checkout.

## Provenance and registry status

The proof was ported to Lean's module system from the private, verified
source archive with SHA-256
`64ddaa67a5f07846da16e3b4cb4110e0ef58b941e57a1951fae8db8870bac363`.
Its statement was repackaged to quantify over the extremal function and
specify both attainment and maximality without importing any local definition
into Challenge. The original data archive is identified in formalization.yaml.
All witnesses used by the proof are committed as Lean source. The search tools,
private research files, prior proof exports and caches are unnecessary for replay.

## Palomar preflight

The [manual workflow](.github/workflows/preflight.yml) invokes the
[full pinned pipeline](https://github.com/PalomarRegistry/PalomarSubmission/tree/063828e4d5a13cb3a5f7a5f853b3c320e2d980dc)
on the selected commit. It is restricted to the public main branch of
`supercowmoo/erdos-327-upper-bound` and requires the responsible author or
maintainer to dispatch it. A push does not start the workflow. Private
repositories are excluded.

Local checks do not establish registration or run Palomar's hosted workflow,
rendering or editorial review. See the [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/248e2df9927bb3af9d2c7f6fa92f31b62dbd559f/CONTRIBUTING.md).
The workflow performs mechanical preflight only. No submission or registration
is automated.
