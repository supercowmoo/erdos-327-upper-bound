# An upper bound for the doubled condition in Erdős problem 327

Let $f_2(N)$ be the maximum size of a subset of $\{1,\ldots,N\}$ with
$a+b\nmid 2ab$ for all **distinct** members $a,b$. For all sufficiently large $N$,

$$10^{12} f_2(N) < 714953479244 N, \qquad
\limsup_{N\to\infty} f_2(N)/N \le 0.714953479244.$$

The first inequality holds uniformly for every admissible set. The second
condition of [Erdős 327](https://www.erdosproblems.com/327) asks whether
$f_2(N)=o(N)$. The positive-density lower bound of
[Will Sawin](https://arxiv.org/abs/2607.15419), also proved by
[Donald Della Pietra](https://github.com/donalddellapietra/erdos-327-proof/tree/a7201442f71af90a8e7b930f993c8eec69f685cf), addresses that qualitative question.
The present bound improves the doubled upper bounds cited below. We make
no claim to have solved the original problem, determined the density or
established global priority.

[Challenge.lean](Challenge.lean) states the entire theorem in Lean core.
[Solution.lean](Solution.lean) proves it from [273 modules](D327), including all
numerical witnesses. [PROOF.md](PROOF.md) explains the argument, compression and
rounding. No search program, private archive or external library is needed.

## Verify

On Linux with [Lean v4.38.0-rc2](https://github.com/leanprover/lean4/releases/tag/v4.38.0-rc2)
on PATH, Bash, Python 3 and functional Bubblewrap user namespaces, run

```bash
bash verify.sh
```

Expect **PASS Doubled327.upperBound** and exit code 0. Any failure exits nonzero.
Budget roughly 20–35 minutes on four CPUs with 16 GiB RAM and 8 GiB free
temporary space. [Verification details](VERIFY.md) cover restricted containers,
the intentional statement placeholder, trust assumptions and Palomar preflight.

## Context

* [Yu Leon Liu](https://github.com/leon2k2k2k/Rethlas/blob/622bc663d4212333ade4c4802af1db3da92262c0/research/erdos/erdos_327/writeup.tex#L216-L236)
  reports 0.7630 for the doubled case. See also the
  [discussion](https://www.erdosproblems.com/forum/thread/327) and
  [proof claims](https://www.erdosproblems.com/forum/thread/327/proof-claims).
* Svyable's [joint Lean theorem](https://github.com/Svyable/500/blob/a540b9fb83c0014013efa5b0a5afc70600a6273c/novel/erdos-327-double-cover/Audit.lean)
  `Erdos327.density_ceilings` gives 0.737265 for the doubled case.
  The separate [grid script](https://github.com/Svyable/500/blob/a540b9fb83c0014013efa5b0a5afc70600a6273c/novel/erdos-327-double-cover/verify-grid.sh)
  sets 0.728907 for [the generated Lean theorem](https://github.com/Svyable/500/blob/a540b9fb83c0014013efa5b0a5afc70600a6273c/novel/erdos-327-double-cover/grid.py#L144-L151)
  `SmoothTransfer.Grid2.density`. The [prime-class notes](https://github.com/Svyable/500/blob/e60b9c958e7ea8b3a88c5f734a7757458ab47434/novel/erdos-327-layers/README.md)
  distinguish that grid from their first-condition result.
* Svyable's [larger computation](https://github.com/Svyable/500/blob/a540b9fb83c0014013efa5b0a5afc70600a6273c/novel/erdos-327-double-cover/README.md#larger-computational-bounds)
  reports 0.726486, approximately 0.726485220026 from the
  [integer totals](https://github.com/Svyable/500/blob/a540b9fb83c0014013efa5b0a5afc70600a6273c/novel/erdos-327-double-cover/CheckTotals.lean).
  It includes an unformalized tail and is described as pending independent
  review. These comparisons are dated 24 December 2026. We inspected
  the sources without independently replaying their proofs or full computation.

The method combines smooth layers and multiplier classes with integral and
fractional clique certificates. It checks a new collection of witnesses and
their aggregate effect on the doubled upper bound.

## Attribution and license

[supercowmoo](https://github.com/supercowmoo) directed the research and
is the responsible repository maintainer. The name is a GitHub handle.
AI agents produced and verified the Lean proof, wrote the checks and prepared
the documentation. There has been no independent human mathematical review.
See [formalization.yaml](formalization.yaml) for provenance.

The project is licensed under [Apache-2.0](LICENSE).
See [NOTICE](NOTICE) for third-party credits and terms.
