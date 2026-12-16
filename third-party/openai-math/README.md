# Source of the critical-line theorem

The upstream proof is
[openai/math, ExtendedRiemannHypothesis/Main.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean)
at commit `0a7d702ba75db81ba09de7600adeefcd637588c1`. Its [license](LICENSE)
is included here. [CriticalLine.lean](../../UnitDistance/BinaryTower/CriticalLine.lean)
instantiates the comparison theorem.
[Completion.lean](../../UnitDistance/MixedTower/Zeta/Completion.lean)
identifies the zeta normalizations.

The release uses 1,016 source modules from that proof. Of these, 933 are
in [OAI](../../OAI) and 83 are in [CriticalPort](../../UnitDistance/CriticalPort).
The latter use Lean module headers, public imports, exposed declarations
and adjusted import paths. They retain the original declaration names,
namespaces and mathematical proofs. The release uses only one copy of each.

[sources.tsv](sources.tsv) gives the upstream Git blob ID, the blob ID after
the Lean version port but before the module port, and the upstream module
path relative to the upstream Lean project. [release.tsv](release.tsv) maps
the same paths to the corresponding Git blob IDs and paths in this release.

The original proof used Lean 4.34.1. The following changes under
`OAI/NumberTheory/Transcendence` adapt it to Lean 4.35.0-rc2 and the
Mathlib revision in [lake-manifest.json](../../lake-manifest.json).

- `Arith/Place/Defs.lean` removes two obsolete local instances of `AddMonoid.FG`.
- `Arith/Place/Value.lean` drops an explicit unfolding of `WithZero.exp`.
- `Schanuel/TensorHeight/FiniteGeneration.lean` and
  `Schanuel/TensorHeight/Weights.lean` use `Submonoid.isMulFG_iff`
  when introducing or eliminating finite generation.
