# FM-II local reachability: Lean 4 proof artifact

**Private research candidate (not a public release).** The repository contains
the source closure for the first-paper audit, without a manuscript or research
scratch archive. Access is restricted to the repository owner; author and
license metadata will be finalized before any public release.

## Mathematical scope

For the nonnegative real two-dimensional Fornasini--Marchesini II model, input
edges count as one step. F(n) is the worst local reachability index over
locally reachable n-state systems with arbitrary finite input count. C(n) is
the maximum LCM of strictly separated cross-row determinants, with total
length budget n; D_cut(n) = log C(n). The checked integer theorems support the
following paper-level consequences:

- For sufficiently large n, exp(c n sqrt(log log n)) <= F(n) <=
  exp(C n sqrt(log n)) for absolute positive constants.
- Every fixed-base exponential upper bound eventually fails.
- The same-budget comparison has a one-sided loss O(n^(2/3) log n) below
  D_cut(n) for a pinned input and O(log n) above for general F(n).

The asymptotic real-log notation is a paper-level conversion of integer Lean
inequalities. The sharper M1/M2 conjectures are open. See THEOREMS.md.

## Reproducing the check

Install elan and use the checked-in Lean 4.19.0 toolchain and the pinned Mathlib
manifest (do not update dependency revisions to reproduce the archived check).
Both the root Lake package and with-finset/ are required, with a relative
dependency from the second to the first.

    cd with-finset
    lake exe cache get
    lake build ILRMathlib.FareyDyad ILRMathlib.SuperExponential ILRMathlib.Charge ILRMathlib.Orthant ILRMathlib.MatrixSanity
    lake env lean Audit.lean > audit.log 2>&1
    python ../scripts/check_audit.py audit.log

The workflow is manually triggered, not run on push. Current evidence is a
historical check with ten core modules rebuilt and 287 dependency modules
using their prior cache; 25 audit declarations were checked. **A fresh build
of this extracted source closure is pending.** No claim of new clean-build
success is made. The source manifest and expected historical axiom results
provide an exact provenance reference. A clean build and audit must pass
before a public release.
