# Theorem map

All names below are actual declarations of the pinned project. This is a
pre-manuscript map, not invented paper numbering.

| Mathematical result | Lean module/declaration | Boundary |
|---|---|---|
| Matrix response / graph support | ILRMathlib.MatrixResponse: column_eq_response, column_support | Nonnegative real matrices |
| Nonnegative cone / singleton hit | ILRMathlib.PositiveCone, RealMatrixBridge, Orthant: positive_cone_iff, cone_iff, image_iff_graph, realize_cone | Definitions and positive horizon |
| Local reachability index | lri_spec, lri_min | Natural-number index |
| General and cut extremes | ILRMathlib.Sandwich: worst_spec, attained; ILR.Bounds.CutValue: cut_spec | C(n) denotes original LCM, D_cut its log |
| Same-budget pinned comparison | ILRMathlib.FareyDyad: farey_pinned_compare, farey_pinned_bits | Integer error e^3 <= 2^87 n^2 (floor(log2 n))^3 |
| General upper comparison | ILRMathlib.Charge: charge_upper, charge_polynomial | F(n) <= C(n)(2n)^3200000 |
| Arithmetic lower construction | ILR.Bounds.SuperCut: gain_spec, super_cut | Integer square-root/log2 parameter |
| Real lower and coarse upper | ILRMathlib.SuperExponential: super_system, super_sandwich | Actual real FM-II system |
| Fixed-base exclusion | ILRMathlib.SuperExponential: exceeds_every_base, no_fixed_base | Every sufficiently large dimension |
| Joint audit | with-finset/Audit.lean: audited_same_budget | Integer chain, real-log conversion remains paper-level |

M1 and M2 remain open. These artifacts do not claim every paper argument
has been formalized. See docs/axioms-reference.csv for the historical
25-declaration audit; run the audit again before publication.
