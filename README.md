# Externally integer-indexed coherent powerset hierarchy

Relative consistency of the disjoint, externally integer-indexed hierarchy with nonempty powers and a designated memberless object at each tier, from satisfiability of Boffa–ZF. F is a total bijection, fixed on the external complement of the hierarchy; it is a membership automorphism on the hierarchy union, **not** on the whole ambient universe. Separation and Replacement are in the pure membership language. The distinguished zero outside the tiers is not the only memberless object outside them.

## [Explore the interactive proof graph](https://zaljohar.github.io/Coherent-Hierarchies/)

[Overview](https://zaljohar.github.io/Coherent-Hierarchies/#overview) · [Foundations](https://zaljohar.github.io/Coherent-Hierarchies/#foundation) · [Verification audit](https://zaljohar.github.io/Coherent-Hierarchies/audit.json) · [Static foundation SVG](https://zaljohar.github.io/Coherent-Hierarchies/foundations.svg)

The interactive Graphviz/Viz.js explorer adapts the Hanson repository framework to the verified same-model theorem `auditO7`. Select nodes for their exact Lean types and source links, double-click to follow dependencies, use **Used by** to reverse edges, and drag/zoom or fit the diagram. The graph exposes the explicit Boffa–ZF satisfiability hypothesis, NF interpretation, and ordinal results.

## Main verified statements

All are in `StrictHomogeneity.RealEmpty.IntegerHierarchy`:

- `boffa_to_consistency`: satisfiability of the exact finitary first-order theory.
- `boffa_to_integer_and_NF`: same model, with the external fixed-point condition and full NF interpretation on tier zero (`x E y ↔ x ∈ F(y)`).
- `Data.infinitely_many_extra`: infinitely many additional memberless objects outside the hierarchy, excluding zero.
- `auditD7`: combines all of these conclusions in a single model.
- `Data.well_order_finite` and `Data.coherent_ordinal_finite`: every externally well-ordered represented subset of a tier (including weak ordinal representatives) is finite under coherent membership.
- `Data.ordCode_equiv_order`: each standard finite ordinal is realized, with precisely the order of Fin n.
- `Data.canonical_iff_code` and `Data.canonicalEquiv_order`: the external collection of transitive coherent ordinals is exactly order type ω.
- `Data.no_set_of_canonical`: that external collection is not itself represented by an ambient set.
- `Data.weak_ordinal_not_linear`: the isomorphism-only representatives need not be canonically ordered.
- `auditO7`: hierarchy, NF interpretation, extra memberless objects, and the ordinal conclusions hold in a single model.
- `hostile_unique_empty` and `hostile_global_automorphism`: two stronger, incompatible proposals are refuted.

The language has membership, equality, a unary F, zero, and a constant for every externally indexed tier and marker. The complement fixed-point condition is a semantic condition, not an infinitary first-order sentence. The compactness step followed by the patch verifies this distinction. The formal theory explicitly includes disjointness, redundant given full powers, distinct markers and descendant exclusion.

## Verify

Pinned Lean 4.24.0 / mathlib 4.24.0. Install Lean (elan), Python 3, Node.js/npm, and Graphviz. Run:

```sh
lake exe cache get Mathlib.ModelTheory.Satisfiability Mathlib.ModelTheory.DirectLimit Mathlib.Tactic
bash scripts/verify-integer.sh
```

Five project-specific checks: pinned sources/toolchain, trust-zero replay, independent frozen endpoint, transitive axiom allowlist, and rejection of an invalid proof. Seven original semantic audits D1–D7, seven additional ordinal semantic audits O1–O7, and five adversarial mathematical checks. The replay starts with no cached project declarations; the pinned mathlib cache is reused. All shipped Lean modules, including the exploratory InternalOverlap module, are replayed. The negative controls reject both an invalid proof and a mutation that replaces external finiteness with infinity. This is not a claim of five independent kernels or the earlier separate paranoid-comparator protocol.

## Workflow artifacts and dependency graphs

Actions automatically upload verification logs and the offline proof explorer. Open `site/index.html` locally, or enable Pages with Settings → Pages → Source: GitHub Actions, then Settings → Secrets and variables → Actions → Variables: set `PUBLISH_PROOF_GRAPH=true`. Run the workflow on main. No deployment is attempted until this variable is set.

The interactive graph is extracted from the compiled Lean environment, including private and generated project declarations and recursively reachable library dependencies. Type, proof/value and structural references are distinguished. The generator compares transitive axiom sets with Lean's native axiom collector for all extracted project declarations and checks the verification receipts and reachability of the selected milestones. It emits `graph.ndjson.gz`, `audit.json` and a static, source-linked `foundations.svg`. The original JSON/DOT and module SVG are retained as secondary artifacts; their external nodes remain boundaries. This adapts the Hanson frontend and native extraction framework, not Hanson's separate independent exporter/comparator. The workflow performs a browser smoke test before publication.

See `INTEGER-ORDINALS.md` for the mathematical argument and `verification/INTEGER-VERIFICATION-REPORT.txt` for the verification record. External well-foundedness is not internal well-foundedness: the ordinal theorem does not say every internally finite ordinal has a standard finite external size, nor does it exclude ordinal equivalence classes in the interpreted NF.

## Paper correspondence

The accompanying paper presents an alternative direct source-coded construction and a minimum path obstruction argument. The formalization instead uses the earlier verified internally indexed TC hierarchy to supply finite windows, compactness and the external patch, and a shorter finite-union-chain/Foundation proof of the extra-urelement obstruction. It verifies the same positive and negative mathematical conclusions; it does not claim that every step of the original manuscript's direct construction was formalized. See `INTEGER-PROOF-NOTE.md`.

The original PDF and TeX are included for historical correspondence. They have not been revised to include the ordinal extension; the new proof is documented in INTEGER-ORDINALS.md.

