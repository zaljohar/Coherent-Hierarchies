# Finite coherent ordinals in the external integer hierarchy

## Exact results
Given any `Data M` realizing the core clauses of the prior verified externally integer-indexed hierarchy, `Data.well_order_finite` proves that every represented subset of a tier, equipped with the restriction of E(x,y) := R(x,F(y)), is externally finite if E is an external strict well-order. Here well-foundedness is Lean's external WellFounded, not a relativized internal schema. `Data.coherent_ordinal_finite` states this explicitly for the E-extension of an object of a tier.

For each i and standard n, `Data.ordCode_equiv_order` realizes order type Fin n. `Data.canonical_iff_code` identifies every transitive coherent ordinal with exactly one such code; `Data.canonicalEquiv_order` proves that the external collection of canonical ordinals is order-isomorphic to the ordinary naturals. `Data.no_set_of_canonical` proves that no ambient set represents this whole collection. The weaker isomorphism-only definition admits multiple representatives of finite order types; its order types, rather than the individual representatives, correspond to the natural numbers. The additional theorem weak_ordinal_not_linear constructs two distinct incomparable representatives of type 1.

## Proof
Let D_n = P_{-n}. The integer hierarchy gives D_{n+1} in D_n and union(D_n)=D_{n+1}; these tiers are nonempty, distinct and admit a transitive bound because of descendant exclusion. Suppose an ambient set A had only externally finite members of unbounded finite sizes. Use pure Separation within the bound (augmented by D_0) to collect all q for which some set-coded chain S from D_0 to q is bounded in size by a member of A. The precise chain conditions are D_0,q in S; q is equal to or a strict descendant of every node; and every nonfinal node has a union-successor in S. Size bound is witnessed by a set-coded relation assigning each node a target in a member of A, with no target assigned to two distinct nodes. Such an S is externally finite. Every D_n qualifies, using the finite prefix S and a sufficiently large member of A. Conversely, if q is not one of the D_n, uniqueness of nonempty unions forces every D_n into S, contradicting external finiteness. The separated set therefore consists exactly of D_n, n natural, and has no membership-minimal element. This violates Foundation.

Suppose a is a represented subset of P_i with E an infinite external well-order. First handle the case where every predecessor section is externally finite. Their finite sizes are unbounded (otherwise the order has a finite bound on its size). Since a is nonempty and a subset of P_i, a belongs to P_{i+1}. By coherence, F(a) has exactly the elements F(y) for y in a. Each predecessor section is the ambient intersection a ∩ F(y). Collect these intersections by pure Separation from the ambient power set of a, using a and the object F(a) as parameters. This gives a set of externally finite members of unbounded sizes, impossible by the first lemma. For the general infinite well-order use external well-founded induction on predecessors: a predecessor section is represented by an intersection and inherits the order; if all its proper predecessor sections are finite, the preceding argument makes it finite. Thus all predecessor sections of a are finite, and applying the argument to a gives a contradiction. Neither Separation nor any other ambient schema contains the symbol F.

The canonical ordinal code starts with the tier's memberless marker and is advanced by coherent successor, adjoining the preceding ordinal to its coherent extension. This finite comprehension is realized by Pairing, Union, the marked full-power axiom, and the surjectivity of F between adjacent tiers. Nonempty extensionality, the unique tier marker, and injectivity of F give coherent extensionality. The resulting codes are distinct and their membership is exactly strict comparison of the natural indices. By external well-founded induction on the members of a canonical transitive ordinal, all members are codes; transitivity makes their indices an initial segment and the finite-order theorem makes that segment finite. Coherent extensionality identifies the ordinal itself with its unique code.

If an ambient set represented all canonical ordinals in a tier, its E-order would be isomorphic to the infinite natural order, contradicting the finite-order theorem.

## Integration and verification

This standalone repository includes the original integer hierarchy together with IntegerOrdinals.lean and IntegerOrdinalAudits.lean. It needs no overlay. The existing GitHub Actions workflow runs the pinned verification pipeline, including the full source replay, frozen endpoint, axiom audit, negative controls, semantic audits, adversarial theorems and dependency graph generation. See the fresh verification directory for the actual run results. The original mathematical manuscript PDF and TeX concern the preceding hierarchy theorem and are not rewritten here.

### Seven ordinal semantic audits

- O1: coherent membership is ambient membership in F(x), with extensionality at the tier.
- O2: each finite order type is realized, with exact finite extension.
- O3: the bounded-chain and predecessor-section formulas use only pure membership/equality plus finitely many model parameters.
- O4: both finite-cardinality and predecessor-section obstructions.
- O5: explicitly stated external well-founded strict order, finite without transitivity of the represented set.
- O6: unique canonical representatives, external ω order and no ambient collection.
- O7: hierarchy, NF and ordinal conclusions on the same source-model witness.

### Adversarial tests

The two original adversarial theorems (unique empty outside the hierarchy and global ambient automorphism) are retained. Three new theorems reject a represented ω-order even without transitivity of its representative, linearity of the weak ordinal representatives, and the promotion of the external collection to an ambient set. The compiler additionally rejects a malformed proof and a finite-to-infinite mutation.

The five locks are project-specific verification checks, not five independently implemented kernels. The build uses Lean 4.24.0 with trust level zero and pinned mathlib; the separate paranoid comparator is not part of this protocol.
