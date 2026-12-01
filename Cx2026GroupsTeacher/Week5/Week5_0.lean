/-
Copyright (c) 2026 Gihan Marasingha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gihan Marasingha
-/

module

public import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Use
meta import Cx2026GroupsTools
meta import Cx2026GroupsAuthoring

set_option doc.verso.module true
set_option doc.verso.suggestions false

/-!
# Lagrange's theorem

MY THOUGHTS:

The setup is that $`G` is a finite group and that $`H` is a subgroup of $`G`.

What I need to prove is that all cosets of $`H`have the same size (i.e. there is a bijection between
cosets) and (in particular) that each coset has the same size as $`H`.

I also need to show that the cosets of $`H` form a partition of $`G`. From this it follows (why)
that the size of $`G` is the sum of the sizes of the cosets.

But the sum of the sizes of the cosets is the size of one coset times the number of cosets (as they
all have the same size). This gives Lagrange's theorem.
-/

/-!

Prior material:

Let $`G` be a finite group and $`H` a subgroup. The distinct left cosets of $`H`
partition $`G`, and each coset has $`|H|` elements. If $`[G:H]` denotes the number
of left cosets, then $`|G|=[G:H]\,|H|`. In particular, $`|H|` divides $`|G|`.

In our example modulo 12, there are three cosets, each of size four, so
$`12=3\cdot 4`. Which part of the proof guarantees that each residue gets
counted exactly once? Which part gives the four elements in each coset?
-/

namespace cx_2026

variable {G : Type*} [Group G] (H : Subgroup G)

NewTactic exact rw have use sorry calc
NewTheorem Nat.card_prod Nat.card_congr Nat.mul_comm Exists.intro

public section

set_option course.checkProofs true

/-!
## Exercise 0.1

Use {name}`Nat.card_congr` to turn the bijection into an equality of cardinalities.
Then use {name}`Nat.card_prod` to rewrite the cardinality of the product type.
-/

lemma card_eq_cosets_mul_subgroup [Finite G] :
    Nat.card G = Nat.card (G ⧸ H) * Nat.card H := by
  have e : G ≃ (G ⧸ H) × H := Subgroup.groupEquivQuotientProdSubgroup
  calc
    Nat.card G = Nat.card ((G ⧸ H) × H) := by sorry
    _ = Nat.card (G ⧸ H) * Nat.card H := by sorry

teacher_only in
example [Finite G] : Nat.card G = Nat.card (G ⧸ H) * Nat.card H := by
  have e : G ≃ (G ⧸ H) × H := Subgroup.groupEquivQuotientProdSubgroup
  calc
    Nat.card G = Nat.card ((G ⧸ H) × H) := by exact Nat.card_congr e
    _ = Nat.card (G ⧸ H) * Nat.card H := by rw [Nat.card_prod]

NewTheorem card_eq_cosets_mul_subgroup

/-!
## Exercise 0.2

Prove Lagrange's theorem. A proof of `a ∣ b` supplies a number `k` and a proof
that `b = a * k`. Use the number of left cosets as the witness. After applying
Exercise 0.1, check the order of the factors.
-/

lemma lagrange [Finite G] : Nat.card H ∣ Nat.card G := by
  sorry

teacher_only in
example [Finite G] : Nat.card H ∣ Nat.card G := by
  use Nat.card (G ⧸ H)
  rw [card_eq_cosets_mul_subgroup H, Nat.mul_comm]

/-!
## Apply the theorem

Could a group of order 12 have a subgroup of order 5? If a subgroup has order
6, how many distinct left cosets does it have? Explain both answers from the
counting formula.
-/

end

end cx_2026
