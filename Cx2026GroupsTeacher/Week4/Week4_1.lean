/-
Copyright (c) 2026 Gihan Marasingha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gihan Marasingha
-/

module

public import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linter.MinImports
meta import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
meta import Mathlib.Data.Finset.Sort
meta import Mathlib.Data.ZMod.Basic
meta import Cx2026GroupsAuthoring
meta import Cx2026GroupsTools
meta import Cx2026GroupsAuthoring

set_option doc.verso.module true
set_option doc.verso.suggestions false

/-!
# All left translates of a set have the same cardinality

Let $`G` be a group and let $`S` be a subset of $`G`. For $`g \in G`, the left translate
$`gS` is the set of all elements $`gs` where $`s \in S`. When $`S` is a subgroup, this
translate is called a left coset.

The aim of this file is to show that all left translates of $`S` have the same cardinality.
For every $`g \in G`, we have $`gS \simeq S`, using the notation of the previous file.

In Lean we write $`gS` as `g • S`. For an additive group, we write $`g + S` as `g +ᵥ S`.
-/

teacher_only in
#import_bumps

set_option linter.unusedTactic false

open scoped Pointwise
namespace cx_2026

/-!
## Computing translates modulo 12

The additive group is `ZMod 12`. Consider the subset $`S = \{0, 1, 3\}` of `ZMod 12`.
-/
section mod12

def S : Finset (ZMod 12) := {0, 1, 3}

/-!
Here are some left translates of `S`. Note that they all have the same size.
-/

#eval (0 : ZMod 12) +ᵥ S
#eval (1 : ZMod 12) +ᵥ S
#eval (2 : ZMod 12) +ᵥ S
#eval (8 : ZMod 12) +ᵥ S

end mod12

/-!
## Computing translates under multiplication modulo 5

The invertible residues modulo 5 are 1, 2, 3, and 4. They form the group
`(ZMod 5)ˣ` under multiplication. Take $`T = \{1,2\}`.
-/
section mod5x

def T : Finset (ZMod 5)ˣ := {1, ZMod.unitOfCoprime 2 (by decide)}

local instance : Repr (ZMod 5)ˣ where
  reprPrec u prec := reprPrec (u : ZMod 5) prec

/-!
Here are the left translates `1 • T` and `-1 • T`.
-/

#eval (1 : (ZMod 5)ˣ) • T
#eval (-1 : (ZMod 5)ˣ) • T

end mod5x

/-!
## The two maps

Left translation sends $`s\in S` to $`gs\in gS`.

In Lean we write the type of elements of $`S` as `{x : G // x ∈ S}`. This is a subtype
of `G`. An element `s` of this subtype has a value `s.val : G` and a proof
`s.property : s.val ∈ S`. We build such an element with `⟨value, proof⟩`.

In the definition below, `s : S` is shorthand for `s : {x : G // x ∈ S}`. The result
belongs to `{x : G // x ∈ g • S}`, which we write here as `(g • S : Set G)`.
-/

variable {G : Type*} [Group G] (S : Set G) (g : G)

def left_translate (s : S) : (g • S : Set G) := by
  refine ⟨g * s.val, ?_⟩
  rw [mem_leftCoset_iff]
  simp

/-!
## Exercise 1.1

Complete the definition of `undo_left_translate`. After `obtain`, you have an element
`x : G` and a proof `hx : x ∈ g • S`. To return an element of `{y : G // y ∈ S}`,
choose `y` in the first hole and prove `y ∈ S` in the second.
-/

def undo_left_translate (h : (g • S : Set G)) : S := by
  obtain ⟨x, hx⟩ := h
  refine ⟨sorry , ?_⟩
  sorry

teacher_only in
def undo_left_translate' (h : (g • S : Set G)) : S := by
  obtain ⟨x, hx⟩ := h
  rw [mem_leftCoset_iff] at hx
  refine ⟨g⁻¹ * x, hx⟩

/-!
## Exercise 1.2

Complete the equivalence using the two maps above. The field `left_inv` asks you
to translate an element of `S` and then translate back. The field `right_inv` asks
you to start in `g • S` and do the steps in reverse order.

In each proof, `apply Subtype.ext` reduces the goal to equality of the underlying
elements of `G`. The first `change` is supplied. In the second proof, use
`change` to write down the product in the other order. The cancellation lemmas
`inv_mul_cancel_left` and `mul_inv_cancel_left` give the two identities.
-/

example : S ≃ (g • S : Set G) where
  toFun := left_translate S g
  invFun := undo_left_translate S g
  left_inv := by
    intro s
    apply Subtype.ext
    dsimp [undo_left_translate, left_translate]
    -- change g⁻¹ * (g * s.val) = s.val
    sorry
  right_inv := by
    intro x
    apply Subtype.ext
    sorry

teacher_only in
public def S_equiv_gS : S ≃ (g • S : Set G) where
  toFun := left_translate S g
  invFun := undo_left_translate' S g
  left_inv := by
    intro s
    apply Subtype.ext
    dsimp [undo_left_translate, left_translate]
    apply inv_mul_cancel_left
  right_inv := by
    intro x
    apply Subtype.ext
    dsimp [undo_left_translate, left_translate]
    apply mul_inv_cancel_left

end cx_2026
