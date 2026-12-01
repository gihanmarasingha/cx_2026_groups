/-
Copyright (c) 2026 Gihan Marasingha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gihan Marasingha
-/

module

import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Linter.MinImports
public import Cx2026GroupsTeacher.Week3.Week3_1
meta import Cx2026GroupsAuthoring
meta import Cx2026GroupsTools
meta import Cx2026GroupsAuthoring

set_option doc.verso.module true
set_option doc.verso.suggestions false

/-!
# Cardinality and invertible functions

What does it mean for sets $`S` and $`T` to have the same size? It means we can establish a
one-to-one correspondence between the elements of $`S` and the elements of $`T`.

That is, there is some function $`f : S \to T` and a function $`g : T \to S` that are inverses of
each other.

So $`g \circ f : S \to S` is the identity function on $`S` and $`f \circ g : T \to T` is the
identity function on $`T`.

For such sets $`S` and $`T`, we say that $`S` is _equivalent_ to $`T`, written $`S \simeq T` or that
$`S` and $`T` have the same _cardinality_.
-/

teacher_only in
#import_bumps

set_option linter.unusedTactic false

/-!
As a first example, we'll prove something blindingly obvious: the set $`ℤ` of integers has the same
cardinality as itself. The most natural proof is to use the identity function in each direction.

To keep track of the two directions, write $`X = ℤ` and $`Y = ℤ`.
We'll show that $`X` and $`Y` have the same size by providing four pieces of data.

1. The function $`\operatorname{id}_X : X \to Y`, which maps each $`x \in X` to $`x`.
2. The function $`\operatorname{id}_Y : Y \to X`, which maps each $`y \in Y` to $`y`.
3. The left inverse property. For every $`x \in X`,
   $`\operatorname{id}_Y(\operatorname{id}_X(x)) = \operatorname{id}_Y(x) = x`.
4. The right inverse property. For every $`y \in Y`,
   $`\operatorname{id}_X(\operatorname{id}_Y(y)) = \operatorname{id}_X(y) = y`.

Together these give an equivalence $`X \simeq Y`. In Lean, `X ≃ Y` is notation for `Equiv X Y`,
whose fields `toFun`, `invFun`, `left_inv`, and `right_inv` correspond to the four items above.
-/

open Function

NewTactic dsimp show rfl
namespace cx_2026

/-!
I'll start the Lean proof by writing abbreviations for the objects we are deadling with. The
abbreviations aren't necessary but they help distinguish between different instances of the same
quantity.
-/

section ZZ

set_option course.checkProofs true

abbrev X := ℤ

abbrev Y := ℤ

abbrev idX (x : X) : Y := x

abbrev idY (y : Y) : X := y

/-!
We can evaluate the identity function on `X` at the value `45` to give `45`.
-/

#eval idX 45

/-!
## Exercise 0.1

Complete the following proof that `X ≃ Y`. Below, the {tactic}`dsimp` tactic is a definitional
simplifier. It unfolds the specified definitions and performs other definitional simplifications.

The {tactic}`show` tactic is used to restate the target to a definitionally equivalent form or
simply to help the reader understand what needs to be proved at any given step in the proof.

The {tactic}`rfl` tactic completes the proof of an equation that is true by definition.
-/

example : X ≃ Y where
  toFun := idX
  invFun := idY
  right_inv := by
    dsimp only [RightInverse, LeftInverse]
    show ∀ (y : Y), idX (idY y) = y
    intro y
    rfl
  left_inv := by
    dsimp only [LeftInverse]
    sorry

teacher_only in
example : X ≃ Y where
  toFun := idX
  invFun := idY
  right_inv := by
    dsimp only [RightInverse, LeftInverse]
    show ∀ (y : Y), idX (idY y) = y
    intro y
    rfl
  left_inv := by
    dsimp only [LeftInverse]
    intro x
    rfl

end ZZ

/-!
## Equivalence of ℕ and ℤ

Below we show a more interesting result: there are are as many natural numbers (for Lean these are
the non-negative integers) as there are integers!

To start with, we define a function from natural numbers to integers called `NatToInt`.

It sends each even number $`n` to $`n/2`. Each odd number $`n` is send to $`-(n-1)/2 - 1`

There is a subtlety in the definition of the function. In the expression `let k : ℤ := n / 2`,
the `n / 2` is integer division. It rounds down. Thus `5 / 2 = 2`.
-/

section NZ

def NatToInt (n : ℕ) : ℤ :=
  let k : ℤ := n / 2
  if n % 2 = 0 then k else -k - 1

/-!
We can compute with this function `NatToInt` using the `#eval` command:
-/

#eval NatToInt 6
#eval NatToInt 3

/-!
We can evaluate this function over the range of natural numbers from 0 to 9.
-/

#eval (List.range 10).map NatToInt

/-!
## Exercise 0.2

Complete the following definition of the inverse function of `NatToInt`. This will require some
thought. You need to ensure `IntToNat (NatToInt n) = n` for every `n : ℕ` and that
`NatToInt (IntToNat m) = m` for every `m : ℤ`.

I've completed part of the function definiton. If `m ≥ 0`, then the function returns
`(2 * m).toNat`. that is, it computes the integer `2 * m` and then converts it to a natural number
and returns that natural number. You must do something similar for the `else` case.
What should be returned if `m < 0`?

Once you have completed the definition, uncomment the `#eval` line below. You should get a list of
the natural numbers from 0 to 9.
-/

def IntToNat (m : ℤ) : ℕ :=
  if m ≥ 0 then (2 * m).toNat else sorry

teacher_only in
def IntToNat' (m : ℤ) : ℕ :=
  if m ≥ 0 then (2 * m).toNat else (-(2 * m + 1)).toNat

-- #eval (List.range 10).map (IntToNat ∘ NatToInt)

teacher_only in
#eval (List.range 10).map (IntToNat' ∘ NatToInt)


/-!
To check that `IntToNat (NatToInt n) = n`, we split into the even and odd cases using the
{tactic}`by_cases` tactic.

In each case, `simp [h]` uses what we know about the remainder to choose the correct branch
of `NatToInt`. The {tactic}`simp` tactic is another proof automation tool. It applies rewrites
using a pre-defined set of lemmas and any results specified by the user.

In the even case, the powerful {tactic}`grind` tactic finishes the arithmetic: halving and then
doubling an even number gives the original number.
-/

/-!
## Exericse 0.3

Read the comments above then complete the proof of the theorem below. It isn't hard. You proceed
mainly by using proof automation tactics, but you should try to understand what needs to be proved
at each step in the proof.
-/

example : ℕ ≃ ℤ where
  toFun := NatToInt
  invFun := IntToNat
  left_inv := by
    dsimp [LeftInverse]
    show ∀ (n : ℕ), IntToNat (NatToInt n) = n
    intro n
    dsimp [NatToInt]
    by_cases h : n % 2 = 0
    · simp [h]
      dsimp [IntToNat]
      grind
    · simp [h]
      dsimp [IntToNat]
      sorry
  right_inv := by
    dsimp [RightInverse, LeftInverse]
    sorry

teacher_only in
example : ℕ ≃ ℤ where
  toFun := NatToInt
  invFun := IntToNat'
  left_inv := by
    dsimp [LeftInverse]
    show ∀ (n : ℕ), IntToNat' (NatToInt n) = n
    intro n
    dsimp [NatToInt]
    by_cases h : n % 2 = 0
    · simp [h]
      dsimp [IntToNat']
      grind
    · simp [h]
      dsimp [IntToNat']
      sorry
  right_inv := by
    dsimp [RightInverse, LeftInverse]
    show ∀ (m : ℤ), NatToInt (IntToNat' m) = m
    intro m
    dsimp [IntToNat']
    by_cases h : m ≥ 0
    · simp [h]
      dsimp [NatToInt]
      grind
    · simp [h]
      dsimp [NatToInt]
      grind
    done

end NZ

/-!
## There are as many integers as even integers

We introduce a quantity `EvenInts` that represents the even integers. We construct a function
`IntToEven : ℤ → EvenInts` and a function `EvenToInt : EvenInts → ℤ` that are mutually inverse.
-/

section IntEven

def EvenInts := {n : ℤ // Even n}

/-!
If the function `IntToEven` looks unusual, it's because `EvenInts` is a _subtype_ of `ℤ`. Roughly
speaking, it is the function that takes each integer `x` to a obejct that consists of the integer
`2 * x` and the proof that `2 * x` is even.
-/

def IntToEven : ℤ → EvenInts := fun x => ⟨2 * x, ⟨x, by rw [two_mul]⟩ ⟩


#synth NonAssocSemiring ℤ

set_option trace.Meta.synthInstance true in
#synth NonAssocSemiring ℤ

set_option pp.explicit true in
#synth NonAssocSemiring ℤ


#min_imports in
theorem my_test (x : ℤ) : 2 * x = x + x := by
  exact two_mul x

/-!
## Exercise 0.4

Complete the following definition of `EvenToInt`. This is meant to be the inverse function of
`IntToEven`. You are meant to provide `EvenToInt` with an element of `EvenInts`
-/

def EvenToInt : EvenInts → ℤ := fun ⟨y, _⟩ => sorry

teacher_only in
def EvenToInt' : EvenInts → ℤ := fun ⟨y, _⟩ => y / 2

example : ℤ ≃ EvenInts where
  toFun := IntToEven
  invFun := EvenToInt
  left_inv := by
    -- Try some `dsimp`s to unfold the definitions.
    -- Then use the `grind` tactic to complete this part of the proof.
    sorry
  right_inv := by
    sorry

teacher_only in
example : ℤ ≃ EvenInts where
  toFun := IntToEven
  invFun := EvenToInt'
  left_inv := by
    dsimp [IntToEven, LeftInverse, EvenToInt']
    grind
  right_inv := by
    sorry

end IntEven

end cx_2026
