import Malcev

/- Independent target types, also compiled separately with just Mathlib. -/

set_option autoImplicit false
universe u

/- Dniester Notebook, Part I, 1.104. -/
example :
    ∃ (A B : Type) (_ : Ring A) (_ : Ring B),
      Nonempty (A ≃* B) ∧
      (∃ (K : Type) (_ : DivisionRing K) (i : A →+* K), Function.Injective i) ∧
      ∀ (L : Type u) [DivisionRing L] (j : B →+* L), ¬ Function.Injective j :=
  @Malcev.problem_1_104

/- One pair simultaneously realizes the two embedding properties, the
   free source, finite generation, and the successor and scalar tests. -/
example :
    ∃ (A B : Type) (_ : Ring A) (_ : Ring B)
      (ι : FreeAlgebra (ZMod 2) Bool ≃+* A) (f : A ≃* B) (ε : B →+* ZMod 2),
      Countable A ∧ Infinite A ∧ IsDomain A ∧ CharP A 2 ∧
      Countable B ∧ Infinite B ∧ IsDomain B ∧ CharP B 2 ∧
      (∃ X : Set A, X.Finite ∧ Subring.closure X = ⊤) ∧
      (∃ Y : Set B, Y.Finite ∧ Subring.closure Y = ⊤) ∧
      (∀ x y, f (x * y) = f x * f y) ∧
      (∀ x, f (x + 1) = f x + 1) ∧
      (¬ (∀ x y, f (x + y) = f x + f y)) ∧
      (∀ b, ε (f (ι (FreeAlgebra.ι (ZMod 2) b))) = 0) ∧
      ε (f (ι (FreeAlgebra.ι (ZMod 2) false) + ι (FreeAlgebra.ι (ZMod 2) true))) = 1 ∧
      (∃ (K : Type) (_ : DivisionRing K) (i : A →+* K), Function.Injective i) ∧
      ∀ (L : Type u) [Ring L] [IsDomain L] [StrongRankCondition L]
        (j : B →ₙ+* L), ¬ Function.Injective j :=
  @Malcev.strong_pair

/- A bijective nonadditive brachymorphism. -/
example :
    ∃ (A B : Type) (_ : Ring A) (_ : Ring B) (f : A → B),
      Function.Bijective f ∧
      (∀ x y, f (x * y) = f x * f y) ∧
      (∀ x, f (x + 1) = f x + 1) ∧
      ¬ (∀ x y, f (x + y) = f x + f y) :=
  @Malcev.bijective_brachymorphism

/- Wehrung's original general question, with successor written on the left. -/
example :
    ¬ ∀ (R S : Type) [Ring R] [Ring S] (f : R → S),
      (∀ x y : R, f (x * y) = f x * f y) →
      (∀ x : R, f (1 + x) = 1 + f x) →
        ∀ x y : R, f (x + y) = f x + f y :=
  @Malcev.not_always_additive

/- The field-valued test in §11.4, Problem 2, for the field of two elements. -/
example :
    ∃ h : FreeAlgebra (ZMod 2) Bool → ZMod 2,
      (∀ x y, h (x * y) = h x * h y) ∧
      (∀ x, h (1 + x) = 1 + h x) ∧
      (∀ b, h (FreeAlgebra.ι (ZMod 2) b) = 0) ∧
      h (FreeAlgebra.ι (ZMod 2) false + FreeAlgebra.ι (ZMod 2) true) = 1 :=
  @Malcev.scalar_target
