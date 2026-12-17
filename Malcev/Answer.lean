module
public import Malcev.FreeSource

/-!
# Mal'cev's question, Dniester Notebook 1.104

All statements below use only the ambient language of Mathlib. The same
pair of finitely generated rings provides both the embedding separation
and the failure of additivity.
-/

@[expose] public section
set_option autoImplicit false

namespace Malcev

open Words
universe u

/-- If a multiplicative isomorphism were additive, it would carry a
division ring embedding back along its inverse. -/
theorem forced_failure {R S : Type} [Ring R] [Ring S] (e : R ≃* S)
    (pos : ∃ (D : Type) (_ : DivisionRing D) (f : R →+* D), Function.Injective f)
    (neg : ∀ (K : Type) [DivisionRing K] (g : S →ₙ+* K), ¬ Function.Injective g) :
    ¬ (∀ x y, e (x + y) = e x + e y) := by
  intro add
  obtain ⟨D,_,f,hf⟩ := pos
  have h₀ : e 0 = 0 := by
    have h := add 0 0
    rw [zero_add] at h
    exact add_left_cancel (show e 0 + e 0 = e 0 + 0 by rw [← h,add_zero])
  let g : S →+* R := {
    toFun := e.symm
    map_zero' := e.injective (by rw [e.apply_symm_apply,h₀])
    map_add' x y := e.injective (by rw [e.apply_symm_apply,add,e.apply_symm_apply,e.apply_symm_apply])
    map_one' := e.symm.map_one
    map_mul' := e.symm.map_mul }
  exact neg D (f.comp g).toNonUnitalRingHom (hf.comp e.symm.injective)

/-- A free source, a finitely generated target, and an augmentation
detecting the failure of additivity on the two free generators. -/
theorem strong_pair :
    ∃ (R S : Type) (_ : Ring R) (_ : Ring S)
      (j : FreeAlgebra (ZMod 2) Bool ≃+* R) (f : R ≃* S) (π : S →+* ZMod 2),
      Countable R ∧ Infinite R ∧ IsDomain R ∧ CharP R 2 ∧
      Countable S ∧ Infinite S ∧ IsDomain S ∧ CharP S 2 ∧
      (∃ A : Set R, A.Finite ∧ Subring.closure A = ⊤) ∧
      (∃ B : Set S, B.Finite ∧ Subring.closure B = ⊤) ∧
      (∀ x y, f (x * y) = f x * f y) ∧ (∀ x, f (x + 1) = f x + 1) ∧
      (¬ (∀ x y, f (x + y) = f x + f y)) ∧
      (∀ i, π (f (j (FreeAlgebra.ι (ZMod 2) i))) = 0) ∧
      π (f (j (FreeAlgebra.ι (ZMod 2) false) + j (FreeAlgebra.ι (ZMod 2) true))) = 1 ∧
      (∃ (D : Type) (_ : DivisionRing D) (g : R →+* D), Function.Injective g) ∧
      ∀ (K : Type u) [Ring K] [IsDomain K] [StrongRankCondition K]
        (h : S →ₙ+* K), ¬ Function.Injective h := by
  obtain ⟨f,hs,hg,hw⟩ := Model.matched
  refine ⟨Model false,Model true,inferInstance,inferInstance,Model.freeEquiv,f,Model.aug true,
    inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,
    finitely_generated false,finitely_generated true,f.map_mul,hs,
    forced_failure f Model.embedding (fun _ _ => Model.no_embedding),
    ?_,?_,Model.embedding,fun _ _ _ _ => Model.no_embedding⟩
  · intro i
    change Model.aug true (f (Model.freeEquiv (Model.var i))) = 0
    rw [Model.free_var,hg]
  · change Model.aug true (f (Model.freeEquiv (Model.var false) +
      Model.freeEquiv (Model.var true))) = 1
    rw [Model.free_var,Model.free_var,hw]

end Malcev
