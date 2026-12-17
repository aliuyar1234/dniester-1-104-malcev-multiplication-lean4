module
public import Malcev.Answer

/-!
# Two rings with the same multiplication and different embeddability

The stronger joint statement is in Malcev.Answer. All four consequences
below refer to that statement, including the scalar test for addition.
-/

@[expose] public section
set_option autoImplicit false

namespace Malcev

universe u

/-- Two associative rings with isomorphic multiplicative semigroups,
exactly one admitting a ring embedding into a division ring. -/
theorem problem_1_104 :
    ∃ (R S : Type) (_ : Ring R) (_ : Ring S),
      Nonempty (R ≃* S) ∧
      (∃ (D : Type) (_ : DivisionRing D) (f : R →+* D), Function.Injective f) ∧
      ∀ (K : Type u) [DivisionRing K] (g : S →+* K), ¬ Function.Injective g := by
  obtain ⟨R,S,_,_,_,e,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pos,neg⟩ := strong_pair.{u}
  exact ⟨R,S,inferInstance,inferInstance,⟨e⟩,pos,fun K _ g => neg K g.toNonUnitalRingHom⟩

/-- A bijective nonadditive brachymorphism, in Wehrung's terminology. -/
theorem bijective_brachymorphism :
    ∃ (R S : Type) (_ : Ring R) (_ : Ring S) (f : R → S),
      Function.Bijective f ∧ (∀ x y, f (x*y) = f x * f y) ∧
      (∀ x, f (x + 1) = f x + 1) ∧ ¬ (∀ x y, f (x + y) = f x + f y) := by
  obtain ⟨R,S,_,_,_,f,_,_,_,_,_,_,_,_,_,_,_,hm,hs,hn,_⟩ := strong_pair.{0}
  exact ⟨R,S,inferInstance,inferInstance,f,f.bijective,hm,hs,hn⟩

/-- The general question in the original left-successor convention. -/
theorem not_always_additive :
    ¬ ∀ (R S : Type) [Ring R] [Ring S] (f : R → S),
      (∀ x y : R, f (x*y) = f x*f y) → (∀ x : R, f (1+x) = 1+f x) →
        ∀ x y : R, f (x+y) = f x+f y := by
  obtain ⟨R,S,_,_,f,_,hm,hs,hn⟩ := bijective_brachymorphism
  intro hall
  exact hn (hall R S f hm (fun x => by rw [add_comm,hs,add_comm]))

/-- The scalar-target test in Wehrung §11.4, Problem 2, over the binary field. -/
theorem scalar_target :
    ∃ g : FreeAlgebra (ZMod 2) Bool → ZMod 2,
      (∀ a b, g (a*b) = g a * g b) ∧ (∀ a, g (1+a) = 1+g a) ∧
      (∀ i, g (FreeAlgebra.ι (ZMod 2) i) = 0) ∧
      g (FreeAlgebra.ι (ZMod 2) false + FreeAlgebra.ι (ZMod 2) true) = 1 := by
  obtain ⟨R,S,_,_,j,f,π,_,_,_,_,_,_,_,_,_,_,hm,hs,_,hv,hw,_⟩ := strong_pair.{0}
  refine ⟨fun a => π (f (j a)),?_,?_,hv,?_⟩
  all_goals dsimp only
  · intro a b
    rw [map_mul,hm,map_mul]
  · intro a
    rw [add_comm,map_add,map_one,hs,map_add,map_one,add_comm]
  · rw [map_add,hw]

end Malcev
