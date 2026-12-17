module
public import Malcev.Algebra

/-! # Evaluating unrestricted word polynomials by the single-word rule -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words

abbrev Raw := Word →₀ F

namespace Raw

open Finsupp
open scoped Classical

def prod (f g : Raw) : Raw :=
  ofSupportFinite (conv f g) (conv_finite f.hasFiniteSupport g.hasFiniteSupport)

theorem prod_add (f g h : Raw) : prod (f+g) h = prod f h + prod g h :=
  Finsupp.ext fun a => congrFun (conv_add f g h) a

theorem add_prod (f g h : Raw) : prod f (g+h) = prod f g + prod f h :=
  Finsupp.ext fun a => congrFun (add_conv f g h) a

theorem single_ne {u a : Word} {x : F} (h : single u x a ≠ 0) : a = u :=
  by_contra fun e => h (single_eq_of_ne e)

theorem prod_single (u v : Word) (x y : F) :
    prod (single u x) (single v y) = single (u++v) (x*y) := by
  ext a
  change conv (single u x) (single v y) a = _
  by_cases e : a = u++v
  · subst a
    rw [single_eq_same, conv, Finset.sum_eq_single_of_mem u.length (by simp)]
    · rw [List.take_left,List.drop_left,single_eq_same,single_eq_same]
    · intro i hi ne
      by_contra h
      have eq := congrArg List.length (single_ne (left_ne_zero_of_mul h))
      rw [List.length_take,List.length_append] at eq
      rw [Finset.mem_range,List.length_append] at hi
      omega
  rw [single_eq_of_ne e]
  by_contra hn
  obtain ⟨a',b',eq,hx,hy⟩ := conv_split hn
  exact e (by rw [eq, single_ne hx, single_ne hy])

variable {T : Type} [Ring T] (L : Raw →+ T)

theorem multiplicative
    (h : ∀ u v : Word, L (single (u++v) 1) = L (single u 1)*L (single v 1)) (f g : Raw) :
    L (prod f g) = L f * L g := by
  induction f using Finsupp.induction_linear with
  | zero =>
    have hz : prod 0 g = 0 := by
      have e := prod_add 0 0 g
      rw [zero_add] at e
      exact (add_left_cancel (show prod 0 g+prod 0 g = prod 0 g+0 by rw [← e, add_zero]))
    rw [hz,map_zero,zero_mul]
  | add f f' ih ih' => rw [prod_add,map_add,map_add,add_mul,ih,ih']
  | single u x =>
    induction g using Finsupp.induction_linear with
    | zero =>
      have hz : prod (single u x) 0 = 0 := by
        have e := add_prod (single u x) 0 0
        rw [zero_add] at e
        exact add_left_cancel (show prod (single u x) 0+prod (single u x) 0 =
          prod (single u x) 0+0 by rw [← e, add_zero])
      rw [hz,map_zero,mul_zero]
    | add g g' ih ih' => rw [add_prod,map_add,map_add,mul_add,ih,ih']
    | single v y =>
      rw [prod_single]
      rcases bit x with rfl|rfl <;> rcases bit y with rfl|rfl <;> simp [h]

def raw : Poly false →+ Raw where
  toFun p := ofSupportFinite p.cf p.finite
  map_zero' := Finsupp.ext fun _ => rfl
  map_add' _ _ := Finsupp.ext fun _ => rfl

theorem raw_injective : Function.Injective raw := fun _ _ e =>
  Poly.ext fun a => DFunLike.congr_fun e a

theorem raw_one : raw 1 = single [] 1 := by
  ext a
  change (1 : Poly false).cf a = _
  cases a <;> simp

theorem raw_mul (p q : Poly false) : raw (p*q) = prod (raw p) (raw q) :=
  Finsupp.ext fun a => Poly.product _ _ (legal_false a)

def hom (one : L (single [] 1) = 1)
    (append : ∀ u v : Word, L (single (u++v) 1) = L (single u 1)*L (single v 1)) :
    Poly false →+* T where
  toFun p := L (raw p)
  map_one' := by rw [raw_one,one]
  map_zero' := by simp
  map_add' _ _ := by simp
  map_mul' p q := by rw [raw_mul, multiplicative L append]

end Raw
end Malcev.Words
