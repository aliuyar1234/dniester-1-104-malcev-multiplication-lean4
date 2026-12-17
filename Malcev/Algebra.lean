module
public import Malcev.Convolution
public import Mathlib.Algebra.CharP.Basic

/-! # Two countable rings of word polynomials -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words

open scoped Classical

structure Poly (t : Bool) where
  cf : Series
  finite : (Function.support cf).Finite
  valid : ∀ a, cf a ≠ 0 → Legal t a
  lin : LinearOn t cf

namespace Poly

variable {t : Bool} {a : Word}

@[ext] theorem ext {f g : Poly t} (h : ∀ a, f.cf a = g.cf a) : f = g := by
  cases f
  cases g
  congr
  exact funext h

theorem vanish (f : Poly t) (h : ¬ Legal t a) : f.cf a = 0 :=
  by_contra fun e => h (f.valid a e)

theorem ext_legal {f g : Poly t} (h : ∀ a, Legal t a → f.cf a = g.cf a) : f = g := by
  apply ext
  intro a
  by_cases ha : Legal t a
  · exact h a ha
  · rw [f.vanish ha, g.vanish ha]

instance : Countable (Poly t) := by
  let f (p : Poly t) := Finsupp.ofSupportFinite p.cf p.finite
  have h : Function.Injective f := by
    intro x y e
    exact ext fun a => DFunLike.congr_fun e a
  exact h.countable

def restrict (t : Bool) (f : Series) (hf : (Function.support f).Finite) (hl : LinearOn t f) :
    Poly t where
  cf a := if Legal t a then f a else 0
  finite := hf.subset (by
    intro a
    change (if Legal t a then f a else 0) ≠ 0 → f a ≠ 0
    split <;> simp)
  valid := by intro a; split <;> simp_all
  lin := by
    intro a b s i v w hv hw hz
    simp only [ite_eq_left hz, ite_eq_left hv, ite_eq_left hw]
    exact hl _ _ _ _ _ _ hv hw hz

theorem restrict_cf {f : Series} {hf hl} (ha : Legal t a) :
    (restrict t f hf hl).cf a = f a := ite_eq_left ha

instance : Zero (Poly t) where
  zero := ⟨0, by simp, by simp, by intro a b s i v w _ _ _; simp⟩

instance : Add (Poly t) where
  add f g := {
    cf := f.cf + g.cf
    finite := (f.finite.union g.finite).subset (Function.support_add _ _)
    valid := by
      intro a h
      by_contra ha
      rw [Pi.add_apply, f.vanish ha, g.vanish ha, zero_add] at h
      exact h rfl
    lin := by
      intro a b s i v w hv hw hz
      simp only [Pi.add_apply]
      rw [f.lin _ _ _ _ _ _ hv hw hz, g.lin _ _ _ _ _ _ hv hw hz]
      exact add_add_add_comm _ _ _ _ }

@[simp] theorem zero_cf (a : Word) : (0 : Poly t).cf a = 0 := rfl
@[simp] theorem add_cf (f g : Poly t) (a : Word) : (f+g).cf a = f.cf a + g.cf a := rfl

instance : Neg (Poly t) := ⟨id⟩

instance : AddCommGroup (Poly t) where
  add_assoc f g h := ext fun a => add_assoc (f.cf a) (g.cf a) (h.cf a)
  add_comm f g := ext fun a => add_comm (f.cf a) (g.cf a)
  zero_add f := ext fun a => zero_add (f.cf a)
  add_zero f := ext fun a => add_zero (f.cf a)
  neg_add_cancel f := ext fun a => CharTwo.add_self_eq_zero (f.cf a)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem unit_ne {a : Word} (h : unit a ≠ 0) : a = [] := by
  cases a <;> simp_all [unit]

instance : One (Poly t) where
  one := {
    cf := unit
    finite := (Set.finite_singleton []).subset (fun _ h => unit_ne h)
    valid := fun _ h => unit_ne h ▸ List.IsChain.nil
    lin := by
      intro a b s i v w _ _ _
      cases a <;> simp [unit] }

instance : Mul (Poly t) where
  mul f g := restrict t (conv f.cf g.cf) (conv_finite f.finite g.finite) (f.lin.conv g.lin)

theorem one_eq : (1 : Poly t).cf = unit := rfl
@[simp] theorem one_nil : (1 : Poly t).cf [] = 1 := rfl
@[simp] theorem one_cons (x : Token) (a : Word) : (1 : Poly t).cf (x :: a) = 0 := rfl

theorem product (f g : Poly t) (ha : Legal t a) :
    (f*g).cf a = conv f.cf g.cf a := restrict_cf ha

instance : Ring (Poly t) where
  npow := npowRec
  left_distrib f g h := by
    apply ext_legal
    intro a ha
    rw [add_cf, product _ _ ha, product _ _ ha, product _ _ ha]
    exact congrFun (add_conv f.cf g.cf h.cf) a
  right_distrib f g h := by
    apply ext_legal
    intro a ha
    rw [add_cf, product _ _ ha, product _ _ ha, product _ _ ha]
    exact congrFun (conv_add f.cf g.cf h.cf) a
  zero_mul f := by
    apply ext_legal
    intro a ha
    rw [product _ _ ha]
    simp [conv]
  mul_zero f := by
    apply ext_legal
    intro a ha
    rw [product _ _ ha]
    simp [conv]
  one_mul f := by
    apply ext_legal
    intro a ha
    rw [product _ _ ha, one_eq, unit_conv]
  mul_one f := by
    apply ext_legal
    intro a ha
    rw [product _ _ ha, one_eq, conv_unit]
  mul_assoc f g h := by
    apply ext_legal
    intro a ha
    rw [product _ _ ha, product _ _ ha]
    exact (conv_congr ha (fun _ e => product f g e) (fun _ _ => rfl)).trans
      ((conv_assoc f.cf g.cf h.cf a).trans
        (conv_congr ha (fun _ _ => rfl) (fun _ e => (product g h e).symm)))

instance : Nontrivial (Poly t) :=
  ⟨0,1,fun h => zero_ne_one (α := F) (congrArg (fun p => p.cf []) h)⟩

instance : CharP (Poly t) 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  rw [Nat.cast_two, one_add_one_eq_two.symm]
  exact ext fun a => CharTwo.add_self_eq_zero ((1 : Poly t).cf a)

theorem split {f g : Poly t} (h : (f*g).cf a ≠ 0) :
    ∃ u v, a = u ++ v ∧ f.cf u ≠ 0 ∧ g.cf v ≠ 0 := by
  have ha := (f*g).valid a h
  rw [product _ _ ha] at h
  exact conv_split h

end Poly
end Malcev.Words
