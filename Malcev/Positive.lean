module
public import Malcev.Code
public import Malcev.WordSum
public import Malcev.Fractions
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# The positive embedding

The skew variable squares the coefficient parameter as it moves past
it. The two resulting exponents recover every word uniquely.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words.Code

open Finsupp SkewPolynomial

abbrev K := FractionRing (Polynomial F)

@[instance_reducible] def action : MulSemiringAction (Multiplicative ℕ) K where
  smul n x := iterateFrobenius K 2 n.toAdd x
  one_smul x := by
    change iterateFrobenius K 2 0 x = x
    rw [iterateFrobenius_zero]
    rfl
  mul_smul n m x := by
    change iterateFrobenius K 2 (n.toAdd+m.toAdd) x = _
    rw [iterateFrobenius_add]
    rfl
  smul_zero n := map_zero (iterateFrobenius K 2 n.toAdd)
  smul_add n x y := map_add (iterateFrobenius K 2 n.toAdd) x y
  smul_one n := map_one (iterateFrobenius K 2 n.toAdd)
  smul_mul n x y := map_mul (iterateFrobenius K 2 n.toAdd) x y

attribute [local instance] action

def cast : Polynomial F →+* K := algebraMap _ _

theorem cast_injective : Function.Injective cast := IsFractionRing.injective _ _

def term (u : Word) : F →+ SkewPolynomial K where
  toFun x := monomial (ticks u) (cast (Polynomial.C x * Polynomial.X ^ bits u))
  map_zero' := by simp
  map_add' x y := by rw [map_add,add_mul,map_add,map_add]

def encode : Raw →+ SkewPolynomial K := liftAddHom term

theorem encode_single (u : Word) (x : F) :
    encode (single u x) = monomial (ticks u) (cast (Polynomial.C x * Polynomial.X ^ bits u)) :=
  liftAddHom_apply_single term u x

theorem encode_one (u : Word) :
    encode (single u 1) = monomial (ticks u) (cast Polynomial.X ^ bits u) := by
  rw [encode_single,map_one,one_mul,map_pow]

theorem shift (n : ℕ) (x : K) : φ^[n] x = x^(2^n) := by
  rw [φ_iterate_apply]
  exact iterateFrobenius_def 2 n x

theorem append (u v : Word) :
    encode (single (u++v) 1) = encode (single u 1)*encode (single v 1) := by
  rw [encode_one,encode_one,encode_one,monomial_mul_monomial,shift,ticks_append,bits_append,
    pow_add, ← pow_mul, Nat.mul_comm (bits v)]

theorem empty : encode (single [] 1) = 1 := by
  rw [encode_one, bits_nil, ticks_nil, pow_zero, monomial_zero_one]

theorem recover (p : Raw) (n : ℕ) :
    ∃ q : Polynomial F, (encode p).coeff n = cast q ∧
      ∀ w, ticks w = n → q.coeff (bits w) = p w := by
  classical
  induction p using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp,by simp⟩
  | add p r hp hr =>
    obtain ⟨q,eq,hq⟩ := hp
    obtain ⟨s,es,hs⟩ := hr
    exact ⟨q+s,by rw [map_add,coeff_add,eq,es,map_add],
      fun w ew => by rw [Polynomial.coeff_add,hq w ew,hs w ew,_root_.add_apply]⟩
  | single u x =>
    rw [encode_single, coeff_monomial]
    by_cases e : n = ticks u
    · refine ⟨Polynomial.C x * Polynomial.X ^ bits u,ite_eq_left e,?_⟩
      intro w ew
      rw [Polynomial.coeff_C_mul_X_pow, single_apply]
      by_cases eq : w = u
      · simp [eq]
      have h : bits w ≠ bits u := fun h => eq (unique (ew.trans e) h)
      rw [ite_eq_right h,ite_eq_right eq]
    · refine ⟨0, by rw [ite_eq_right e,map_zero],?_⟩
      intro w ew
      have h : w ≠ u := fun g => e (by rw [← ew,g])
      rw [single_eq_of_ne h,Polynomial.coeff_zero]

theorem encode_injective : Function.Injective encode := by
  intro p r h
  ext w
  obtain ⟨q,eq,hq⟩ := recover p (ticks w)
  obtain ⟨s,es,hs⟩ := recover r (ticks w)
  have e : q = s := cast_injective (by rw [← eq, ← es, h])
  rw [← hq w rfl, ← hs w rfl, e]

theorem embedding :
    ∃ (D : Type) (_ : DivisionRing D) (f : Poly false →+* D), Function.Injective f := by
  obtain ⟨D,_,g,hg⟩ := Skew.embed K
  exact ⟨D, inferInstance, g.comp (Raw.hom encode empty append),
    hg.comp (encode_injective.comp Raw.raw_injective)⟩

end Malcev.Words.Code
