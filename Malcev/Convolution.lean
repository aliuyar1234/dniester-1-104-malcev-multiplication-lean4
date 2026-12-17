module
public import Malcev.Words

/-! # Deconcatenation convolution on coefficient functions -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words

open Token
open scoped Classical

def conv (f g : Series) (a : Word) : F :=
  ∑ n ∈ Finset.range (a.length+1), f (a.take n) * g (a.drop n)

variable (f g h : Series)

theorem conv_nil : conv f g [] = f [] * g [] := by simp [conv]

theorem conv_cons (x : Token) (a : Word) :
    conv f g (x :: a) = conv (fun w => f (x :: w)) g a + f [] * g (x :: a) := by
  simp only [conv, List.length_cons, Finset.sum_range_succ' _ (a.length+1),
    List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero]

theorem conv_add : conv (f+g) h = conv f h + conv g h := by
  funext a
  simp only [conv, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem add_conv : conv f (g+h) = conv f g + conv f h := by
  funext a
  simp only [conv, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem conv_scale (r : F) :
    conv (fun w => r*f w) g = fun w => r*conv f g w := by
  funext a
  simp only [conv, mul_assoc, Finset.mul_sum]

theorem conv_assoc (a : Word) : conv (conv f g) h a = conv f (conv g h) a := by
  induction a generalizing f with
  | nil => rw [conv_nil, conv_nil, conv_nil, conv_nil, mul_assoc]
  | cons x a ih =>
    rw [conv_cons, conv_cons f, conv_cons g, conv_nil]
    have e : (fun w => conv f g (x :: w)) =
        conv (fun w => f (x :: w)) g + (fun w => f [] * g (x :: w)) := by
      funext w
      exact conv_cons f g x w
    rw [e, conv_add, Pi.add_apply, ih, conv_scale (fun w => g (x :: w)),
      mul_add, mul_assoc, add_assoc]

def unit : Series
  | [] => 1
  | _ :: _ => 0

theorem unit_conv : conv unit f = f := by
  funext a
  cases a with
  | nil => simp [conv_nil, unit]
  | cons x a =>
    rw [conv_cons]
    simp [unit,conv]

theorem conv_unit : conv f unit = f := by
  funext a
  induction a generalizing f with
  | nil => simp [conv_nil, unit]
  | cons x a ih =>
    rw [conv_cons, ih]
    simp [unit]

variable {f g h} {t : Bool} {a : Word}

theorem conv_split (h : conv f g a ≠ 0) :
    ∃ u v, a = u ++ v ∧ f u ≠ 0 ∧ g v ≠ 0 := by
  obtain ⟨n,_,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨_,_, (List.take_append_drop n a).symm, left_ne_zero_of_mul hn,
    right_ne_zero_of_mul hn⟩

theorem conv_finite (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    (Function.support (conv f g)).Finite := by
  apply (hf.image2 (· ++ ·) hg).subset
  intro w hw
  obtain ⟨u,v,rfl,hu,hv⟩ := conv_split hw
  exact ⟨u,hu,v,hv,rfl⟩

theorem conv_congr {f' g' : Series} (ha : Legal t a)
    (hf : ∀ u, Legal t u → f u = f' u) (hg : ∀ v, Legal t v → g v = g' v) :
    conv f g a = conv f' g' a := by
  apply Finset.sum_congr rfl
  intro i _
  rw [hf _ (ha.take i), hg _ (ha.drop i)]

theorem LinearOn.conv (hf : LinearOn t f) (hg : LinearOn t g) :
    LinearOn t (conv f g) := by
  intro a b s i v w hv hw hz
  simp only [Words.conv, List.length_append, List.length_cons, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n ≤ a.length
  · have e (u : V) (h : Legal t (a ++ vec s i u :: b)) :
        Legal t (a.drop n ++ vec s i u :: b) := by
      simpa only [List.drop_append_of_le_length hn] using h.drop n
    simp only [List.take_append_of_le_length hn, List.drop_append_of_le_length hn,
      hg _ _ _ _ _ _ (e v hv) (e w hw) (e _ hz), mul_add]
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show a.length+1 ≤ n by omega)
    have e (u : V) (h : Legal t (a ++ vec s i u :: b)) :
        Legal t (a ++ vec s i u :: b.take m) := by
      simpa only [List.take_length_add_append, List.take_succ_cons] using h.take (a.length+(m+1))
    rw [show n = a.length + (m+1) by omega]
    simp only [List.take_length_add_append, List.drop_length_add_append,
      List.take_succ_cons, List.drop_succ_cons, hf _ _ _ _ _ _ (e v hv) (e w hw) (e _ hz),
      add_mul]

end Malcev.Words
