module
public import Malcev.Orthogonal

/-! # Extracting the coefficient at a cut -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words.Poly

open Token
variable {t : Bool} {a b : Word} {f g h k : Poly t} {m n : ℕ}

def Bounded (f : Poly t) (m : ℕ) : Prop :=
  ∀ u : Word, f.cf u ≠ 0 → u.length ≤ m

theorem Bounded.mul (hf : f.Bounded m) (hg : g.Bounded n) : (f*g).Bounded (m+n) := by
  intro w hw
  obtain ⟨u,v,rfl,hu,hv⟩ := split hw
  rw [List.length_append]
  exact Nat.add_le_add (hf u hu) (hg v hv)

theorem Bounded.add (hf : f.Bounded m) (hg : g.Bounded m) : (f+g).Bounded m := by
  intro w hw
  by_cases e : f.cf w = 0
  · rw [add_cf,e,zero_add] at hw
    exact hg w hw
  exact hf w e

theorem cut (h : Legal t (a ++ b)) (hf : f.Bounded a.length) (hg : g.Bounded b.length) :
    (f*g).cf (a ++ b) = f.cf a * g.cf b := by
  rw [product _ _ h, conv, Finset.sum_eq_single_of_mem a.length
    (by simp)]
  · rw [List.take_left, List.drop_left]
  · intro j hj hn
    by_contra hc
    have u := hf _ (left_ne_zero_of_mul hc)
    have v := hg _ (right_ne_zero_of_mul hc)
    rw [List.length_take,List.length_append] at u
    rw [List.length_drop,List.length_append] at v
    rw [Finset.mem_range,List.length_append] at hj
    omega

theorem cut_at (h : Legal t (a ++ b)) (hf : f.Bounded m) (hg : g.Bounded n)
    (ha : a.length = m) (hb : b.length = n) :
    (f*g).cf (a ++ b) = f.cf a * g.cf b :=
  cut h (ha.symm ▸ hf) (hb.symm ▸ hg)

theorem sample_U (f : Poly t) (ha : Legal t a) (i : Tag) :
    AdditiveOn (fun v => f.cf (a ++ [U i v])) :=
  fun v w => f.lin a [] true i v w (end_U ha _ _) (end_U ha _ _) (end_U ha _ _)

theorem sample_W (f : Poly t) (hb : Legal t b) (j : Tag) :
    AdditiveOn (fun w => f.cf (W j w :: b)) :=
  fun v w => f.lin [] b false j v w (start_W hb _ _) (start_W hb _ _) (start_W hb _ _)

/-- An equality at fixed lengths on legal concatenations is already an
equality on the entire Cartesian product. -/
theorem complete_cut
    (H : ∀ u v : Word, u.length = m → v.length = n → Legal t (u ++ v) →
      f.cf u * g.cf v = h.cf u * k.cf v)
    (ha : Legal t a) (hb : Legal t b) (ea : a.length = m) (eb : b.length = n) :
    f.cf a * g.cf b = h.cf a * k.cf b := by
  by_cases l : Legal t (a ++ b)
  · exact H a b ea eb l
  obtain ⟨p,q,i,j,v,w,rfl,rfl⟩ := boundary ha hb l
  have hp := ha.left_of_append
  have hq := hb.tail
  refine extend_orthogonal (f.sample_U hp i) (g.sample_W hq j)
    (h.sample_U hp i) (k.sample_W hq j) (fun x y e => ?_) v w
  exact H _ _ (by simpa using ea) (by simpa using eb) (bridge hp hq e)

end Malcev.Words.Poly
