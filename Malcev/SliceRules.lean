module
public import Malcev.WordDivision

/-! # Slicing products that start with a linear form -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words

open Token

variable {t : Bool} {a d : Word} {P : V →+ V} {x : Token}

theorem Fits.tail (h : Fits t (x :: d) P) : Fits t d P :=
  ⟨h.1.tail, fun j w => (h.2 j w).tail⟩

theorem fits_empty (t : Bool) (P : V →+ V) : Fits t [] P :=
  ⟨.nil, fun _ _ => .singleton _⟩

namespace Poly

variable {p q : Poly t}

def Linear (p : Poly t) : Prop :=
  ∀ a, p.cf a ≠ 0 → a.length = 1

theorem Linear.empty (h : Linear p) : p.cf [] = 0 := by
  by_contra hn
  exact Nat.zero_ne_one (h [] hn)

theorem Linear.cons (h : Linear p) (q : Poly t) (ha : Legal t (x::a)) :
    (p*q).cf (x::a) = p.cf [x] * q.cf a := by
  have e : (fun w : Word => p.cf (x :: w)) = fun w => p.cf [x] * unit w := by
    funext w
    cases w with
    | nil => simp [unit]
    | cons y w =>
      simp only [unit, mul_zero]
      by_contra hn
      have := h _ hn
      simp at this
  rw [product _ _ ha, conv_cons,e,h.empty,zero_mul,add_zero,conv_scale,unit_conv]

theorem Linear.slice (h : Linear p) (main : Bool) (fit : Fits t [] P) :
    Linear (p.slice main fit) := by
  intro w hw
  have l := (p.slice main fit).valid w hw
  rw [slice_cf _ _ fit l] at hw
  rcases p.sample_support [] P main hw with hw'|⟨j,u,a,rfl,hw'⟩
  · exact h _ hw'
  · exact h (W j (P u) :: a) hw'

theorem Linear.empty_slice_mul (h : Linear p) (q : Poly t)
    (main : Bool) (fit : Fits t [] P) :
    (p*q).slice main fit = p.slice main fit * q := by
  apply ext_legal
  intro a ha
  rw [slice_cf _ _ fit ha]
  have hs := h.slice main fit
  cases a with
  | nil =>
    rw [product _ _ ha, conv_nil, hs.empty, zero_mul]
    simp [sample,product _ _ ha,conv_nil,h.empty]
  | cons x d =>
    rw [hs.cons _ ha, slice_cf _ _ fit (.singleton _)]
    rcases x with n|⟨(_|_),j,u⟩
    · cases main <;> simp [sample,h.cons _ ha]
    · exact h.cons q (start_W ha.tail _ _)
    · cases main <;> simp [sample,h.cons _ ha]

theorem Linear.slice_mul (h : Linear p) (q : Poly t)
    (main : Bool) (fit : Fits t (x::d) P) (ha : Legal t a) :
    ((p*q).slice main fit).cf a = p.cf [x] * (q.slice main fit.tail).cf a := by
  rw [slice_cf _ _ fit ha, slice_cf _ _ fit.tail ha]
  cases a with
  | nil => cases main <;> simp [sample,h.cons _ fit.1]
  | cons r b =>
    by_cases hr : ∃ j u, r = W j u
    · obtain ⟨j,u,rfl⟩ := hr
      rw [sample_W_eq,sample_W_eq]
      exact h.cons q (fit.start ha.tail j u)
    rw [not_exists] at hr
    have hne : ∀ j u, r ≠ W j u := fun j u e => hr j ⟨u,e⟩
    rw [sample_other _ _ _ _ _ hne, sample_other _ _ _ _ _ hne]
    split
    · exact h.cons q (not_W fit.1 ha hne)
    · rw [mul_zero]

theorem slice_add (p q : Poly t) (main : Bool) (fit : Fits t d P) :
    (p+q).slice main fit = p.slice main fit + q.slice main fit := by
  apply ext_legal
  intro a ha
  rw [add_cf, slice_cf _ _ fit ha, slice_cf _ _ fit ha, slice_cf _ _ fit ha]
  rcases a with _|⟨(n|⟨(_|_),j,u⟩),b⟩ <;> cases main <;> simp [sample]

theorem slice_zero (main : Bool) (fit : Fits t d P) : (0 : Poly t).slice main fit = 0 := by
  apply ext_legal
  intro a ha
  rw [slice_cf _ _ fit ha]
  rcases a with _|⟨(n|⟨(_|_),j,u⟩),b⟩ <;> simp [sample]

theorem slice_one (main : Bool) (fit : Fits t d P) :
    Scalar ((1 : Poly t).slice main fit) := by
  apply Scale.small
  apply mass_of_bounded (m := 0)
  intro w hw
  have l := ((1 : Poly t).slice main fit).valid w hw
  rw [slice_cf _ _ fit l] at hw
  rcases (1 : Poly t).sample_support d P main hw with hw'|⟨j,u,a,rfl,hw'⟩
  · rw [(List.append_eq_nil_iff.mp (unit_ne hw')).2]
    exact Nat.zero_le _
  · have := (List.append_eq_nil_iff.mp (unit_ne hw')).2
    contradiction

end Poly
end Malcev.Words
