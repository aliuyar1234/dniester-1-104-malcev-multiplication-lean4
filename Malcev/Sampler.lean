module
public import Malcev.Highest

/-!
# Slices with a linear change of the initial vector

On words beginning with W we change just that vector. On the other
words we either take the ordinary slice or set the value to zero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words

open Token
open scoped Classical

variable {t : Bool} {a b : Word} {i : Tag} {v : V} {P : V →+ V}

def Fits (t : Bool) (a : Word) (P : V →+ V) : Prop :=
  Legal t a ∧ ∀ j w, Legal t (a ++ [W j (P w)])

theorem Fits.start (h : Fits t a P) (hb : Legal t b) (j : Tag) (w : V) :
    Legal t (a ++ W j (P w) :: b) :=
  List.isChain_split.mpr ⟨h.2 j w, start_W hb j (P w)⟩

theorem not_W {x : Token} (ha : Legal t a) (hb : Legal t (x::b))
    (hx : ∀ j w, x ≠ W j w) : Legal t (a ++ x :: b) := by
  by_contra hn
  obtain ⟨_,_,_,j,_,w,_,e⟩ := boundary ha hb hn
  exact hx j w (List.cons.inj e).1

namespace Poly

variable (f : Poly t) (a : Word) (P : V →+ V) (main : Bool)

def sample : Series
  | .vec false j w :: d => f.cf (a ++ W j (P w) :: d)
  | d => if main then f.cf (a ++ d) else 0

theorem sample_W_eq (j : Tag) (w : V) (d : Word) :
    f.sample a P main (W j w :: d) = f.cf (a ++ W j (P w) :: d) := rfl

theorem sample_other {x : Token} (d : Word) (hx : ∀ j w, x ≠ W j w) :
    f.sample a P main (x :: d) = if main then f.cf (a ++ x :: d) else 0 := by
  rcases x with n|⟨(_|_),j,w⟩
  · rfl
  · exact (hx _ _ rfl).elim
  · rfl

theorem sample_support {d : Word} (h : f.sample a P main d ≠ 0) :
    f.cf (a ++ d) ≠ 0 ∨ ∃ j w b, d = W j w :: b ∧ f.cf (a ++ W j (P w) :: b) ≠ 0 := by
  rcases d with _|⟨(n|⟨(_|_),j,w⟩),b⟩
  · left; cases main <;> simp_all [sample]
  · left; cases main <;> simp_all [sample]
  · exact .inr ⟨j,w,b,rfl,h⟩
  · left; cases main <;> simp_all [sample]

theorem sample_finite : (Function.support (f.sample a P main)).Finite := by
  let cut (d : Word) := d.drop a.length
  let first (p : Tag × V) := W p.1 p.2
  let endpart (d : Word) := (cut d).tail
  apply ((f.finite.image cut).union ((Set.finite_range first).image2 (· :: ·)
    (f.finite.image endpart))).subset
  intro d hd
  rcases f.sample_support a P main hd with h|⟨j,w,b,rfl,h⟩
  · exact .inl ⟨a++d,h,List.drop_left⟩
  · exact .inr ⟨W j w, ⟨(j,w),rfl⟩, b, ⟨_,h,by simp [endpart,cut]⟩, rfl⟩

variable {a P}

theorem sample_linear (ha : Fits t a P) : LinearOn t (f.sample a P main) := by
  intro d b s i v w hv hw hz
  cases d with
  | nil =>
    cases s with
    | false =>
      have hb : Legal t b := hv.tail
      change f.cf (a ++ W i (P (v+w)) :: b) =
        f.cf (a ++ W i (P v) :: b) + f.cf (a ++ W i (P w) :: b)
      rw [map_add]
      exact f.lin a b false i _ _ (ha.start hb i v) (ha.start hb i w)
        (by rw [← map_add]; exact ha.start hb i (v+w))
    | true =>
      simp only [List.nil_append, sample]
      split
      · exact f.lin a b true i v w (not_W ha.1 hv (by simp [W]))
          (not_W ha.1 hw (by simp [W])) (not_W ha.1 hz (by simp [W]))
      · rw [zero_add]
  | cons x d =>
    rw [List.cons_append] at hv hw hz
    simp only [List.cons_append]
    by_cases h : ∃ j u, x = W j u
    · obtain ⟨j,u,rfl⟩ := h
      have ok (y : V) (e : Legal t (W j u :: (d ++ vec s i y :: b))) :
          Legal t ((a ++ W j (P u) :: d) ++ vec s i y :: b) := by
        rw [List.append_assoc, List.cons_append]
        exact ha.start e.tail j u
      simp only [sample_W_eq]
      simpa only [List.append_assoc, List.cons_append] using
        f.lin _ _ _ _ _ _ (ok v hv) (ok w hw) (ok _ hz)
    · push Not at h
      have ok (y : V) (e : Legal t (x :: (d ++ vec s i y :: b))) :
          Legal t ((a ++ x :: d) ++ vec s i y :: b) := by
        rw [List.append_assoc, List.cons_append]
        exact not_W ha.1 e h
      simp only [f.sample_other a P main _ h]
      split
      · simpa only [List.append_assoc, List.cons_append] using
          f.lin _ _ _ _ _ _ (ok v hv) (ok w hw) (ok _ hz)
      · rw [zero_add]

def slice (ha : Fits t a P) : Poly t :=
  restrict t (f.sample a P main) (f.sample_finite a P main) (f.sample_linear main ha)

theorem slice_cf (ha : Fits t a P) (hb : Legal t b) :
    (f.slice main ha).cf b = f.sample a P main b := restrict_cf hb

theorem slice_bound (ha : Fits t a P) {n : ℕ} (hf : f.Bounded (a.length+n)) :
    (f.slice main ha).Bounded n := by
  intro d hd
  have h := (f.slice main ha).valid d hd
  rw [slice_cf _ _ ha h] at hd
  rcases f.sample_support a P main hd with e|⟨j,w,b,rfl,e⟩
  · have := hf _ e
    rw [List.length_append] at this
    omega
  · have := hf _ e
    rw [List.length_append, List.length_cons] at this
    rw [List.length_cons]
    omega

end Poly
end Malcev.Words
