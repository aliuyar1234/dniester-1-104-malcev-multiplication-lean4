module
public import Malcev.Cuts

/-! # Multiplicativity of the top degree -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words.Poly

open scoped Classical
variable {t : Bool} {f g : Poly t} {m : ℕ} {a : Word}

def mass (f : Poly t) : ℕ :=
  f.finite.toFinset.sup fun w => w.length+1

theorem mass_of (h : f.cf a ≠ 0) : a.length+1 ≤ f.mass :=
  Finset.le_sup (f := fun w : Word => w.length+1) (f.finite.mem_toFinset.mpr h)

theorem mass_bound (h : ∀ a, f.cf a ≠ 0 → a.length+1 ≤ m) : f.mass ≤ m :=
  Finset.sup_le fun a ha => h a (f.finite.mem_toFinset.mp ha)

theorem top (hf : f ≠ 0) : ∃ a : Word, f.cf a ≠ 0 ∧ f.mass = a.length+1 := by
  have ne : f.finite.toFinset.Nonempty := by
    by_contra hn
    apply hf
    apply ext
    intro a
    by_contra ha
    exact hn ⟨a, f.finite.mem_toFinset.mpr ha⟩
  obtain ⟨a,ha,e⟩ := Finset.exists_mem_eq_sup _ ne (fun w : Word => w.length+1)
  exact ⟨a,f.finite.mem_toFinset.mp ha,e⟩

theorem bounded_of_mass (h : f.mass ≤ m+1) : f.Bounded m :=
  fun _ hw => Nat.le_of_succ_le_succ ((mass_of hw).trans h)

theorem mass_of_bounded (h : f.Bounded m) : f.mass ≤ m+1 :=
  mass_bound fun a ha => Nat.succ_le_succ (h a ha)

theorem mass_mul (hf : f ≠ 0) (hg : g ≠ 0) :
    (f*g).mass + 1 = f.mass + g.mass := by
  obtain ⟨a,ha,ea⟩ := top hf
  obtain ⟨b,hb,eb⟩ := top hg
  have bf := bounded_of_mass ea.le
  have bg := bounded_of_mass eb.le
  have up := mass_of_bounded (bf.mul bg)
  by_contra h
  have low : (f*g).mass ≤ a.length+b.length := by omega
  have vanish_top (u v : Word) (eu : u.length = a.length) (ev : v.length = b.length)
      (l : Legal t (u++v)) :
      f.cf u * g.cf v = (0 : Poly t).cf u * (0 : Poly t).cf v := by
    rw [← cut_at l bf bg eu ev, zero_cf, zero_mul]
    by_contra hn
    have := mass_of hn
    rw [List.length_append] at this
    omega
  have e := complete_cut vanish_top (f.valid a ha) (g.valid b hb) rfl rfl
  rw [zero_cf, zero_mul] at e
  rw [bit_one ha, one_mul] at e
  exact hb e

theorem mass_add (f g : Poly t) : (f+g).mass ≤ max f.mass g.mass := by
  apply mass_bound
  intro a ha
  by_cases h : f.cf a = 0
  · rw [add_cf,h,zero_add] at ha
    exact le_max_of_le_right (mass_of ha)
  exact le_max_of_le_left (mass_of h)

theorem mass_small (h : f.mass ≤ 1) : Scalar f := by
  have hv (x : Token) (a : Word) : f.cf (x :: a) = 0 := by
    by_contra hn
    have := mass_of hn
    rw [List.length_cons] at this
    omega
  rcases bit (f.cf []) with e|e
  · left
    exact ext (by rintro (_|⟨x,a⟩); exact e; exact hv x a)
  · right
    exact ext (by rintro (_|⟨x,a⟩); exact e; exact hv x a)

instance : Scale (Poly t) where
  ht := mass
  zero := Nat.eq_zero_of_le_zero (mass_bound (by simp))
  one := by
    apply Nat.le_antisymm
    · apply mass_bound
      intro a ha
      rw [unit_ne ha]
      exact Nat.le_refl _
    · exact mass_of (a := []) (by simp)
  pos := by
    intro x hx
    obtain ⟨a,_,h⟩ := top hx
    omega
  small := mass_small
  plus := mass_add
  times := mass_mul

theorem nonzero_height (hf : f ≠ 0) :
    ∃ n : ℕ, ht f = n+1 ∧ ∃ a : Word, a.length = n ∧ f.cf a = 1 := by
  obtain ⟨a,ha,e⟩ := top hf
  exact ⟨a.length,e,a,rfl,bit_one ha⟩

theorem at_most (h : ht f ≤ m+1) : f.Bounded m := bounded_of_mass h

theorem vanish_above (h : ht f ≤ a.length) : f.cf a = 0 := by
  by_contra e
  exact (Nat.not_succ_le_self _) ((mass_of e).trans h)

theorem drop_if (h : f.Bounded m) (z : ∀ a : Word, a.length = m → Legal t a → f.cf a = 0) :
    ht f ≤ m := by
  apply mass_bound
  intro a ha
  have := h a ha
  have : a.length ≠ m := fun e => ha (z a e (f.valid _ ha))
  omega

instance : NoZeroDivisors (Poly t) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y e
    by_contra! hn
    exact nz_of_ht (ht_mul_pos (Scale.pos hn.1) (Scale.pos hn.2)) e

end Malcev.Words.Poly
