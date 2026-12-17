module
public import Malcev.ShiftCut
public import Malcev.Division

/-! # The two-term condition in both word rings -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words.Poly

variable {t : Bool} {p a b q z : Poly t} {m k n : ℕ} {u : Word}

theorem same_slice (B : Subring (Poly t)) (h : Across p a b q m 0 n) (hu : b.cf u = 1) (eu : u.length = m) :
    ∃ z ∈ B, Bounded z 0 ∧ SliceFor z a q 0 n := by
  have H (r s : Word) (er : r.length = m) (es : s.length = n) (l : Legal t (r++s)) :
      p.cf r * a.cf s = b.cf r * q.cf s := by
    simpa using h r [] s er rfl es (by simpa using l)
  have e (w : Word) (ew : w.length = n) (l : Legal t w) :
      q.cf w = p.cf u * a.cf w := by
    have eq := complete_cut H (b.valid u (by rw [hu]; exact one_ne_zero)) l eu ew
    rwa [hu, one_mul, eq_comm] at eq
  rcases bit (p.cf u) with ep|ep
  · refine ⟨0,B.zero_mem,by intro v hv; exact (hv rfl).elim,?_⟩
    intro v w ev ew l
    rw [List.length_eq_zero_iff.mp ev,List.nil_append,e _ ew l.right_of_append,ep,zero_cf]
  · refine ⟨1,B.one_mem,fun v hv => by rw [unit_ne hv]; exact Nat.zero_le _,?_⟩
    intro v w ev ew l
    rw [List.length_eq_zero_iff.mp ev,List.nil_append,e _ ew l.right_of_append,ep,one_nil]

theorem across_of_drop (bp : p.Bounded (m+k)) (ba : a.Bounded n) (bb : b.Bounded m)
    (bq : q.Bounded (k+n)) (h : ht (p*a+b*q) ≤ m+k+n) : Across p a b q m k n := by
  intro u v w eu ev ew l
  have vanish : (p*a+b*q).cf ((u++v)++w) = 0 := by
    apply vanish_above
    rwa [List.length_append, List.length_append, eu, ev, ew]
  rw [add_cf, cut_at l bp ba (by simp [eu,ev]) ew, List.append_assoc] at vanish
  rw [List.append_assoc] at l
  rwa [cut_at l bb bq eu (by simp [ev,ew]), CharTwo.add_eq_zero] at vanish

theorem drop_slice (h : SliceFor z a q k n) (bz : z.Bounded k) (ba : a.Bounded n)
    (bq : q.Bounded (k+n)) : ht (q+z*a) ≤ k+n := by
  apply drop_if (bq.add (bz.mul ba))
  intro w ew lw
  have e₁ : (w.take k).length = k := by rw [List.length_take]; omega
  have e₂ : (w.drop k).length = n := by rw [List.length_drop]; omega
  have l : Legal t (w.take k ++ w.drop k) := by rwa [List.take_append_drop]
  conv_lhs => arg 2; rw [← List.take_append_drop k w]
  rw [add_cf, cut_at l bz ba e₁ e₂, h _ _ e₁ e₂ l, CharTwo.add_self_eq_zero]

theorem slide_in {B : Subring (Poly t)} (st : Stable B p)
    (hb : b ≠ 0) (hbp : ht b ≤ ht p) (h : ht (p*a+b*q) < ht (p*a)) :
    ∃ z ∈ B, ht (p+b*z) < ht p ∧ ht (q+z*a) < ht q := by
  obtain ⟨e,hp,ha,hb',_⟩ := ht_tie h
  obtain ⟨m,em,u,eu,hu⟩ := nonzero_height hb
  obtain ⟨n,en,_⟩ := nonzero_height (nz_of_ht ha)
  let k := ht p - ht b
  have ep : ht p = m+k+1 := by omega
  have eq : ht q = k+n+1 := by omega
  have top := ht_mul_eq hp ha
  have H := across_of_drop (at_most ep.le) (at_most en.le)
    (at_most em.le) (at_most eq.le) (by omega)
  have ex : ∃ z ∈ B, Bounded z k ∧ SliceFor z a q k n := by
    by_cases hk : k = 0
    · rw [hk] at H ⊢
      exact same_slice B H hu eu
    · exact shift_cut st H (at_most ep.le) hu eu hk
  obtain ⟨z,zm,bz,hz⟩ := ex
  have hq : ht (q+z*a) < ht q :=
    (Nat.lt_succ_of_le (drop_slice hz bz (at_most en.le) (at_most eq.le))).trans_eq eq.symm
  refine ⟨z,zm,ht_lt_cancel ha ?_,hq⟩
  have mul : ht (b*(q+z*a)) < ht (p*a) := by
    have := ht_prod_strict' hb' hq
    omega
  have rel : (p+b*z)*a + b*(q+z*a) = p*a+b*q := by
    rw [add_mul, mul_add, mul_assoc, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  exact ht_rev_lt (by rw [add_comm,rel]; exact h) mul

instance : Slide (Poly t) where
  step := by
    intro p a b q hb hbp h
    obtain ⟨z,_,e⟩ := slide_in (B := ⊤) (fun _ _ => Subring.mem_top _) hb hbp h
    exact ⟨z,e⟩

instance scaleSubring (B : Subring (Poly t)) : Scale B where
  ht x := ht (x : Poly t)
  one := ht_one
  zero := ht_zero
  pos h := Scale.pos (fun e => h (Subtype.ext e))
  small h := by
    rcases Scale.small h with e|e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Subtype.ext e)
  plus x y := Scale.plus (x : Poly t) (y : Poly t)
  times hx hy := Scale.times (fun e => hx (Subtype.ext e)) (fun e => hy (Subtype.ext e))

theorem slide_subring {B : Subring (Poly t)} (closed : ∀ p ∈ B, Stable B p) : Slide B where
  step := by
    intro p a b q hb hbp h
    obtain ⟨z,zm,e⟩ := slide_in (a := a.val) (b := b.val) (q := q.val) (closed _ p.property)
      (fun e => hb (Subtype.ext e)) hbp h
    exact ⟨⟨z,zm⟩,e⟩

end Malcev.Words.Poly
