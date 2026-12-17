module
public import Malcev.Runs
public import Mathlib.Algebra.Ring.Regular

/-! # Infinitely many letter classes on two symbols -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words

open Token Poly

variable {t : Bool} {k : ℕ}

theorem no_cut (hk : 0 < k) (p q : Poly t) (hp : 1 < ht p) (hq : 1 < ht q)
    (h : ht (doubleRun t k+p*q) < ht (doubleRun t k)) : False := by
  obtain ⟨m,em,_⟩ := nonzero_height (nz_of_ht (Nat.zero_lt_of_lt hp))
  obtain ⟨n,en,_⟩ := nonzero_height (nz_of_ht (Nat.zero_lt_of_lt hq))
  have tie := ht_drop h
  have eq := ht_mul_eq (Nat.zero_lt_of_lt hp) (Nat.zero_lt_of_lt hq)
  rw [double_height t hk] at tie h
  have e : k = m+n := by omega
  subst k
  have test (i j : ℕ) :
      (doubleRun t (m+n)).cf (run i m ++ run j n) = p.cf (run i m)*q.cf (run j n) := by
    have z : (doubleRun t (m+n)+p*q).cf (run i m ++ run j n) = 0 :=
      vanish_above (by rw [List.length_append,length_run,length_run]; omega)
    rwa [add_cf,cut_at (runs_legal _ _ _ _ _) (at_most em.le) (at_most en.le)
      (length_run i m) (length_run j n),CharTwo.add_eq_zero] at z
  have a := test 0 0
  have b := test 1 1
  rw [← run_add,runs_left _ hk] at a
  rw [← run_add,runs_right _ hk] at b
  have x : p.cf (run 0 m) = 1 := bit_one (fun z => one_ne_zero (by rw [a,z,zero_mul]))
  have y : q.cf (run 1 n) = 1 := bit_one (fun z => one_ne_zero (by rw [b,z,mul_zero]))
  have z := test 0 1
  rw [mixed _ (by omega) (by omega),x,y,one_mul] at z
  exact zero_ne_one z

namespace Model

instance : IsDomain (Model t) := by
  have : IsCancelMulZero (Model t) := NoZeroDivisors.toIsCancelMulZero
  exact ⟨⟩

theorem ordinary (t i : Bool) : letter t i.toNat ∈ forms t := by
  intro w hw
  exact ⟨_,by cases i; exact .inl rfl; exact .inr (.inl rfl),letter_ne hw⟩

def gen (t i : Bool) : Model t := ⟨_,Subring.subset_closure (ordinary t i)⟩

theorem gen_letter (t i : Bool) : Letter (gen t i) := letter_low (letter_height _ _)

def sequence (t : Bool) (n : ℕ) := gen t false ^ (n+1) + gen t true ^ (n+1)

theorem sequence_val (t : Bool) (n : ℕ) : (sequence t n).val = doubleRun t (n+1) := by
  rw [sequence,Subring.coe_add,Subring.coe_pow,Subring.coe_pow]
  rfl

theorem height_seq (t : Bool) (n : ℕ) : ht (sequence t n) = n+2 := by
  change ht (sequence t n).val = _
  rw [sequence_val, double_height _ (Nat.succ_pos _)]

theorem sequence_letter (t : Bool) (n : ℕ) : Letter (sequence t n) := by
  apply letter_of_nosplit (by rw [height_seq]; omega)
  intro p q hp hq h
  change ht ((sequence t n).val + p.val*q.val) < ht (sequence t n).val at h
  rw [sequence_val] at h
  exact no_cut (Nat.succ_pos _) p.val q.val hp hq h

theorem exists_mark (B : Marking (Model t)) (n : ℕ) :
    ∃ y : B.Basis, ht y.val = n+2 := by
  have h := sequence_letter t n
  have e := height_seq t n
  by_cases m : B.marked (sequence t n)
  · exact ⟨⟨_,h,m⟩,e⟩
  · exact ⟨⟨_,h.shift,(B.flip _).mpr m⟩,
      (ht_add_of_lt (show ht (1 : Model t) < ht (sequence t n) by rw [ht_one]; exact h.1)).trans e⟩

instance (B : Marking (Model t)) : Infinite B.Basis := by
  choose g h using exists_mark B
  exact Infinite.of_injective g (fun i j e => by have := h i; rw [e,h] at this; omega)

instance : Infinite (Model t) := by
  apply Infinite.of_injective (sequence t)
  intro i j h
  have e := height_seq t i
  rw [h,height_seq] at e
  omega

end Model
end Malcev.Words
