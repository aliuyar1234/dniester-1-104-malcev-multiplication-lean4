module
public import Malcev.Words

/-!
# Binary word coding

Place a one at every start of a letter. The width of the letter is
its index plus one. The total width supplies a last delimiter.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words.Code

def index := Classical.choose (Countable.exists_injective_nat Token)

theorem index_injective : Function.Injective index :=
  Classical.choose_spec (Countable.exists_injective_nat Token)

def ticks (u : Word) : ℕ := u.foldr (fun x b => index x + 1 + b) 0

def bits (u : Word) : ℕ := u.foldr (fun x b => 1 + 2 ^ (index x + 1) * b) 0

@[simp] theorem ticks_nil : ticks [] = 0 := rfl

@[simp] theorem bits_nil : bits [] = 0 := rfl

theorem ticks_cons (x : Token) (u : Word) :
    ticks (x::u) = index x + 1 + ticks u := rfl

theorem bits_cons (x : Token) (u : Word) :
    bits (x::u) = 1 + 2 ^ (index x + 1) * bits u := rfl

theorem ticks_append (u v : Word) : ticks (u++v) = ticks u + ticks v := by
  induction u with
  | nil => simp
  | cons x u ih => rw [List.cons_append, ticks_cons, ih, ticks_cons]; omega

theorem bits_append (u v : Word) : bits (u++v) = bits u + 2 ^ ticks u * bits v := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.cons_append, bits_cons, ih, bits_cons, ticks_cons, pow_add 2 (index x+1), Nat.mul_add,
      Nat.mul_assoc, Nat.add_assoc]

def packed (u : Word) := bits u + 2 ^ ticks u

theorem packed_nil : packed [] = 1 := rfl

theorem packed_cons (x : Token) (u : Word) :
    packed (x :: u) = 1 + 2 ^ (index x + 1) * packed u := by
  rw [packed,bits_cons,ticks_cons,pow_add 2 (index x+1),packed,Nat.mul_add,Nat.add_assoc]

theorem odd (u : Word) : packed u % 2 = 1 := by
  cases u with
  | nil => rfl
  | cons x u =>
    rw [packed_cons, pow_succ', Nat.mul_assoc]
    omega

theorem forbid {u v : Word} {n m : ℕ} (lt : n < m)
    (e : 2^n * packed u = 2^m * packed v) : False := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [Nat.add_assoc, pow_add, Nat.mul_assoc] at e
  have eq := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) e
  rw [pow_succ', Nat.mul_assoc] at eq
  have := odd u
  omega

theorem long (x : Token) (u : Word) : 1 < packed (x :: u) := by
  rw [packed_cons]
  have := odd u
  have := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := index x+1))
    (by omega : 0 < packed u)
  omega

theorem packed_injective : Function.Injective packed := by
  intro u
  induction u with
  | nil =>
    intro v e
    cases v with
    | nil => rfl
    | cons x v => exact ((long x v).ne e).elim
  | cons x u ih =>
    intro v e
    cases v with
    | nil => exact ((long x u).ne' e).elim
    | cons y v =>
      rw [packed_cons,packed_cons] at e
      have h := Nat.add_left_cancel e
      have eq : index x+1 = index y+1 := le_antisymm
        (le_of_not_gt fun l => forbid l h.symm) (le_of_not_gt fun l => forbid l h)
      have xy := index_injective (Nat.succ.inj eq)
      subst y
      rw [ih (Nat.mul_left_cancel (Nat.pow_pos (by decide)) h)]

theorem unique {u v : Word} (e : ticks u = ticks v) (h : bits u = bits v) : u = v :=
  packed_injective (by rw [packed,packed,e,h])

end Malcev.Words.Code
