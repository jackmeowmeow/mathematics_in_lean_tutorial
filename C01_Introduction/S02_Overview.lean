module
public import MIL.Common

open Nat

-- In natural language we would write "2 ∈ ℕ"
-- Instead in Lean we write "2 : ℕ"

-- These are pieces of data.
#check 2 + 2

-- + is a high level notation for:
#check Nat.add

-- So we can safely write `2 + 2` instead of `Nat.add 2 2`.

def f (x : ℕ) :=
  x + 3

-- This is a ℕ → ℕ
#check f

-- These are propositions, of type `Prop`.
#check 2 + 2 = 4

-- Years ago this would have been a HUGE result, now it is done.
def FermatLastTheorem :=
  ∀ x y z n : ℕ, n > 2 ∧ x * y * z ≠ 0 → x ^ n + y ^ n ≠ z ^ n

#check FermatLastTheorem

-- These are proofs of propositions.
theorem easy : 2 + 2 = 4 :=
  rfl

#check easy

theorem hard : FermatLastTheorem :=
  sorry

#check hard

-- Look at the ipad notes:
-- Here are some proofs.
example : ∀ m n : Nat, Even n → Even (m * n) :=
  -- this is the function that we constructed on the ipad,
  fun m n ⟨k, (hk : n = k + k)⟩ ↦
  -- here we write down the explicit term
  have hmn : m * n = m * k + m * k := by rw [hk, mul_add]
  show ∃ l, m * n = l + l from ⟨_, hmn⟩

example : ∀ m n : Nat, Even n → Even (m * n) :=
fun m n ⟨k, hk⟩ ↦ ⟨m * k, by rw [hk, mul_add]⟩

example : ∀ m n : Nat, Even n → Even (m * n) := by
  -- Say `m` and `n` are natural numbers, and assume `n = 2 * k`.
  rintro m n ⟨k, hk⟩
  -- We need to prove `m * n` is twice a natural number. Let's show it's twice `m * k`.
  use m * k
  -- Substitute for `n`,
  rw [hk]
  -- and now it's obvious.
  ring

example : ∀ m n : Nat, Even n → Even (m * n) := by
  rintro m n ⟨k, hk⟩; use m * k; rw [hk]; ring

example : ∀ m n : Nat, Even n → Even (m * n) := by
  intros; simp [*, parity_simps]
