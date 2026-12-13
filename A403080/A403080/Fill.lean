module

public import A403080.Blocks

/-! # Pair consecutive positions in the gaps between the chosen holes -/

@[expose] public section
namespace A403080

def jump (first t : ℕ) : ℕ := if t%2 = first then t+1 else t-1

def single (a t : ℕ) : ℕ := if t < a then jump 0 t else jump 1 t

def doubleGap (z : P) (t : ℕ) : ℕ :=
  if (z.1 < t ∧ t < z.2) ∨ (z.2 < t ∧ t < z.1) then jump 1 t else jump 0 t

def Consecutive (t u : ℕ) : Prop := t+1 = u ∨ u+1 = t

theorem jump_ok {t L : ℕ} (he : L%2 = 0) (ht : t < L) :
    jump 0 t < L ∧ Consecutive t (jump 0 t) ∧ jump 0 (jump 0 t) = t := by
  unfold Consecutive jump
  split_ifs <;> omega

theorem single_ok {a t L : ℕ} (ho : L%2 = 1) (ha : a < L) (he : a%2 = 0)
    (ht : t < L) (hne : t ≠ a) :
    single a t < L ∧ single a t ≠ a ∧ Consecutive t (single a t) ∧
    single a (single a t) = t := by
  unfold Consecutive single jump
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
theorem double_ok {z : P} {t L : ℕ} (he : L%2 = 0) (hz : Valid L z)
    (ht : t < L) (hx : t ≠ z.1) (hy : t ≠ z.2) :
    doubleGap z t < L ∧ doubleGap z t ≠ z.1 ∧ doubleGap z t ≠ z.2 ∧
    Consecutive t (doubleGap z t) ∧ doubleGap z (doubleGap z t) = t := by
  unfold Valid at hz
  unfold Consecutive doubleGap jump
  split_ifs <;> omega

/-- A plan specifies the two positions on each of the n middle lines.
Only the values at r < n are used in the construction. -/
structure Plan (n : ℕ) where
  pair : ℕ → P
  ok : ∀ r, r < n → Valid (len n (4*r+1)) (pair r)

namespace Plan
variable {n r t : ℕ} (S : Plan n)

def left (r : ℕ) : ℕ := port n (4*r+1) (4*r) (S.pair r).1
def right (r : ℕ) : ℕ := port n (4*r+1) (4*r+2) (S.pair r).2

theorem left_ok (hr : r < n) :
    S.left r < len n (4*r) ∧ S.left r % 2 = 0 ∧
    Across n (4*r+1) (4*r) (S.pair r).1 (S.left r) :=
  port_ok (by unfold len; omega) (S.ok r hr).1 (by omega) (by omega)

theorem right_ok (hr : r < n) :
    S.right r < len n (4*r+2) ∧ S.right r % 2 = 0 ∧
    Across n (4*r+1) (4*r+2) (S.pair r).2 (S.right r) :=
  port_ok (by unfold len; omega) (S.ok r hr).2.1 (by omega) (by omega)

theorem distinct (hr : r < n) : (S.pair r).1 ≠ (S.pair r).2 := by
  have := (S.ok r hr).2.2
  omega

/-- The fourth line in each group has no holes. In the last group
this line is empty. -/
def act (d t : ℕ) : P :=
  let r := d/4
  let z := S.pair r
  if d%4 = 0 then
    if t = S.left r then (4*r+1,z.1) else (d,single (S.left r) t)
  else if d%4 = 1 then
    if t = z.1 then (4*r,S.left r)
    else if t = z.2 then (4*r+2,S.right r)
    else (d,doubleGap z t)
  else if d%4 = 2 then
    if t = S.right r then (4*r+1,z.2) else (d,single (S.right r) t)
  else (d,jump 0 t)

def f (p : P) : P := if Inside n p then S.act p.1 p.2 else p

theorem at_left (ht : t < len n (4*r)) : S.f (4*r,t) =
    if t = S.left r then (4*r+1,(S.pair r).1) else (4*r,single (S.left r) t) := by
  rw [f, ite_eq_left (show Inside n (4*r,t) from ht)]
  simp only [act, show 4*r/4 = r by omega, show 4*r%4 = 0 by omega, ite_true]

theorem at_center (ht : t < len n (4*r+1)) : S.f (4*r+1,t) =
    if t = (S.pair r).1 then (4*r,S.left r)
    else if t = (S.pair r).2 then (4*r+2,S.right r)
    else (4*r+1,doubleGap (S.pair r) t) := by
  rw [f, ite_eq_left (show Inside n (4*r+1,t) from ht)]
  simp only [act, show (4*r+1)/4 = r by omega, show (4*r+1)%4 = 1 by omega,
    ite_true, Nat.one_ne_zero, ite_false]

theorem at_right (ht : t < len n (4*r+2)) : S.f (4*r+2,t) =
    if t = S.right r then (4*r+1,(S.pair r).2) else (4*r+2,single (S.right r) t) := by
  rw [f, ite_eq_left (show Inside n (4*r+2,t) from ht)]
  simp only [act, show (4*r+2)/4 = r by omega, show (4*r+2)%4 = 2 by omega,
    ite_true, show (2:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 1 by decide, ite_false]

theorem at_plain (ht : t < len n (4*r+3)) : S.f (4*r+3,t) = (4*r+3,jump 0 t) := by
  rw [f, ite_eq_left (show Inside n (4*r+3,t) from ht)]
  simp only [act, show (4*r+3)%4 = 3 by omega, show (3:ℕ) ≠ 0 by decide,
    show (3:ℕ) ≠ 1 by decide, show (3:ℕ) ≠ 2 by decide, ite_false]

end Plan
end A403080
