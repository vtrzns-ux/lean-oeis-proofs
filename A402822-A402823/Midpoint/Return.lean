module
public import Midpoint.Balance

/-!
A two-step return of the left part.  This is the tree-shape observation
underlying the earlier central-bit work on A179777 (see SEARCH.md).
The proof uses the factorization through two one-parameter tree families.
-/

@[expose] public section
namespace Midpoint
open Tree

def low (t : Tree) := N e (N j t)
def high (t : Tree) := N j (N t e)
def block (t : Tree) := N (N t j) j

theorem low_step (t : Tree) : advance (low t) = high (advance t) := rfl

theorem high_step (t : Tree) : advance (high t) = low (fork (grow t)) := by
  change N e (grow (N (grow t) e)) = _
  exact congrArg (N e) (fork₂ e e (grow_ne t))

theorem block_step (x y : Tree) :
    advance (block (N x y)) = N (advance (N x y)) (fork (low e)) := rfl

theorem block_return (x y : Tree) :
    fork (grow (advance (block (N x y)))) =
      block (wrap (fork (fork (advance (N x y))))) := by
  rw [block_step]
  have h : advance (N x y) ≠ e := grow_ne _
  rw [show grow (N (advance (N x y)) (fork (low e))) =
      N (grow (fork (low e))) (fork (advance (N x y))) from fork₂ _ e h]
  rfl

def locked : Tree → Bool
  | N e (N (N e e) (N (N (N _ _) (N e e)) (N e e))) => true
  | _ => false

theorem locked_iff (t : Tree) :
    locked t = true ↔ ∃ x y, t = low (block (N x y)) := by
  constructor
  · unfold locked
    split
    · exact fun _ => ⟨_, _, rfl⟩
    · intro h
      contradiction
  · rintro ⟨x,y,rfl⟩
    rfl

theorem locked_step {t : Tree} (ht : locked t = true) :
    pen t = true ∧ pen (advance t) = false ∧ locked (advance (advance t)) = true := by
  obtain ⟨x,y,rfl⟩ := (locked_iff t).mp ht
  rw [low_step, high_step, block_return]
  exact ⟨rfl, rfl, rfl⟩

theorem locked_tail (s : Seed) (m : Nat) (hm : locked (part s m) = true) (k : Nat) :
    pen (part s (m+2*k)) = true ∧ pen (part s (m+2*k+1)) = false := by
  have hl : locked (part s (m+2*k)) = true := by
    induction k with
    | zero => exact hm
    | succ k ih =>
      rw [show m+2*(k+1) = m+2*k+1+1 by omega, part, part]
      exact (locked_step ih).2.2
  exact ⟨(locked_step hl).1, (locked_step hl).2.1⟩

end Midpoint
