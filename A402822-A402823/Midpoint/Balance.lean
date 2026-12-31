module
public import Midpoint.Tree

/-! Recover a midpoint height from two subtree sizes and one terminal bit. -/

@[expose] public section
namespace Midpoint
open Tree

def frame (l r : Tree) := wrap (N l r)
def grow (t : Tree) := fork (wrap t)
def advance (t : Tree) := grow (fork t)

theorem step_frame {l : Tree} (r : Tree) (hl : l ≠ e) :
    step (frame l r) = frame (grow r) (fork l) := by
  unfold step frame wrap grow
  rw [fork₂ r e hl]
  rfl

@[simp] theorem wt_grow (t : Tree) : wt (grow t) = wt t + 1 := by simp [grow,wrap]
@[simp] theorem wt_advance (t : Tree) : wt (advance t) = wt t + 1 := by simp [advance]

theorem grow_ne (t : Tree) : grow t ≠ e := fork_ne (by simp [wrap])

def part (s : Seed) : Nat → Tree
  | 0 => match s with
    | .a => N j e
    | .b => N e j
  | m+1 => advance (part s m)

@[simp] theorem part_wt (s : Seed) (m : Nat) : wt (part s m) = m+2 := by
  induction m with
  | zero => cases s <;> rfl
  | succ m ih => rw [part, wt_advance, ih]

theorem part_ne (s : Seed) (m : Nat) : part s m ≠ e := by
  intro h
  have := part_wt s m
  rw [h, wt_e] at this
  omega

theorem frame_even (s : Seed) (m : Nat) :
    ∃ r, row s (2*m+2) = frame (part s m) r ∧ wt r = m := by
  induction m with
  | zero => exact ⟨e, by cases s <;> rfl, rfl⟩
  | succ m ih =>
    obtain ⟨r,hr,hw⟩ := ih
    refine ⟨fork (grow r), ?_, by simp [hw]⟩
    rw [show 2*(m+1)+2 = 2*m+2+1+1 by omega, row_step s _ (by omega),
        row_step s _ (by omega), hr, step_frame r (part_ne s m),
        step_frame _ (grow_ne r), part]
    rfl

theorem frame_odd (s : Seed) (m : Nat) :
    ∃ l r, row s (2*m+3) = frame l r ∧ wt r = wt l + 1 := by
  obtain ⟨r,hr,hw⟩ := frame_even s m
  refine ⟨grow r, fork (part s m), ?_, by simp [hw]⟩
  rw [row_step s (2*m+2) (by omega), hr, step_frame r (part_ne s m)]

/-- Penultimate bit of a nonempty tree's word. -/
def pen : Tree → Bool
  | e => false
  | N l r => match r with
    | e => match l with
      | e => true
      | N _ _ => false
    | N _ _ => pen r

theorem word_end (t : Tree) (ht : t ≠ e) :
    ∃ w, word t = w ++ [pen t, false] := by
  induction t with
  | e => contradiction
  | N l r il ir =>
    cases r with
    | N a b =>
      obtain ⟨v,hv⟩ := ir (by simp)
      refine ⟨true :: (word l ++ false :: v), ?_⟩
      change true :: (word l ++ false :: word (N a b)) = _ ++ [pen (N a b),false]
      rw [hv]
      simp [List.append_assoc]
    | e =>
      cases l with
      | e => exact ⟨[], rfl⟩
      | N a b =>
        obtain ⟨v,hv⟩ := il (by simp)
        refine ⟨true :: (v ++ [pen (N a b)]), ?_⟩
        change true :: (word (N a b) ++ [false]) = _ ++ [false,false]
        rw [hv]
        simp [List.append_assoc]

theorem middle_prefix (t : Tree) (a b : List Bool)
    (h : word t = a ++ b) (ha : a.length = wt t) :
    middle t = rise a := by
  unfold middle
  rw [word_length, show 2 * wt t / 2 = wt t by omega, h, List.take_left' ha]

theorem middle_odd (l r : Tree) (h : wt r = wt l + 1) : middle (frame l r) = 1 := by
  let a := true :: true :: (word l ++ [false])
  have he : word (frame l r) = a ++ (word r ++ [false]) := by
    simp [frame, wrap, word, a, List.append_assoc]
  have hw : a.length = wt (frame l r) := by
    simp [a, frame, wrap, h]; omega
  rw [middle_prefix _ _ _ he hw]
  simp [rise, a, word_counts]; omega

theorem middle_even (l r : Tree) (h : wt l = wt r + 2) :
    middle (frame l r) = if pen l then 2 else 4 := by
  have hl : l ≠ e := by intro he; rw [he, wt_e] at h; omega
  obtain ⟨w,hw⟩ := word_end l hl
  have hlen := word_length l
  rw [hw, List.length_append] at hlen
  have len₂ : [pen l, false].length = 2 := rfl
  let a := true :: true :: w
  have he : word (frame l r) = a ++ ([pen l, false, false] ++ word r ++ [false]) := by
    simp [frame, wrap, word, a, hw, List.append_assoc]
  have ha : a.length = wt (frame l r) := by
    simp [a, frame, wrap]; omega
  rw [middle_prefix _ _ _ he ha]
  have hup := word_counts l true
  have hdown := word_counts l false
  rw [hw] at hup hdown
  cases hb : pen l <;> simp [hb, rise, a] at hup hdown ⊢ <;> omega

theorem odd_height (s : Seed) (m : Nat) : height s (2*m+1) = 1 := by
  cases m with
  | zero => cases s <;> rfl
  | succ m =>
    obtain ⟨l,r,hr,hw⟩ := frame_odd s m
    unfold height
    rw [show 2*(m+1)+1 = 2*m+3 by omega, hr, middle_odd l r hw]

theorem even_height (s : Seed) (m : Nat) :
    height s (2*m+2) = if pen (part s m) then 2 else 4 := by
  obtain ⟨r,hr,hw⟩ := frame_even s m
  unfold height
  rw [hr, middle_even _ r (by simp [hw])]

theorem one_iff_odd (s : Seed) (n : Nat) (hn : 1 ≤ n) :
    height s n = 1 ↔ n % 2 = 1 := by
  by_cases h : n % 2 = 1
  · obtain ⟨m,rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
    simp [odd_height, h]
  · obtain ⟨m,rfl⟩ : ∃ m, n = 2*m+2 := ⟨n/2-1, by omega⟩
    rw [even_height]
    split <;> omega

end Midpoint
