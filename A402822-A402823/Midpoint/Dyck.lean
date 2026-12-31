module
public import Midpoint.Rank

/-!
The reference enumeration contains exactly the integers whose binary
expansions are balanced and have no negative prefix.  Zero uses the empty word.
-/

@[expose] public section
namespace Midpoint
open Tree

def Dyck (w : List Bool) : Prop := rise w = 0 ∧ ∀ i, 0 ≤ rise (w.take i)

theorem rise_cat (a b : List Bool) : rise (a ++ b) = rise a + rise b := by
  simp [rise]; omega

theorem rise_up (a : List Bool) : rise (true :: a) = 1 + rise a := by
  simp [rise]; omega

theorem rise_down (a : List Bool) : rise (false :: a) = rise a - 1 := by
  simp [rise]; omega

theorem nil_dyck : Dyck [] := by simp [Dyck, rise]

theorem join_dyck {l r : List Bool} (hl : Dyck l) (hr : Dyck r) :
    Dyck (true :: (l ++ false :: r)) := by
  constructor
  · rw [rise_up, rise_cat, rise_down, hl.1, hr.1]; decide
  intro i
  cases i with
  | zero => exact Int.le_refl 0
  | succ i =>
    rw [List.take_succ_cons, rise_up, List.take_append, rise_cat]
    have := hl.2 i
    cases i - l.length with
    | zero =>
      rw [List.take_zero, nil_dyck.1]
      omega
    | succ j =>
      rw [List.take_succ_cons, rise_down]
      have := hr.2 j
      omega

theorem word_dyck (t : Tree) : Dyck (word t) := by
  induction t with
  | e => exact nil_dyck
  | N l r il ir => exact join_dyck il ir

/-- Separate the balanced part preceding the first fall below zero. -/
theorem negative_split (w : List Bool) (h : rise w < 0) :
    ∃ l r, w = l ++ (false :: r) ∧ Dyck l := by
  match w with
  | [] => rw [nil_dyck.1] at h; contradiction
  | false :: w => exact ⟨[], w, rfl, nil_dyck⟩
  | true :: w =>
    rw [rise_up] at h
    obtain ⟨u,v,hu,bu⟩ := negative_split w (by omega)
    have hc : rise v < 0 := by
      rw [hu, rise_cat, rise_down, bu.1] at h
      omega
    have hv : v.length < (true :: w).length := by
      rw [hu]; simp; omega
    obtain ⟨x,y,hx,bx⟩ := negative_split v hc
    refine ⟨true :: (u ++ (false :: x)), y, ?_, join_dyck bu bx⟩
    rw [hu,hx]
    simp [List.append_assoc]
termination_by w.length
decreasing_by all_goals simp_all only [List.length_cons] <;> omega

theorem dyck_word (w : List Bool) (hw : Dyck w) : ∃ t, word t = w := by
  match w with
  | [] => exact ⟨e,rfl⟩
  | false :: _ =>
    have h := hw.2 1
    rw [List.take_succ_cons, List.take_zero, rise_down, nil_dyck.1] at h
    omega
  | true :: w =>
    have h := hw.1
    rw [rise_up] at h
    obtain ⟨l,r,he,bl⟩ := negative_split w (by omega)
    have br : Dyck r := by
      constructor
      · rw [he, rise_cat, rise_down, bl.1] at h
        omega
      intro i
      have hp := hw.2 ((l.length+(i+1))+1)
      rw [he, List.take_succ_cons, rise_up, List.take_append, rise_cat,
          List.take_of_length_le (by omega : l.length ≤ l.length + (i+1)),
          show l.length + (i+1) - l.length = i+1 by omega,
          List.take_succ_cons, rise_down, bl.1] at hp
      omega
    obtain ⟨a,ha⟩ := dyck_word l bl
    obtain ⟨b,hb⟩ := dyck_word r br
    exact ⟨N a b, by rw [word, ha, hb, he]⟩
termination_by w.length
decreasing_by all_goals rw [he]; simp only [List.length_cons,List.length_append]; omega

theorem read_exact (k x : Nat) (hx : x < 2^k) : encode (readBits k x) = x := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simp at hx; omega
    subst x
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at hx
    rw [readBits, encode, List.foldl_append]
    change put (encode (readBits k (x/2))) (decide (x%2=1)) = _
    rw [ih _ (by omega)]
    by_cases h : x%2 = 1 <;> simp [put,digit,h] <;> omega

theorem valid_eq_dyck (x : Nat) : valid x = true ↔ Dyck (readBits (width x) x) := by
  constructor
  · intro hx
    obtain ⟨t,rfl⟩ := (valid_iff x).mp hx
    rw [read_code]
    exact word_dyck t
  · intro hx
    obtain ⟨t,ht⟩ := dyck_word _ hx
    apply (valid_iff x).mpr
    refine ⟨t, ?_⟩
    rw [code, ht]
    apply read_exact
    by_cases he : x = 0
    · subst x; decide
    · rw [width, ite_eq_right he]; exact Nat.lt_log2_self

theorem enumeration_exact (x : Nat) :
    (∃ i, A014486 i = x) ↔ Dyck (readBits (width x) x) := by
  rw [← valid_eq_dyck]
  constructor
  · rintro ⟨i,rfl⟩; exact (enumeration i).1
  · intro h
    obtain ⟨t,rfl⟩ := (valid_iff x).mp h
    exact ⟨rank t, enumeration_rank _⟩

end Midpoint
