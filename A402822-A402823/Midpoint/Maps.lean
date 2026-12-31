module
public import Midpoint.Dyck

/-!
Checks on the two maps underlying A122237. The first is a permutation.
The second lists, in increasing order, precisely the ranks of the nonempty
Dyck paths with no interior return to zero.
-/

@[expose] public section
namespace Midpoint
open Tree

def undo : Tree → Tree
  | e => e
  | N c e => N e c
  | N e (N d c) => N (N e d) c
  | N (N d c) (N x y) => N (N (N x y) d) c

theorem undo_root (t : Tree) : undo (root t) = t := by
  match t with
  | e | N e _ | N (N e _) _ | N (N (N _ _) _) _ => rfl

theorem root_undo (t : Tree) : root (undo t) = t := by
  match t with
  | e | N _ e | N e (N _ _) | N (N _ _) (N _ _) => rfl

theorem wt_root (t : Tree) : wt (root t) = wt t := by
  match t with
  | e => rfl
  | N e _ => simp [root]
  | N (N e _) _ => simp [root]; omega
  | N (N (N _ _) _) _ => simp [root]; omega

def unfork : Tree → Tree
  | e => e
  | N l r => undo (N (unfork l) (unfork r))

theorem right_inverse (t : Tree) : fork (unfork t) = t := by
  induction t with
  | e => rfl
  | N l r il ir =>
    rw [unfork, fork_spec, root_undo]
    change N (fork (unfork l)) (fork (unfork r)) = _
    rw [il,ir]

theorem left_inverse (t : Tree) : unfork (fork t) = t := by
  suffices ∀ m t, wt t < m → unfork (fork t) = t from this (wt t+1) t (by omega)
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro t h
    have hr := undo_root t
    have hw := wt_root t
    rw [fork_spec]
    cases hroot : root t with
    | e => rw [hroot] at hr; exact hr
    | N l r =>
      change undo (N (unfork (fork l)) (unfork (fork r))) = _
      rw [hroot] at hr hw
      rw [wt_N] at hw
      rw [ih l (by omega), ih r (by omega)]
      exact hr

theorem A082358_permutation : Function.Injective A082358 ∧ Function.Surjective A082358 := by
  constructor
  · intro i k he
    have h := congrArg (fun m => rank (unfork (unrank m))) he
    simpa [A082358, left_inverse] using h
  · intro i
    exact ⟨rank (unfork (unrank i)), by simp [A082358, right_inverse]⟩

theorem shift (w : List Bool) (a b : Nat) :
    w.foldl put (a+b) = w.foldl put a + b * 2^w.length := by
  induction w generalizing a b with
  | nil => simp
  | cons c w ih =>
    rw [List.foldl_cons, List.foldl_cons, List.length_cons,
        show put (a+b) c = put a c + b*2 by unfold put; omega, ih,
        Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm 2 (2^w.length)]

theorem wrap_code (t : Tree) :
    code (wrap t) = 2 * (code t + 2 ^ width (code t)) := by
  unfold code encode wrap
  rw [word, List.foldl_cons, List.foldl_append]
  change 2 * ((word t).foldl put (0 + 1)) + 0 = 2 * (encode (word t) + 2 ^ width (encode (word t)))
  rw [shift, Nat.one_mul, word_width, word_length]
  rfl

theorem width_mono {x y : Nat} (h : x < y) : width x ≤ width y := by
  by_cases hx : x = 0
  · simp [width,hx]
  have hy : y ≠ 0 := by omega
  have hl : x.log2 ≤ y.log2 :=
    (Nat.le_log2 hy).mpr (Nat.le_trans (Nat.log2_self_le hx) (Nat.le_of_lt h))
  simp [width, hx, hy, hl]

theorem A057548_increasing {i k : Nat} (h : i < k) : A057548 i < A057548 k := by
  have hc : code (unrank i) < code (unrank k) := by simpa using increasing h
  have hw := Nat.pow_le_pow_right (by decide : 2 > 0) (width_mono hc)
  unfold A057548 rank
  apply before_strict (valid_code _)
  rw [wrap_code,wrap_code]
  omega

def Primitive (t : Tree) : Prop :=
  0 < (word t).length ∧ ∀ i, 0 < i → i < (word t).length → 0 < rise ((word t).take i)

theorem primitive_wrap (l : Tree) : Primitive (wrap l) := by
  constructor
  · simp [wrap]
  intro i hi hlt
  cases i with
  | zero => contradiction
  | succ i =>
    have he : word (wrap l) = true :: (word l ++ [false]) := rfl
    rw [he,List.length_cons,List.length_append] at hlt
    have hlen : [false].length = 1 := rfl
    rw [he,List.take_succ_cons,rise_up,
      List.take_append_of_le_length (by omega : i ≤ (word l).length)]
    have := (word_dyck l).2 i
    omega

theorem primitive_iff (t : Tree) : Primitive t ↔ ∃ l, t = wrap l := by
  constructor
  · intro h
    cases t with
    | e => exact (Nat.lt_irrefl _ h.1).elim
    | N l r =>
      cases r with
      | e => exact ⟨l,rfl⟩
      | N a b =>
        let w := true :: (word l ++ [false])
        have he : word (N l (N a b)) = w ++ word (N a b) := by
          simp [w, word, List.append_assoc]
        have hh := h.2 w.length (by simp [w]) (by rw [he, List.length_append]; simp)
        rw [he, List.take_left] at hh
        have hz : rise w = 0 := by
          unfold w
          rw [rise_up, rise_cat, (word_dyck l).1]
          decide
        omega
  · rintro ⟨l,rfl⟩
    exact primitive_wrap l

theorem A057548_exact (k : Nat) : (∃ i, A057548 i = k) ↔ Primitive (unrank k) := by
  rw [primitive_iff]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨unrank i, unrank_rank _⟩
  · rintro ⟨t,ht⟩
    refine ⟨rank t, ?_⟩
    rw [A057548, unrank_rank, ← ht, rank_unrank]

end Midpoint
