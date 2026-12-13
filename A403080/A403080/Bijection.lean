module

public import A403080.Construction
public import A403080.Counting

/-!
# Bijection with independent choices on the middle lines

There are j(j+1) choices for a line of length 2j. A pair (a,b) with
0 ≤ a ≤ j and 0 ≤ b < j maps to (2a,2b+1) when a ≤ b, and to (2a-1,2b)
when a > b. The inverse is (⌈x/2⌉, ⌊y/2⌋).
-/

@[expose] public section
namespace A403080

abbrev Choice (j : ℕ) := Fin (j+1) × Fin j

def mark {j : ℕ} (v : Choice j) : P :=
  if v.1.val ≤ v.2.val then (2*v.1.val,2*v.2.val+1) else (2*v.1.val-1,2*v.2.val)

theorem mark_valid {j : ℕ} (v : Choice j) : Valid (2*j) (mark v) := by
  unfold mark Valid
  split <;> dsimp <;> omega

theorem read_mark {j : ℕ} (v : Choice j) :
    (((mark v).1+1)/2, (mark v).2/2) = (v.1.val, v.2.val) := by
  unfold mark
  split <;> apply Prod.ext <;> dsimp <;> omega

theorem mark_injective (j : ℕ) : Function.Injective (@mark j) := by
  intro a b h
  have he : (a.1.val,a.2.val) = (b.1.val,b.2.val) := by
    rw [← read_mark a, ← read_mark b,h]
  exact Prod.ext (Fin.ext (Prod.mk.inj he).1) (Fin.ext (Prod.mk.inj he).2)

theorem mark_surjective {j : ℕ} {z : P} (hz : Valid (2*j) z) :
    ∃ v : Choice j, mark v = z := by
  unfold Valid at hz
  refine ⟨(⟨(z.1+1)/2,by omega⟩,⟨z.2/2,by omega⟩),?_⟩
  unfold mark
  dsimp
  split <;> apply Prod.ext <;> dsimp <;> omega

def width (n r : ℕ) : ℕ := len n (4*r+1) / 2

theorem double_width (n r : ℕ) : 2 * width n r = len n (4*r+1) := by
  have := odd_len n (d := 4*r+1) (by omega)
  unfold width
  omega

/-- A tuple with a single independent choice at each group of three lines. -/
abbrev Code (n : ℕ) := ∀ r : Fin n, Choice (width n r.val)
abbrev Saturated (n : ℕ) := {M : Tiling n // M.Tight}

variable {n : ℕ}

def layout (a : Code n) : Plan n where
  pair r := if h : r < n then mark (a ⟨r,h⟩) else (0,0)
  ok r h := by
    rw [dite_eq_left h]
    have ha := mark_valid (a ⟨r,h⟩)
    simpa only [double_width] using ha

theorem layout_pair (a : Code n) (r : Fin n) :
    (layout a).pair r.val = mark (a r) := by
  simp [layout,r.isLt]

def build (a : Code n) : Saturated n := ⟨(layout a).tiling,(layout a).tight⟩

theorem build_hits (a : Code n) (r : Fin n) :
    (build a).val.Hits r.val (mark (a r)) := by
  rw [← layout_pair a r]
  exact (layout a).hits r.isLt

theorem build_injective (n : ℕ) : Function.Injective (@build n) := by
  intro a b h
  funext r
  have ha := build_hits a r
  rw [h] at ha
  exact mark_injective _ (Tiling.Tight.hits_unique (build b).property ha (build_hits b r))

theorem build_surjective (n : ℕ) : Function.Surjective (@build n) := by
  intro M
  have choices (r : Fin n) : ∃ v : Choice (width n r.val), M.val.Hits r.val (mark v) := by
    obtain ⟨z,hz⟩ := Tiling.Tight.block M.property r.isLt
    have hv := Tiling.Tight.valid M.property hz
    rw [← double_width] at hv
    obtain ⟨v,hv⟩ := mark_surjective hv
    exact ⟨v,by rw [hv]; exact hz⟩
  let a : Code n := fun r => Classical.choose (choices r)
  refine ⟨a,Subtype.ext (Tiling.Tight.determined (build a).property M.property ?_)⟩
  intro r hr
  exact ⟨mark (a ⟨r,hr⟩), build_hits a ⟨r,hr⟩, Classical.choose_spec (choices ⟨r,hr⟩)⟩

noncomputable def codeEquiv (n : ℕ) : Code n ≃ Saturated n :=
  Equiv.ofBijective build ⟨build_injective n, build_surjective n⟩

end A403080
