module

public import A403080

/-! # Check against the final entry of each of the eleven published rows.
Source: Dawid Ryłko, OEIS A403080, b-file, rows 0 to 10.
This check depends on the theorem. The theorem does not depend on the table. -/

@[expose] public section
namespace A403080

def published : List ℕ :=
  [1, 2, 4, 48, 576, 17280, 518400, 29030400, 1625702400, 146313216000, 13168189440000]

theorem check_rows : (List.range 11).map (fun n => T n (n*(n-1))) = published := by
  simp only [conjecture]
  decide +kernel

end A403080
