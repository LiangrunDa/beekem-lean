module

public import Proofs.BeeKEM.Security.SelectCoinsLaw
public import Proofs.BeeKEM.Security.WideExtract

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

variable {P : Suite} {m q h : Nat}

theorem extract_recoinAll (j : Slot q) (mask : Slot q → Address m q h → Bool)
    (x : Draw P m q h) (fill : P.SK) (l : Fin h) (ps : List P.PK)
    (mem : ∀ p ∈ ps, p ∈ List.ofFn (prior j (table x))) :
    Batch.Pool.extract (ps.map (recipient j (table x))) (bulk fill (recoinAll mask x) 0 j l) =
      Batch.Pool.extract (ps.map (address j (mask j) (table x))) (bulk fill x 0 j l) := by
  simp only [bulk, Nat.not_lt_zero, ↓reduceIte, extract_emit, List.map_map, recoinAll_table]
  have parent : parentAt (root (recoinAll mask x) j)
      (cells (table x) (recoinAll mask x) j) l = parentAt (root x j) (cells (table x) x j) l := by
    unfold parentAt
    split <;> rfl
  rw [parent]
  refine congrArg (Version.mk _ _) (List.map_congr_left ?_)
  intro p hp
  simp only [Function.comp_apply, ciphertext, Nat.not_lt_zero, ↓reduceIte, parent,
    recipient_eq j (table x) (mem p hp), address_eq j (mask j) (table x) (mem p hp)]
  rw [show ((cells (table x) (recoinAll mask x) j l).2.2 (recipient j (table x) p)) =
    ((cells (table x) x j l).2.2 (address j (mask j) (table x) p)) from
      recoinAll_recipient j mask x l (mem p hp)]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select
