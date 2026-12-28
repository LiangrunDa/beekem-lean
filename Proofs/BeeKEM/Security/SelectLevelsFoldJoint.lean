module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBuild

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

variable {M N : Profile m q} {a : Nat}

variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat) (pad : Bits n)
    (i j : Slot q) (b : Bool) (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (aux : P.PK) (B : Player P n m) (vs : Fin h → Version P) (d : Fin h → Bits n)

theorem joint (eq : Agree a M N) (bound : a ≤ q+1)
    (safe : M.leaves.OutsideWallet (record hh g fill k pad i j b pool w aux B vs d M).log k) :
    Joint (a+1) (record hh g fill k pad i j b pool w aux B vs d M)
      (record hh g fill k pad i j b pool w aux B vs d N) := by
  have sync := link hh g fill pad j pool w aux vs d eq bound safe
  rw [record_run,record_run]
  have init : (driver hh g fill pad j pool w aux vs d M).input.initial =
      (driver hh g fill pad j pool w aux vs d N).input.initial := sync.common.initial
  rw [← init]
  rw [record_run] at sync
  exact Link.compare (Nat.succ_pos _) _ sync

theorem clean (M : Profile m q) : ∀ x, 0 ∉
    (record hh g fill k pad i j b pool w aux B vs d M).dag.past x := by
  rw [record_run]
  exact Driver.clean _ _ _ _ (none,∅) trivial _

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
