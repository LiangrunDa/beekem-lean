module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRecover

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Fold (bit)

variable (C : Policy m q) (depth : Nat) (test : Transcript (User m) → Bool)
variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat) (pad : Bits n)
    (i j : Slot q) (b : Bool) (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (aux : P.PK) (B : Player P n m) (vs : Fin h → Version P) (d : Fin h → Bits n)

def ballot (x : Rows q) (t : Transcript (User m)) :=
  decide (C.rows t = x) && Scan.outsideWallet (C.mask x) t.log k && test t

theorem ballot_iff (x : Rows q) (t : Transcript (User m)) :
    ballot C test k x t = true ↔ C.rows t = x ∧
      (C.mask x).OutsideWallet t.log k ∧ test t = true := by
  simp only [ballot,Bool.and_eq_true,decide_eq_true_eq,Scan.outsideWallet_iff,and_assoc]

def Policy.index (C : Policy m q) (hh : 0 < h) (R : Profile m q → Transcript (User m)) :=
  (C.finish hh R).leaves.row

theorem index_eq {x : Rows q}
    (yes : Online.output (C.mask x) depth (ballot C test k x)
      hh g fill k pad i j b pool w aux B vs d = true) :
    x = C.index hh (record hh g fill k pad i j b pool w aux B vs d) := by
  let R := record hh g fill k pad i j b pool w aux B vs d
  let c := select hh g fill k pad i j b pool w aux B vs d (C.mask x)
  have hit : ballot C test k x (R c.profile) = true := (Bool.and_eq_true_iff.mp yes).2
  obtain ⟨rows,safe,_⟩ := (ballot_iff C test k x _).mp hit
  have fixed : C.step hh R c.profile = c.profile := by
    have matchCode : pick (C.mask x) hh (R c.profile) = c :=
      (select_iff hh g fill k pad i j b pool w aux B vs d c).mpr rfl
    unfold Policy.step Policy.best Policy.atLog
    rw [rows,matchCode]
  have outside : c.profile.leaves.OutsideWallet (R c.profile).log k := c.leaves.symm ▸ safe
  have recovered := C.recover hh (follows hh g fill k pad i j b pool w aux B vs d) outside fixed
  change (C.mask x).row = (C.finish hh R).leaves.row
  rw [← recovered,c.leaves]

def output : Bool :=
  let x := C.index hh (record hh g fill k pad i j b pool w aux B vs d)
  Online.output (C.mask x) depth (ballot C test k x) hh g fill k pad i j b pool w aux B vs d

theorem output_sum :
    bit (output C depth test hh g fill k pad i j b pool w aux B vs d) =
      ∑ x : Rows q, bit (Online.output (C.mask x) depth (ballot C test k x)
        hh g fill k pad i j b pool w aux B vs d) := by
  let r := C.index hh (record hh g fill k pad i j b pool w aux B vs d)
  symm
  refine (Finset.sum_eq_single_of_mem r (Finset.mem_univ _) ?_).trans rfl
  intro x _ ne
  exact ite_eq_right (fun yes ↦ ne (index_eq C depth test hh g fill k pad i j b pool w aux B vs d yes))

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
