module

public import Proofs.BeeKEM.Security.CommonPackStrong

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

structure Block (m q B : Nat) where
  pos : 0 < B
  table : Online m q B
  slice : Slice m q
  causal : Causal slice
  use : Access m

namespace Block

variable (D : Block m q B)

def design (k : Nat) := (D.table.planWith D.slice).earliest D.pos k D.use

def Qualifies (k : Nat) (t : Transcript (User m)) : Prop :=
  ∃ i, ValidMask D.use k t ((D.table.planWith D.slice).selected i t)

theorem qualifies_iff (k : Nat) (t : Transcript (User m)) :
    D.Qualifies k t ↔ (D.design k).ok t = true :=
  (D.table.admittedWith D.slice D.pos k D.use t).symm

theorem strong (k : Nat) :
    Mass.Strong (D.design k) (Mass.any m) (fun u c ↦ D.use u c = true) :=
  (D.table.planWith D.slice).strong D.pos k D.use Mass.admits_any

variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (e : P.SK ↪ Bits n)

def locate : Decoder P n m q h (B*2^(q+1)) B :=
  checked e (D.table.scan.searchWith D.slice hh g fill k A pad).decoder

theorem conforms :
    Conforms (D.locate hh g fill k A pad e) (active (D.design k) hh g fill A pad) :=
  (D.table.safeCompleteWith D.slice D.pos hh g fill k A pad D.use
    (repeatsWith _ _ _ _ _ _ _ D.causal)).checked_conforms e

theorem census :
    Conforms (D.locate hh g fill k A pad e)
      (Components.active (Mass.probe (D.design k) (Mass.any m)) k hh g fill A pad) :=
  (D.table.learned_probe D.pos D.causal hh g fill k A pad D.use _).checked_conforms e

open AllowedTargets

def original (player : Player P n m) (probe : Bool) :
    Raw.Cells P (Plain.Reserve P n m q h) n h (count m q h) (B*(q+1)) :=
  let R := fun a ↦ D.locate hh (plain e) fill k (fun _ ↦ a) pad e
  if probe then
    combine (Components.original (Mass.probe (D.design k) (Mass.any m)) k
      (R (Mass.track player)) hh fill pad e (Mass.track player))
  else combine (Pack.original (D.design k) (R player) hh fill pad e player)

def exported (enc : P.DK → Bits n) (player : Derived.Tagged P n m q) (probe : Bool) :
    Flex.Cells P (Plain.Reserve P n m q h) n h (count m q h) (B*(q+1)) :=
  let R := fun a ↦ D.locate hh (derived enc) fill k a pad e
  if probe then
    combine (Components.exported (Mass.probe (D.design k) (Mass.any m)) k
      (R (Mass.tracked player)) hh fill pad enc (Mass.tracked player))
  else combine (Pack.exported (D.design k) (R player) hh fill pad enc player)

theorem aligned (player : Player P n m) (probe : Bool) (i : Fin (B*(q+1))) (b : Bool) :
    (D.original hh fill k pad e player probe i b).Aligned := by
  obtain ⟨⟨u,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  cases probe
  · exact (show (D.original hh fill k pad e player false _ b).Aligned from by
      simp only [original, Bool.false_eq_true,↓reduceIte, combine_apply]
      exact Pack.aligned _ _ _ _ _ _ _ (D.conforms _ _ _ _ _ _ _) _)
  · simp only [original,↓reduceIte,combine_apply]
    exact Components.aligned _ _ _ _ _ _ _ _ (D.census _ _ _ _ _ _ _) _

end Block

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
