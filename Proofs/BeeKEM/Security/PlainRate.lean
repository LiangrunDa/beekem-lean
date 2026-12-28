module

public import Proofs.BeeKEM.Security.PlainMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Plain

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

theorem side_preserving (S : Sources P Unit) (n m q h : Nat) :
    MeasurePreserving (fun w : Trial P n m q h ↦ w.1.1.1.2)
      (Raw.samples (supply S n m q h) n h (count m q h)) (reserve S n m q h) := by
  let R := supply S n m q h
  let r := (S.root.prod (uniform n)).prod (reserve S n m q h)
  have d : MeasurePreserving Prod.fst (Raw.samples R n h (count m q h))
      (Batch.Pool.samples R n h (count m q h)) := measurePreserving_fst
  have c : MeasurePreserving Prod.fst (Batch.Pool.samples R n h (count m q h))
      (Batch.Pool.own R n h (count m q h)) := measurePreserving_fst
  have b : MeasurePreserving Prod.fst (Batch.Pool.own R n h (count m q h)) r :=
    measurePreserving_fst
  have a : MeasurePreserving Prod.snd r (reserve S n m q h) := measurePreserving_snd
  exact a.comp (b.comp (c.comp d))

variable (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Player P n m)
    (pad : Bits n) (i : Slot q)

noncomputable def prob (S : Sources P Unit) (s : Nat) (b : Bool) : ℝ :=
  (reserve S n m q h).real {w | full hh e fill k A pad i s b w = true}

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem row_step {S : Sources P Unit} {K : Keys P} (v : Two.Consistent S K)
    (j : Slot q) (b : Bool) :
    prob hh e fill k A pad i S j.val b =
        (programs hh e fill k A pad i j b).prob (supply S n m q h) 0 ∧
    prob hh e fill k A pad i S (j.val+1) b =
        (programs hh e fill k A pad i j b).prob (supply S n m q h) h := by
  have each (s c : Nat) (range : j.val ≤ s ∧ s ≤ j.val+1)
      (now : c = if j.val < s then h else 0) :
      prob hh e fill k A pad i S s b =
        (programs hh e fill k A pad i j b).prob (supply S n m q h) c := by
    let E := {w : Reserve P n m q h | full hh e fill k A pad i s b w = true}
    let run := (programs hh e fill k A pad i j b).run c
    have obs : NullMeasurableSet E (reserve S n m q h) := (Set.to_countable E).measurableSet.nullMeasurableSet
    by_cases le : j ≤ i
    · have pre : {x | run x = true} = refreshAt K j ⁻¹' E := by
        ext x
        exact iff_of_eq (congrArg (· = true)
          (active_run hh e fill k A pad i K le b x s c range now))
      exact ((refresh_preserving S v n m h j).measureReal_preimage obs).symm.trans
        (congrArg _ pre.symm)
    · have pre : {x | run x = true} =
          (fun w : Trial P n m q h ↦ w.1.1.1.2) ⁻¹' E := by
        ext x
        exact iff_of_eq (congrArg (· = true)
          (idle_run hh e fill k A pad i (lt_of_not_ge le) b x s c range.1))
      exact ((side_preserving S n m q h).measureReal_preimage obs).symm.trans
        (congrArg _ pre.symm)
  exact ⟨each _ _ (by omega) (by simp), each _ _ (by omega) (by simp)⟩
end Proofs.BeeKEM.Security.Live.Wide.Plain
