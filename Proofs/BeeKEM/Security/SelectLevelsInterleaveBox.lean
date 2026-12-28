module

public import Proofs.BeeKEM.Security.SelectLevelsInterleavePair

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Empirical

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Concentration
open Replay.Mixed (Seed encode)

variable {Ω : Type} {k B L t : Nat} {i : Slot q} {hh : 0 < h}
    {v : Bool → Ω → Transcript (User m)} {p : Transcript (User m) → Prop}

abbrev Book (m q h L : Nat) := Fin L → Seed m q h

def width (m q h L : Nat) := Density.bits m q h * L

theorem card_book (m q h L : Nat) : Fintype.card (Book m q h L) ≤ 2^width m q h L := by
  rw [width,pow_mul,Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_left (Density.seed_lt ..).le _

def missed (k : Nat) (i : Slot q) (p : Transcript (User m) → Prop) (D : Book m q h L) :=
  miss p (fun c u ↦ (Evidence.byLog q h k u).Valid (encode i c)) D

def failures (v : Bool → Ω → Transcript (User m)) (n k : Nat) (i : Slot q)
    (p : Transcript (User m) → Prop) (D : Book m q h L) :=
  either v n (missed k i p D)

def sample (v : Bool → Ω → Transcript (User m)) (n k : Nat) (p : Transcript (User m) → Prop)
    (x : Fin t → Ω) (J : Finset (Fin t)) : Names.Region m :=
  fun l u ↦ l = k ∧ p u ∧ n ≠ 0 ∧ ∃ j ∉ J, ∃ b, v b (x j) = u

def Legal (hh : 0 < h) (k : Nat) (i : Slot q) (p : Transcript (User m) → Prop) :=
  ∀ u, p u → Replay.RealLog q hh k u ∧ Screen.Accept k i.val u

theorem real (ok : Legal hh k i p) (v : Bool → Ω → Transcript (User m)) (n : Nat)
    (x : Fin t → Ω) (J : Finset (Fin t)) : Names.Real hh i (sample v n k p x J) := by
  rintro _ u ⟨rfl,hit,_⟩
  exact ok u hit

theorem keep_iff {r : Nat} {x : Fin t → Ω} :
    (∃ D : Book m q h L, x ∈ passes (failures v n k i p D) t r) ↔
      ∃ J : Finset (Fin t), J.card ≤ r ∧ Names.Directory h i (sample v n k p x J) (Fin L) := by
  constructor
  · rintro ⟨D,yes⟩
    let J := slips (failures v n k i p D) x
    refine ⟨J,yes,D,?_⟩
    rintro _ _ ⟨rfl,hit,on,j,out,b,rfl⟩
    by_contra! no
    exact out (mem_slips.mpr ⟨on,b,hit,no⟩)
  rintro ⟨J,le,D,all⟩
  refine ⟨D,(card_le_card ?_).trans le⟩
  intro j hj
  by_contra out
  obtain ⟨on,b,hit,no⟩ := mem_slips.mp hj
  obtain ⟨l,ok⟩ := all k _ ⟨rfl,hit,on,j,out,b,rfl⟩
  exact no l ok

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Empirical
