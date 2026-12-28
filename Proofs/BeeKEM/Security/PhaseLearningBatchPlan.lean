module

public import Proofs.BeeKEM.Security.PhaseLearningBatchGeneralize
public import Proofs.BeeKEM.Security.PhaseLearningJointFit
public import Proofs.BeeKEM.Security.PhaseLearningJointGap

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Keyed (Policy)
open HeldOut (Trace)
open Joint (Pair combine screen)

variable {P : Suite} {m q k B W n w t h : Nat}

structure Plan (m q B W : Nat) where
  pos : 0 < B
  field : Feature m q W
  label : (k t : Nat) → (Fin t → Trace m) → Fin t → Fin B

variable (C : Plan m q B W) (k : Nat) (Y : Fin t → Pair m)

def data : Labeling (Fin (t*2)) m q B :=
  let v := combine k Y
  C.field.data v (C.label k (t*2) v) (Common.all m)

def learn (P : Suite) (h : Nat) (C : Plan m q B W) (k : Nat)
    (Y : Fin t → Pair m) : Policy P m q h B where
  pos := C.pos
  slice := throughRow
  causal := Pack.causal_through
  use := Common.all m
  initial i u _ := (data C k Y).train.online.initial i u
  read i s _ _ xs := (data C k Y).train.online.read i s
    (Feature.key m (C.field.get s xs))

abbrev Code (m q B W : Nat) := Fin B × Feature.Cell m q W → Bool

def encode (W : Nat) (D : Online m q B) : Code m q B W
  | (i,.inl u) => D.initial i u
  | (i,.inr (s,z)) => D.read i s (Feature.key m z)

def lookup (F : Feature m q W) (a : Code m q B W) : Online m q B where
  initial i u := a (i,.inl u)
  read i s xs := a (i,.inr (s,F.get s xs))

theorem code_size (m q B W : Nat) :
    Fintype.card (Code m q B W) = 2^(Teach.capacity m q B W) := by
  simp [Code, Feature.Cell, Teach.capacity, User, Wide.Slot]

def code : Code m q B W := encode W (data C k Y).train.online

def reject (F : Feature m q W) (k : Nat) (a : Code m q B W) : Set (Pair m) :=
  {v | ∃ b, Game.Accept k true (v b) ∧ ¬∃ i, ValidMask (Common.all m) k (v b)
    (((lookup F a).planWith throughRow).selected i (v b))}

theorem failure (v : Pair m) (x : Draw P m q h) :
    Joint.failure k (Policy.profile (fun _ ↦ learn P h C k Y)) x v ↔
      v ∈ reject C.field k (code C k Y) := Iff.rfl

theorem passes (ok : (data C k Y).check k = true) (i : Fin t) :
    Y i ∉ reject C.field k (code C k Y) := by
  rintro ⟨b,score,miss⟩
  obtain ⟨r,eq⟩ := Joint.pair_mem k Y i b
  rw [Joint.screen_eq k score] at eq
  have closed := ((data C k Y).check_iff k).mp ok
  have valid := closed.covers r
  rw [← Labeling.train_eq] at valid
  apply miss
  rw [← eq]
  exact ⟨(data C k Y).group r,valid⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit
