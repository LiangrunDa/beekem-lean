module

public import Proofs.BeeKEM.Security.SelectLevelsPanel

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Wide.Select.Meter (Classifier)
open Phase.Learning.Meter (Generator)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (p : Grouping m q)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

def width (h : Nat → Nat) (p : Grouping m q) (d : Target.Selectors m q) (z : Nat) :=
  Advice.width (m z) (h z) (p.size z) (d z).2.2.1

theorem width_poly (d : Target.Selectors m q) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) : PolyBound (width h p d) :=
  Advice.width_poly pm pq ph p.poly (fun z ↦ (d z).2.2.1)

noncomputable def flexSurvey : ∀ z, Nat → Survey (width h p T.d z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact fun z k ↦ Groups.survey (p.part z k) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z)
    (T.d z).2.2.1 (S.S z)

noncomputable def rawSurvey : ∀ z, Nat → Survey (width h p A.d z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact fun z k ↦ Groups.survey (p.part z k) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)

def FlexFrequent : Prop := Survey.Frequent (fun z k ↦ flexSurvey hh S p T z (clipped q z k))

def RawFrequent : Prop := Survey.Frequent (fun z k ↦ rawSurvey hh S p A z (clipped q z k))

noncomputable def flexChosen : Plans m q p.size := fun z k ↦
  Groups.install (p.part z k) (h z) (T.d z).2.2.1 (flexSurvey hh S p T z k).best

noncomputable def rawChosen : Plans m q p.size := fun z k ↦
  Groups.install (p.part z k) (h z) (A.d z).2.2.1 (rawSurvey hh S p A z k).best

theorem flexChosen_deep : Deep (flexChosen hh S p T) h T.d :=
  fun _ _ _ _ r ↦ Groups.install_deep _ _ _ _ r

theorem rawChosen_deep : Deep (rawChosen hh S p A) h A.d :=
  fun _ _ _ _ r ↦ Groups.install_deep _ _ _ _ r

noncomputable def flexSampled : Paper.Menu P :=
  flexMenu (flexChosen hh S p T) p.code hh S T.d T.player

noncomputable def rawSampled : Paper.Menu P :=
  rawMenu (rawChosen hh S p A) p.code hh S A.d A.player

noncomputable def chosenRoot :=
  rawRoot (rawChosen hh S p A) p.code hh S A.d A.player

variable {hh S p T A}
variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
include pm pq ph room

theorem FlexFrequent.small (freq : FlexFrequent hh S p T) :
    UniformSmall (magnitude (flexMiss (flexChosen hh S p T) hh S T.d T.player)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  refine (Survey.Frequent.small (width_poly p T.d pm pq ph) freq).mono fun z k _ ↦ ?_
  exact ENNReal.ofReal_le_ofReal (Groups.chosen_loss (p.part z (clipped q z k))
    (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z)) (clipped q z k)
    (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z)
    (Actor.tagged_limit (fix T.player 0) z) (room z))

theorem RawFrequent.small (freq : RawFrequent hh S p A) :
    UniformSmall (magnitude (rawMiss (rawChosen hh S p A) hh S A.d A.player)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  refine (Survey.Frequent.small (width_poly p A.d pm pq ph) freq).mono fun z k _ ↦ ?_
  exact ENNReal.ofReal_le_ofReal (Groups.chosen_loss (p.part z (clipped q z k))
    (hh z) (S.K z) (S.e z) Data.unchanged (clipped q z k) (fun _ ↦ rawPlayer q A.player 0 z)
    (A.d z).2.2.1 (S.S z) (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (room z))

variable (ok : S.Fast)
include ok

theorem FlexFrequent.secure (freq : FlexFrequent hh S p T)
    (tests : Checks S q (flexSampled hh S p T)) : UniformSmall (flexKI S hh T.player) :=
  (flex_iff (C := p.code) (G := flexChosen hh S p T) pm pq ph room ok p.poly p.time
    (flexChosen_deep hh S p T) T.fast T.before tests).mpr (freq.small pm pq ph room)

theorem RawFrequent.secure (freq : RawFrequent hh S p A)
    (tests : Checks S q (rawSampled hh S p A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (chosenRoot hh S p A)) :
    UniformSmall (rawKI S hh A.player q) :=
  (raw_iff (C := p.code) (G := rawChosen hh S p A) pm pq ph room ok p.poly p.time
    (rawChosen_deep hh S p A) A.fast A.before tests out).mpr (freq.small pm pq ph room)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
