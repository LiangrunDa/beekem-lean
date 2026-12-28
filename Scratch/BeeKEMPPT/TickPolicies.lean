import Scratch.BeeKEMPPT.TickTree
import Proofs.BeeKEM.PPT.Frontier.HeightGuardMain

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.TickTree

open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open Batch.Path (diff)
open scoped ENNReal

open IdealSecret

variable {P : ℕ → Suite} {bits m q h r : ℕ → ℕ} {σ : ℕ → Type}
    (S : Setup P bits) (hh : ∀ z, 0 < h z)

abbrev Unmarked (P : ℕ → Suite) (bits m q : ℕ → ℕ) (z : ℕ) :=
  { A : Wide.Player (P z) (bits z) (m z) // Game.QueryBound A (q z+1) }

abbrev Marked (P : ℕ → Suite) (bits m q : ℕ → ℕ) (z : ℕ) :=
  { T : Wide.Derived.Tagged (P z) (bits z) (m z) (q z) //
    ∀ ids, Game.QueryBound (T ids) (q z+1) }

abbrev State (P : ℕ → Suite) (bits m : ℕ → ℕ) (z : ℕ) :=
  Strategy (User (m z)) (Cost.Exposed.AnswerTo (User (m z)) (P z) (bits z))

def code (A : ∀ z, Unmarked P bits m q z) :
    Phase.Private.Original P bits m (State P bits m) (fun _ ↦ 0) :=
  fun z _ ↦ ⟨tree (A z).val,1⟩

def tags (T : ∀ z, Marked P bits m q z) :
    Tagged P bits m q (State P bits m) (fun _ ↦ 0) :=
  fun z _ ↦ ⟨fun ids ↦ ⟨tree ((T z).val ids),1⟩,1⟩

theorem cheap (A : ∀ z, Unmarked P bits m q z) : RawFast q (code A) :=
  ⟨⟨_,PolyBound.const 1,fun _ _ ↦ le_rfl⟩,_,PolyBound.const 1,fun _ _ ↦ within _ _⟩

theorem fast (T : ∀ z, Marked P bits m q z) : FlexFast (tags T) :=
  ⟨⟨_,PolyBound.const 1,fun _ _ ↦ le_rfl⟩,_,PolyBound.const 1,fun _ _ _ ↦ ⟨le_rfl,within _ _⟩⟩

theorem code_player (A : ∀ z, Unmarked P bits m q z) (i z : ℕ) :
    rawPlayer q (code A) i z = (A z).val := player _ _ (A z).property

theorem tags_player (T : ∀ z, Marked P bits m q z) (i z : ℕ) :
    flexPlayer (tags T) i z = (T z).val :=
  funext fun ids ↦ player _ _ ((T z).property ids)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def raw (m q : ℕ → ℕ) (z k : ℕ) (A : Unmarked P bits m q z) : ℝ≥0∞ :=
  ENNReal.ofReal |diff (Plain.rate (q := q z) (hh z) (S.K z) (S.e z) (S.S z) A.val k)|

noncomputable def flex (m q : ℕ → ℕ) (z k : ℕ) (T : Marked P bits m q z) : ℝ≥0∞ :=
  ENNReal.ofReal |diff (Derived.rate (hh z) (S.K z) (S.e z)
    (S.enc z) (S.decode z) (S.S z) T.val k)|

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

section
variable [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]

theorem raw_same (A : ∀ z, Unmarked P bits m q z) :
    rawKI S hh (code A) q = fun z k ↦ raw S hh m q z k (A z) := by
  rw [raw_eq]
  funext z k
  simp only [Residual.magnitude,totalRaw,Phase.Randomize.avg,Residual.rawTotal,
    code_player,mean_const (positive _ _),raw]

theorem flex_same (T : ∀ z, Marked P bits m q z) :
    flexKI S hh (tags T) = fun z k ↦ flex S hh m q z k (T z) := by
  rw [flex_eq]
  funext z k
  simp only [Residual.magnitude,totalFlex,Phase.Randomize.avg,Residual.flexTotal,
    tags_player,mean_const (positive _ _),flex]

end

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.TickTree
