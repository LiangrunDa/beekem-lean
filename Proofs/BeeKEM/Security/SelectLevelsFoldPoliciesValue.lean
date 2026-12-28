module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPoliciesBatch
public import Proofs.BeeKEM.Security.SelectLevelsSpotCancel

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

structure Directory (m q : Nat → Nat) where
  width : Nat → Nat
  poly : PolyBound width
  book : ∀ z, Nat → Online.Adaptive.Listing (m z) (q z) (width z)
  read : ∀ z k, Online.Adaptive.Checks (book z k)
  fee : ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → (read z k).Within (p z)

namespace Directory

variable (D : Directory m q)

def Positive := ∀ z k, 1 ≤ k → k ≤ q z+2 → (D.book z k).Positive

def length (h : Nat → Nat) (z : Nat) := D.width z * (h z+1)

theorem poly_length (ph : PolyBound h) : PolyBound (D.length h) :=
  D.poly.mul (ph.add (PolyBound.const 1))

def work (h : Nat → Nat) : Work m q (D.length h) :=
  fun z k ↦ (D.book z k).expand (h z)

def judges (h : Nat → Nat) : Judges (D.work h) :=
  fun z k ↦ (D.read z k).expand (h z)

theorem fast (h : Nat → Nat) : Efficient (D.judges h) := by
  obtain ⟨p,pp,bound⟩ := D.fee
  exact ⟨p,pp,fun z k hk ↦ Online.Adaptive.Checks.expand_within (bound z k hk) (h z)⟩

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

def flexTests : Paper.Menu P := flexMenu (D.work h) (D.judges h) hh S T.d T.player

def rawTests : Paper.Menu P := rawMenu (D.work h) (D.judges h) hh S A.d A.player

def rootTests := rawRoot (D.work h) (D.judges h) hh S A.d A.player

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def flexValue : Amount := fun z k ↦
  diff ((D.book z k).value (hh z) k (T.d z).2.2.1 (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (flexPlayer T.player 0 z) (S.S z))

noncomputable def rawValue : Amount := fun z k ↦
  diff ((D.book z k).value (hh z) k (A.d z).2.2.1 (S.K z) (S.e z)
    Data.unchanged (fun _ ↦ rawPlayer q A.player 0 z) (S.S z))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh S} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast) (good : D.Positive)

include pm pq ph room ok good

theorem flex_value (sec : Checks S q (D.flexTests hh S T)) :
    WindowSmall q (D.flexValue hh S T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨keys,cipher⟩ := flex_batch pm pq ph (D.poly_length ph) ok (D.fast h) T.fast sec
  apply (window_iff _ _).mp
  refine scale_small (loss_poly (D.poly_length ph) pq ph T.d) (add_small keys cipher) ?_
  intro z k pos
  let j := clipped q z k
  have yes := good z j (clipped_pos q z pos) (clipped_le q z k)
  rw [flexValue, (D.book z j).flex_expand (hh z) j (S.K z) (S.e z) (S.fill z) (S.pad z)
    (S.S z) (S.consistent z) (S.independent z) (room z) yes (T.d z)
    (flexPlayer T.player 0 z) (S.enc z) (S.decode z) (S.parse z) (S.uniformKey z)
    (Actor.tagged_limit (fix T.player 0) z) (T.before z 0), Online.Adaptive.Jobs.flex_average]
  simp only [loss, length, Nat.cast_mul, Nat.cast_ofNat]
  rfl

theorem raw_value (sec : Checks S q (D.rawTests hh S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (D.rootTests hh S A)) :
    WindowSmall q (D.rawValue hh S A) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨keys,cipher,output⟩ := raw_batch pm pq ph (D.poly_length ph) ok (D.fast h) A.fast sec out
  apply (window_iff _ _).mp
  refine scale_small (loss_poly (D.poly_length ph) pq ph A.d)
    (add_small (add_small keys cipher) output) ?_
  intro z k pos
  let j := clipped q z k
  have yes := good z j (clipped_pos q z pos) (clipped_le q z k)
  rw [rawValue, (D.book z j).raw_expand (hh z) j (S.K z) (S.e z) (S.fill z) (S.pad z)
    (S.S z) (S.consistent z) (S.independent z) (room z) yes (A.d z)
    (rawPlayer q A.player 0 z) (Actor.originals_limit q (fix A.player 0) z) (A.before z 0),
    Online.Adaptive.Jobs.raw_average]
  simp only [loss, length, Nat.cast_mul, Nat.cast_ofNat]
  rfl

end Directory

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
