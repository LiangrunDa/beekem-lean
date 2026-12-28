import Scratch.BeeKEMPPT.Research.matrix.OriginalTotal
import Scratch.BeeKEMPPT.Research.matrix.OriginalPatch

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide MeasureTheory SingleChallenge Batch.Path Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 560000

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {State : Type} (S : Setup P bits)
section
variable {m q h : ℕ} (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)

theorem no_score (queries : ∀ a, Game.QueryBound (A a) (q+1))
    (w : Trial S z m q h) (miss : hit S z hh A k i w = none) (y : Bits (bits z)) :
    score S z hh A k i w y = 0 := by
  let I := inputs S z hh w.1
  let B := Original.actor S z A w.1
  let d := (I.tree B k).fill (output S z hh w.1)
  let t := Position.extend w.2 (S.pad z)
  have value : d.value i.val t = none := by
    dsimp only [d, t]
    rw [Public.Program.locate_value,
      locate_other i w.2 (S.pad z) (output S z hh w.1) (other S z hh i w.1)
        (I.tree_slot k (queries _) i) (other_eq S z hh i w.1)]
    exact congrArg (Option.map (output S z hh w.1)) miss
  have none : d.probe i.val t = Option.none := by
    unfold ReadTree.value at value
    exact Option.map_eq_none_iff.mp value
  have same : d.probe i.val (Position.extend w.2 y) = d.probe i.val t :=
    ReadTree.probe_prefix _ fun j hj ↦ by simp [t, Position.extend, hj.trans i.isLt]
  apply ite_eq_right
  intro used
  have prob := (result_iff S z hh A k i queries w y false).mp used
  change Position.observe (Game.Accept k true) false y (d.probe i.val (Position.extend w.2 y)) at prob
  rw [same, none] at prob
  exact prob

variable (w : Trial S z m q h) (a : Front S z m q h) (d : ℕ) (u : Back S z m q h)

def label (a : Front S z m q h) := (pair S z a.1).1

theorem gain_at (queries : ∀ a, Game.QueryBound (A a) (q+1)) (ok : d ≤ h)
    (depth : ∀ p, hit S z hh A k i (plant S z i w a d u) = some p → p.tree.depth = d) :
    gain S z hh A k i (plant S z i w a d u) =
    contrast (S.enc z ((P z).share (label S z a) (pair S z u.1).2))
      (score S z hh A k i (plant S z i w a d u)) := by
  unfold gain contrast
  congr 1
  cases loc : hit S z hh A k i (plant S z i w a d u) with
  | none =>
    rw [no_score S z hh A k i queries _ loc, no_score S z hh A k i queries _ loc]
  | some p =>
    rw [challenge, loc, Option.map_some, Option.getD_some, real, depth p loc,
      sheet_root S z i w a d u ok]
    rw [show world S z (plant S z i w a d u).1 = sheet S z i w a d u from rfl, sheet_tag]
    rfl

abbrev Scheme (P : Suite) (h m q b : ℕ) (State : Type) :=
  Player P h (Wide.count m q h) b State

def observedRow (Z : Scheme (P z) h m q (bits z) State) :=
  dispatch i (pool S z a) (coin S z) Z (label S z a) (pair S z u.1) (line S z u) u.2.2

def Replay (Z : Scheme (P z) h m q (bits z) State) : Prop :=
  ∀ x : Front S z m q h, ∃ j ≤ h, ∀ t : Back S z m q h,
    (∀ p, hit S z hh A k i (plant S z i w x j t) = some p → p.tree.depth = j) ∧
    ∀ y, score S z hh A k i (plant S z i w x j t) y = observedRow S z i x t Z y

variable (Z : Scheme (P z) h m q (bits z) State)

theorem replay_back (queries : ∀ a, Game.QueryBound (A a) (q+1))
    (sim : Replay S z hh A k i w Z) :
    (𝔼 t, gain S z hh A k i (late i (early i w a) t)) =
    𝔼 t, contrast (S.enc z ((P z).share (label S z a) (pair S z t.1).2))
      (observedRow S z i a t Z) := by
  obtain ⟨j, ok, active⟩ := sim a
  symm
  refine Fintype.expect_equiv (align m q h _ _ j) _ _ fun t ↦ ?_
  exact (congrArg (contrast _) (funext (active t).2).symm).trans
    (gain_at S z hh A k i w a j t queries ok (active t).1).symm

theorem replay_front (queries : ∀ a, Game.QueryBound (A a) (q+1))
    (sim : Replay S z hh A k i w Z) :
    (𝔼 x, 𝔼 t, gain S z hh A k i (late i (early i w x) t)) =
      𝔼 g, 𝔼 p, selected (S.key z) (pair S z) (coin S z) Z
        (pair S z g).1 (pair S z p).1 (pair S z p).2 := by
  simp_rw [replay_back S z hh A k i w _ Z queries sim]
  rw [uniform_product]
  refine expect_congr rfl fun g _ ↦ ?_
  simp_rw [uniform_product (A := Bits (S.pairs z).length)
    (B := Tail h (S.pairs z).length × Coins h (Wide.count m q h) (S.coins z).length)]
  rw [expect_comm]
  refine expect_congr rfl fun p _ ↦ expect_congr rfl fun x _ ↦ ?_
  rw [uniform_product]
  refine expect_congr rfl fun f _ ↦ ?_
  exact dispatch_law i (pool S z (g,x)) (coin S z) Z (pair S z g).1 (pair S z p)
    (pair S z ∘ f) (contrast (S.enc z ((P z).share (pair S z g).1 (pair S z p).2)))

theorem one (queries : ∀ a, Game.QueryBound (A a) (q+1))
    (Z : Trial S z m q h → Scheme (P z) h m q (bits z) State)
    (sim : ∀ x, Replay S z hh A k i x (Z x)) :
    (𝔼 x, gain S z hh A k i x) =
    𝔼 x, 𝔼 g, 𝔼 p, selected (S.key z) (pair S z) (coin S z) (Z x)
      (pair S z g).1 (pair S z p).1 (pair S z p).2 := by
  rw [two_stage i]
  exact expect_congr rfl fun x _ ↦ replay_front S z hh A k i x (Z x) queries (sim x)

end

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {m q h r : ℕ → ℕ} {σ : ℕ → Type}
    (hh : ∀ z, 0 < h z) (T : Phase.Private.Tagged P bits m q σ r) (z k : ℕ)

theorem total_replay
    (Z : Bits (r z) → Wide.Slot (q z) → Trial S z (m z) (q z) (h z) →
      Scheme (P z) (h z) (m z) (q z) (bits z) State)
    (sim : ∀ a i w, Replay S z (hh z) (localActor T z a) k i w (Z a i w)) :
    Phase.Private.totalFlex hh S T z k =
    𝔼 a, ∑ i, 𝔼 w, 𝔼 g, 𝔼 p, selected (S.key z) (pair S z) (coin S z) (Z a i w)
      (pair S z g).1 (pair S z p).1 (pair S z p).2 := by
  rw [total S hh T z k]
  refine expect_congr rfl fun a _ ↦ sum_congr rfl fun i _ ↦ ?_
  exact one S z (hh z) (localActor T z a) k i
    (Select.Meter.Actor.select_queries _) (Z a i) (sim a i)

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
