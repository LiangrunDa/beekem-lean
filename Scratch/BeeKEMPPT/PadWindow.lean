import Scratch.BeeKEMPPT.ExactRow
import Scratch.BeeKEMPPT.PadProjection

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad

open Scalar (row_energy row_small_iff poolSize qualify)
open IdealSecret Live Live.Wide Live.Wide.Select Phase.Private Phase.Private.Window
open PPT PPT.Frontier PPT.Frontier.Fields Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Lottery.AddressSampler (rank)
open scoped BigOperators NNReal ENNReal

open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Levels.Family

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 700000

variable {P : ℕ → Suite} {bits m q r h : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem exact_program (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (err : Negligible S.honestError) (hh : ∀ z, 0 < h z)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (a : Machine.Program) :
    let T := Machine.tagged a (channel S W m) W q r
    ∃ (copies : ℕ → ℕ) (hn : ComputableInPolyTime copies encUnary encUnary),
      let H := Record.Machine.bundle S W (Varying.height q) (poolSize m q) copies
      let S' := setup S H
      let W' := wire S H W
      let pp := inputs p (Record.Machine.program p p.size.height
        (TrialTape.count_time p p.size.height) hn) hn
      ∃ (_ : Boxes pp) (Z : Test → Bool) (u : ℕ → ℕ),
        Time Z ∧ ComputableInPolyTime u encUnary encUnary ∧
        HKR S' W' ∧ SingleCPA S' W' ∧ Negligible S'.honestError ∧
        (∀ z ω k j, (blocks (copies z) (bits z) k).2 = (blocks (copies z) (bits z) j).2 →
          ∀ l, atKeys S' W' Z z ω k j = atKeys S' W' Z z ω l l) ∧
        (∀ z k j, (blocks (copies z) (bits z) k).2 = (blocks (copies z) (bits z) j).2 →
          (𝔼 x : Bits (u z), atKeys S' W' Z z (List.ofFn x) k j) = together S' W' Z u z) ∧
        (∀ z, 0 ≤ together S' W' Z u z) ∧
        (∀ z, (Gauge.span q z : ℝ)^2 * together S' W' Z u z =
          Gauge.energy q (totalFlex hh S T) z) ∧
        (Cslib.Crypto.Negligible (fun z => ‖together S' W' Z u z‖₊) ↔ FlexSecure hh S T) := by
  intro T
  obtain ⟨A,hA,_,eq,_⟩ := TrialTrace.program p err hh room a
  let D := Varying.height q
  let N := poolSize m q
  let L := TrialTape.length S m q D r
  let hd : ∀ z, 0 < N z → 0 < D z := fun z _ => Varying.positive q z
  have hD : ComputableInPolyTime D encUnary encUnary := p.size.height
  have hN := TrialTape.count_time p hD
  have hL := TrialTape.length_time p hD
  let R := TrialTrace.RowMean.length q L
  let F := TrialTrace.RowMean.family q A
  have hR := TrialTrace.RowMean.length_time p.size.queries hL
  have hF := TrialTrace.RowMean.time hA p.size.queries
  have hu := Indexed.size_time p hD hN hR
  have hB := Indexed.calibrate_time p hF hD hN hR
  obtain ⟨n,hn,box,space,hk',se',err'⟩ := qualify p hk se err hD hN
  let H := Record.Machine.bundle S W D N n
  let B := Indexed.calibrate p D N R F
  let Z := lifted bits D N n B
  let u := Indexed.size S D N q R
  have ht : Time Z := lifted_time p.size.secret hD hN hn hB
  have law (z : ℕ) : together (setup S H) (wire S H W) Z u z =
      Projection.mean S W D N (Indexed.calibrate p D N R F) (Indexed.size S D N q R) z (hd z) :=
    together_lift S W z (space z) (hd z) B u
  let E := together (setup S H) (wire S H W) Z u
  have energy (z : ℕ) : (Gauge.span q z : ℝ) ^ 2 * E z =
      Gauge.energy q (totalFlex hh S T) z := by
    rw [show E z = _ from law z, TrialTrace.RowMean.square p D N L A z,
      ← row_energy]
    refine congrArg (_ * ·) (expect_congr rfl fun x _ => ?_)
    let k := Indexed.window (q z) (List.ofFn x)
    have pos : 1 ≤ k := Nat.succ_pos _
    have cut : clipped q z k = k := by
      dsimp [k, Indexed.window, clipped, Phase.cap]
      omega
    have yes : totalFlex hh S T z k = TrialTrace.actual S W m q r A z k :=
      (eq z k pos).trans (congrArg (TrialTrace.actual S W m q r A z) cut)
    rw [show totalFlex hh S T z (Indexed.window (q z) (List.ofFn x)) = _ from yes]
  have nn (z : ℕ) : 0 ≤ E z := by
    rw [show E z = _ from law z, TrialTrace.RowMean.square p D N L A z]
    exact expect_nonneg fun _ _ => sq_nonneg _
  refine ⟨n,hn,box,Z,u,ht,hu,hk',se',err',?_,?_,nn,energy,?_⟩
  · intro z ω k j same l
    exact (atKeys_lift S W z (space z) (hd z) B ω k j same).trans
      (atKeys_lift S W z (space z) (hd z) B ω l l rfl).symm
  · intro z k j same
    refine Eq.trans ?_ (law z).symm
    exact expect_congr rfl fun x _ ↦ atKeys_lift S W z (space z) (hd z) B _ k j same
  have : ∀ z, Countable (P z).SK := fun z => (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z => (S.key z).injective.countable
  have cut_eq : Levels.Family.cut q (totalFlex hh S T) = totalFlex hh S T :=
    funext fun z => funext fun k => (Disclosure.flex_capped hh S T z k).symm
  rw [HeightGuard.iff_ki room err p, Phase.Private.flex_eq,
    row_small_iff (bounded p.size.queries) (totalFlex hh S T) E nn energy, cut_eq]

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end
