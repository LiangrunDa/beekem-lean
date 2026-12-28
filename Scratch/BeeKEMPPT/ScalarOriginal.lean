import Mathlib.Algebra.Order.Chebyshev
import Scratch.BeeKEMPPT.ScalarLift
import Scratch.BeeKEMPPT.Research.global.TrialFields
import Scratch.BeeKEMPPT.Research.matrix.OriginalBridge
import Proofs.BeeKEM.PPT.Frontier.GroupedFinal

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

open IdealSecret Live Live.Wide Live.Wide.Select Phase.Private Phase.Private.Window
open PPT PPT.Frontier PPT.Frontier.Fields Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Record.Original (Replay localActor)
open scoped BigOperators NNReal ENNReal

variable {P : ℕ → Suite} {bits m q r h D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Indexed.Family σ} {τ : ℕ → Type}
    {T : Tagged P bits m q τ r}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 580000

theorem at_window (hh : ∀ z, 0 < h z) (S : Setup P bits) (W : Wire P)
    (T : Tagged P bits m q τ r) (A : Indexed.Family σ)
    (z k : ℕ)
    (sim : ∀ a i w, Replay S z (hh z) (localActor T z a) k i w
      (Projection.model S W (A k i.val) z (h z) (Wide.count (m z) (q z) (h z))
        (TrialTape.join S z a w) (fun _ => hh z))) :
    totalFlex hh S T z k =
      Indexed.total S W h (fun z => Wide.count (m z) (q z) (h z)) q
        (TrialTape.length S m q h r) A (fun z _ => hh z) z k := by
  refine Eq.trans ?_ (TrialTape.total S W m q h r h
    (fun z => Wide.count (m z) (q z) (h z)) A (fun z _ => hh z) z k).symm
  have replay := Record.Original.total_replay (State := σ) S hh T z k
    (fun a i w => Projection.model S W (A k i.val) z (h z) (Wide.count (m z) (q z) (h z))
      (TrialTape.join S z a w) (fun _ => hh z)) sim
  refine replay.trans ?_
  refine Finset.expect_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  apply Finset.expect_congr
  · ext u
    simp only [Finset.mem_univ]
  · intro w _
    rfl

open Finset

theorem row_loss (q k : ℕ) (hk : 1 ≤ k) (upper : k ≤ q+2) (f : ℕ → ℕ → ℝ) :
    (∑ i : Wide.Slot q, f k i.val)^2 ≤ ((q+1 : ℕ) : ℝ) *
      ((Indexed.count q : ℝ) * (𝔼 x : Bits (Indexed.digits q), 𝔼 y : Bits (Indexed.digits q),
        f (Indexed.window q (List.ofFn x)) (Indexed.slot q (List.ofFn y)) ^ 2)) := by
  classical
  obtain ⟨x,hx⟩ := Indexed.hit (q := q) (i := k-1) (by omega)
  have hw : Indexed.window q (List.ofFn x) = k := by
    rw [Indexed.window,hx,min_eq_right (by omega),Nat.sub_add_cancel hk]
  have slots (i : Wide.Slot q) : ∃ y : Bits (Indexed.digits q),
      Indexed.slot q (List.ofFn y) = i.val := by
    obtain ⟨y,hy⟩ := Indexed.hit (q := q) (i := i.val) (by omega)
    exact ⟨y,by rw [Indexed.slot,hy,min_eq_right (by omega)]⟩
  choose y hy using slots
  let pick : Wide.Slot q → Bits (Indexed.digits q) × Bits (Indexed.digits q) := fun i => (x,y i)
  have inj : Function.Injective pick := by
    intro i j eq
    apply Fin.ext
    rw [← hy i, ← hy j, show y i = y j from congrArg Prod.snd eq]
  let g := fun t : Bits (Indexed.digits q) × Bits (Indexed.digits q) =>
    (f (Indexed.window q (List.ofFn t.1)) (Indexed.slot q (List.ofFn t.2)))^2
  have h := sum_le_univ_sum_of_nonneg (s := univ.image pick) (f := g) (fun _ => sq_nonneg _)
  rw [← Fintype.card_mul_expect, uniform_product g, Fintype.card_prod, IdealSecret.card,
    sum_image inj.injOn] at h
  simp only [pick,g,hw,hy] at h
  have sq := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i : Wide.Slot q => f k i.val)
  rw [card_univ, show Fintype.card (Wide.Slot q) = q+1 from Fintype.card_fin _] at sq
  exact sq.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

open Levels.Family
abbrev poolSize (m q : ℕ → ℕ) (z : ℕ) :=
  Wide.count (m z) (q z) (Varying.height q z)

theorem reduce (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (err : Negligible S.honestError) (hh : ∀ z, 0 < h z)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (T : Tagged P bits m q τ r)
    (hA : Indexed.Time s A)
    (sim : ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ a i w,
      Replay S z (Varying.positive q z) (localActor T z a) k i w
        (Projection.model S W (A k i.val) z (Varying.height q z) (poolSize m q z)
          (TrialTape.join S z a w) (fun _ => Varying.positive q z))) :
    ∃ (copies : ℕ → ℕ) (hn : ComputableInPolyTime copies encUnary encUnary),
      let H := Record.Machine.bundle S W (Varying.height q) (poolSize m q) copies
      let S' := setup S H
      let W' := wire S H W
      let pp := inputs p (Record.Machine.program p p.size.height
        (TrialTape.count_time p p.size.height) hn) hn
      ∃ (_ : Boxes pp) (Z : Test → Bool) (u : ℕ → ℕ),
        Time Z ∧ ComputableInPolyTime u encUnary encUnary ∧
        HKR S' W' ∧ SingleCPA S' W' ∧ Negligible S'.honestError ∧
        (∀ z k, 1 ≤ k → (totalFlex hh S T z k)^2 ≤
          ((q z + 1 : ℕ) : ℝ) * ((Indexed.count (q z) : ℝ) * mean S' W' Z u z)) ∧
        (Cslib.Crypto.Negligible (fun z => ‖mean S' W' Z u z‖₊) → FlexSecure hh S T) := by
  let D := Varying.height q
  let N := poolSize m q
  let L := TrialTape.length S m q D r
  let hd : ∀ z, 0 < N z → 0 < D z := fun z _ => Varying.positive q z
  have hD : ComputableInPolyTime D encUnary encUnary := p.size.height
  have hN := TrialTape.count_time p hD
  have hL := TrialTape.length_time p hD
  have hu := Indexed.size_time p hD hN hL
  have hB := Indexed.calibrate_time p hA hD hN hL
  obtain ⟨n,hn,box,Z,hZ,hk',se',err',_,law⟩ := realize p hk se err hD hN hd hB
  refine ⟨n,hn,box,Z,_,hZ,hu,hk',se',err',?_⟩
  have eq (z k : ℕ) (pos : 1 ≤ k) :
      totalFlex hh S T z k = Indexed.total S W D N q L A hd z (clipped q z k) := by
    rw [flex_total_height hh (Varying.positive q) S room (fun _ => Nat.le_succ _) T,
      Disclosure.flex_capped (Varying.positive q) S T z k]
    exact at_window (Varying.positive q) S W T A z (clipped q z k)
      (sim z _ (clipped_pos q z pos) (clipped_le q z k))
  constructor
  · intro z k pos
    rw [eq z k pos, law, Indexed.square]
    exact row_loss (q z) _ (clipped_pos q z pos) (clipped_le q z k)
      (fun w i => Projection.mean S W D N (A w i) L z (hd z))
  · intro bound
    have cal : Cslib.Crypto.Negligible (fun z => ‖Projection.mean S W D N
        (Indexed.calibrate p D N L A) (Indexed.size S D N q L) z (hd z)‖₊) := by
      refine Eq.mp (congrArg Cslib.Crypto.Negligible (funext fun z => ?_)) bound
      exact congrArg (fun x : ℝ => ‖x‖₊) (law _ z)
    have small := Indexed.positives p D N L A hd cal
    have : ∀ z, Countable (P z).SK := fun z => (S.e z).injective.countable
    have : ∀ z, Countable (P z).DK := fun z => (S.key z).injective.countable
    rw [HeightGuard.iff_ki room err p, Phase.Private.flex_eq]
    refine small.mono fun z k pos => le_of_eq ?_
    simp only [Residual.magnitude, eq z k pos]

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar
