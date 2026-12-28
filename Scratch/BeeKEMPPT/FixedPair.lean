import Proofs.BeeKEM.PPT.Scalar.Bound

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record

open IdealSecret Finset
open scoped BigOperators

variable {P : Suite} {D N n b l c : ℕ} {State : Type}

def fixedTrial (K : Keys P) (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (obs : Observe P) (a f : P.PK) : ℝ :=
  𝔼 x, 𝔼 y, 𝔼 t, trial e coin obs (a,K.sk a) (f,K.sk f) (pair x) (pair y) t

theorem fixed_packed (K : Keys P) (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (write : Packet P D N → Tail n b)
    (z : Player P D N b State) (read : Decode P n b)
    (hp : ∀ i, K.sk (pair i).1 = (pair i).2)
    (hg : ∀ x y, 0 < b → Good K pair coin write z read (pair y).1 (pair x).1)
    (a f : Public P n) :
    fixedTrial (Product.keys e coin (payload pair coin write) K) (Product.blocks n b).symm
      (packPairs pair n) id (packRead e coin (payload pair coin write) read) a f =
    manyMean e pair coin z := by
  let pick := fun t => Product.tapes n l t none
  let direct := fun x y => selected e pair coin z (pair y).1 (pair x).1 (pair x).2
  refine Eq.trans (b := 𝔼 x, 𝔼 y, direct (pick x) (pick y)) ?_ ?_
  · unfold fixedTrial
    refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
    let pk := fun t => (packPairs pair n t).1
    have pe (t) : packPairs pair n t = (pk t, K.sk ∘ pk t) :=
      Prod.ext rfl (pack_sk K pair hp t)
    refine Eq.trans ?_ ((coin_mean K e pair coin write z read a f (pk x) (pk y)
      (hg (pick x) (pick y))).trans ?_)
    · refine expect_congr rfl fun t _ => ?_
      rw [pe x, pe y]
      exact trial_packed K e pair coin write read a f _ _ _
    · exact congrArg (selected e pair coin z (pk y none) (pk x none)) (hp (pick x))
  · refine Eq.trans ?_ (first_mean n l (fun x => 𝔼 y, direct x y))
    exact expect_congr rfl fun x _ => first_mean n l (direct (pick x))

end Proofs.BeeKEM.Security.ScalarTransfer.Record

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

variable {P : ℕ → Suite} {bits m q r D N copies : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Projection.Stages σ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 660000

def fixedRaw (S : Setup P bits) (W : Wire P) (Z : Test → Bool) (z : ℕ)
    (ω : Word) (a f : (P z).PK) : ℝ :=
  Record.fixedTrial (S.K z) (S.key z) (fun t => ((S.pairs z).run t).value)
    (fun t => ((S.coins z).run t).value) (observe S W Z z ω) a f

def fixedMean (S : Setup P bits) (W : Wire P) (Z : Test → Bool) (u : ℕ → ℕ)
    (z : ℕ) (a f : (P z).PK) : ℝ :=
  𝔼 ω : Bits (u z), fixedRaw S W Z z (List.ofFn ω) a f

theorem fixed_lift (S : Setup P bits) (W : Wire P) (C : PPT.Local)
    (ok : ShareCorrect (setup S (Record.Machine.bundle S W D N copies))
      (wire S (Record.Machine.bundle S W D N copies) W) C)
    (z : ℕ) (room : ∀ x (t : Record.Machine.Tape S z (D z) (N z)),
      2 * (Record.Machine.write S W z
        (row (Record.Machine.source S z (D z) (N z) t) x)).length + 1 ≤ copies z)
    (hd : 0 < N z → 0 < D z) (A : Projection.Stages σ) (ω : Word)
    (a f : Public (P z) (copies z)) :
    let H := Record.Machine.bundle S W D N copies
    fixedRaw (setup S H) (wire S H W) (lifted C bits D N copies A) z ω a f =
      Projection.gap S W D N A z ω hd := by
  dsimp only [fixedRaw]
  rw [lifted_observe ok A D N z ω]
  let pair := fun t => ((S.pairs z).run t).value
  let coin := fun t => ((S.coins z).run t).value
  let write : Packet (P z) (D z) (N z) → Tail (copies z) (bits z) :=
    Projection.write S W z (copies z)
  exact Record.fixed_packed (S.K z) (S.key z) pair coin write
    (Projection.model S W A z (D z) (N z) ω hd)
    (Projection.read W A z (D z) (N z) (copies z) (bits z) ω) (S.pointwise z)
    (fun _ _ => Projection.good S W A z ω hd pair coin room _ _) a f

open IdealSecret Live Live.Wide Live.Wide.Select Phase.Private Phase.Private.Window
open PPT PPT.Frontier PPT.Frontier.Fields Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal ENNReal

open Oracle.RandomBits (clipped clipped_pos clipped_le)

variable {h : ℕ → ℕ}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 580000

open Levels.Family

theorem fixed_program (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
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
        (∀ z ω a f, fixedRaw S' W' Z z ω a f = raw S' W' Z z ω) ∧
        (∀ z a f, fixedMean S' W' Z u z a f = mean S' W' Z u z) ∧
        (∀ z, 0 ≤ mean S' W' Z u z) ∧
        (∀ z k, 1 ≤ k → (totalFlex hh S T z k)^2 ≤
          ((q z + 1 : ℕ) : ℝ) * ((Indexed.count (q z) : ℝ) * mean S' W' Z u z)) ∧
        (Cslib.Crypto.Negligible (fun z => ‖mean S' W' Z u z‖₊) → FlexSecure hh S T) := by
  intro T
  obtain ⟨A,hA,impl⟩ := TrialRun.stages p
    (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r)
  let D := Varying.height q
  let N := poolSize m q
  let L := TrialTape.length S m q D r
  let hd : ∀ z, 0 < N z → 0 < D z := fun z _ => Varying.positive q z
  have hD : ComputableInPolyTime D encUnary encUnary := p.size.height
  have hN := TrialTape.count_time p hD
  have hL := TrialTape.length_time p hD
  have hu := Indexed.size_time p hD hN hL
  have hB := Indexed.calibrate_time p hA hD hN hL
  obtain ⟨n,hn,box,space,hk',se',err'⟩ := qualify p hk se err hD hN
  let H := Record.Machine.bundle S W D N n
  let pp := inputs p (Record.Machine.program p hD hN hn) hn
  let B := Indexed.calibrate p D N L A
  let Z := lifted pp.program bits D N n B
  let u := Indexed.size S D N q L
  have ht : Time Z := lifted_time pp.good.time p.size.secret hD hN hn hB
  have raw_eq (z : ℕ) (ω : Word) : raw (setup S H) (wire S H W) Z z ω =
      Projection.gap S W D N B z ω (hd z) :=
    raw_lift S W pp.program pp.good.share z (space z) (hd z) B ω
  have fixed (z : ℕ) (ω : Word) (x y : Public (P z) (n z)) :
      fixedRaw (setup S H) (wire S H W) Z z ω x y = raw (setup S H) (wire S H W) Z z ω :=
    (fixed_lift S W pp.program pp.good.share z (space z) (hd z) B ω x y).trans (raw_eq z ω).symm
  have law (z : ℕ) : mean (setup S H) (wire S H W) Z u z =
      Projection.mean S W D N (Indexed.calibrate p D N L A) (Indexed.size S D N q L) z (hd z) :=
    Finset.expect_congr rfl fun i _ => raw_eq z (List.ofFn i)
  refine ⟨n,hn,box,Z,u,ht,hu,hk',se',err',fixed,?_,?_,?_⟩
  · intro z x y
    exact Finset.expect_congr rfl fun i _ => fixed z (List.ofFn i) x y
  · intro z
    rw [law, Indexed.square]
    exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _
  have eq (z k : ℕ) (pos : 1 ≤ k) :
      totalFlex hh S T z k = Indexed.total S W D N q L A hd z (clipped q z k) := by
    rw [flex_total_height hh (Varying.positive q) S room (fun _ => Nat.le_succ _) T,
      Disclosure.flex_capped (Varying.positive q) S T z k]
    exact at_window (Varying.positive q) S W T A z (clipped q z k)
      (impl.sim z _ (clipped_pos q z pos) (clipped_le q z k))
  constructor
  · intro z k pos
    rw [eq z k pos, law, Indexed.square]
    exact row_loss (q z) _ (clipped_pos q z pos) (clipped_le q z k)
      (fun w i => Projection.mean S W D N (A w i) L z (hd z))
  · intro bound
    have cal : Cslib.Crypto.Negligible (fun z => ‖Projection.mean S W D N
        (Indexed.calibrate p D N L A) (Indexed.size S D N q L) z (hd z)‖₊) := by
      refine Eq.mp (congrArg Cslib.Crypto.Negligible (funext fun z => ?_)) bound
      exact congrArg (fun x : ℝ => ‖x‖₊) (law z)
    have small := Indexed.positives p D N L A hd cal
    have : ∀ z, Countable (P z).SK := fun z => (S.e z).injective.countable
    have : ∀ z, Countable (P z).DK := fun z => (S.key z).injective.countable
    rw [HeightGuard.iff_ki room err p, Phase.Private.flex_eq]
    refine small.mono fun z k pos => le_of_eq ?_
    simp only [Residual.magnitude, eq z k pos]

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

end
