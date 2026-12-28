import Scratch.BeeKEMPPT.Research.fresh_probability.TrialTrace

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.HonestSource

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open Lottery.AddressSampler (rank)
open TrialTrace (retry)
open scoped BigOperators NNReal

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Indexed.Family σ}

def retag (p : Inputs S W m q r) (w : Word) (z : ℕ) (b : Word) :=
  pair (pair (p.program.pair (z,b)).1 (left (left w))) (right w)

def read (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Indexed.Family σ) :
    PPT.Reader := fun x ↦
  let z := x.1.1
  let v := Indexed.segments (L z) (S.pairs z).length (tapeLength S D N z) x.2
  TrialTrace.reader p D N L A ((z,retag p x.1.2 z v.2.1),x.2)

theorem read_time (p : Inputs S W m q r) (ht : Indexed.Time s A)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    ConditionalHKR.Fast (read p D N L A) := by
  let e := encProd (encProd encUnary encBits) encBits
  have inp : ComputableInPolyTime (@id ((ℕ × Word) × Word)) e e := id'
  have z := inp.fst'.fst'
  have w := inp.fst'.snd'
  have v := Indexed.segments_time (hL.comp z) (p.size.pairs.comp z)
    ((Record.Machine.hl p hD hN).comp z) inp.snd'
  have key := p.good.time.pair.comp (z.prod v.snd'.fst')
  have w' := pair_time (pair_time key.fst' (left_time (left_time w))) (right_time w)
  exact (TrialTrace.reader_time p ht hD hN hL).comp ((z.prod w').prod inp.snd')

def test (S : Setup P bits) (W : Wire P) (D N : ℕ → ℕ) (A : Indexed.Family σ)
    (z : ℕ) (ω : Word) (y b : TrialTrace.Seed S z) (t : Bits (tapeLength S D N z))
    (k i : ℕ) (u : Bits (bits z)) :=
  let a := ((S.pairs z).run b).value
  let label := ((S.pairs z).run y).value.1
  let packet := row (Record.Machine.source S z (D z) (N z) t) a.2
  Projection.score (A k i) z (D z) (N z) ω
    (W.pk z label,W.pk z a.1,Record.Machine.write S W z packet,List.ofFn u)

def mark (S : Setup P bits) (z : ℕ) (y c : TrialTrace.Seed S z) : Bits (bits z) :=
  (S.key z) ((P z).share ((S.pairs z).run y).value.1 ((S.pairs z).run c).value.2)

def drift (S : Setup P bits) (W : Wire P) (D N : ℕ → ℕ) (A : Indexed.Family σ)
    (z : ℕ) (ω : Word) (y b : TrialTrace.Seed S z) (t : Bits (tapeLength S D N z))
    (k i : ℕ) : ℝ :=
  let f := test S W D N A z ω y b t k i
  𝔼 c, 𝔼 v, Indexed.diff (f (mark S z y c),f v)

theorem expand (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Indexed.Family σ) (z : ℕ) :
    ConditionalHKR.energy S W (TrialTrace.width S D N q L) (read p D N L A) z =
    𝔼 x, 𝔼 ω : Bits (L z), 𝔼 b, 𝔼 t,
      𝔼 a : Bits (Indexed.digits (q z)), 𝔼 c : Bits (Indexed.digits (q z)),
      (drift S W D N A z (List.ofFn ω) x b t
        (Indexed.window (q z) (List.ofFn a)) (Indexed.slot (q z) (List.ofFn c)))^2 := by
  unfold ConditionalHKR.energy
  rw [retry]
  refine expect_congr rfl fun x _ => ?_
  rw [retry]
  let g := fun s =>
    (ConditionalHKR.gap S W (fun u => TrialTrace.feed p D N A u.1.1 (retag p u.1.2 u.1.1 s.2.1) s) z (rank _ x) [])^2
  refine Eq.trans ?_ ((Indexed.four (L z) (S.pairs z).length (tapeLength S D N z)
    (Indexed.digits (q z) + Indexed.digits (q z)) g).trans ?_)
  · refine expect_congr rfl fun a _ => ?_
    simp only [ConditionalHKR.tape, Equiv.symm_apply_apply]
    rfl
  refine expect_congr rfl fun ω _ => expect_congr rfl fun b _ => expect_congr rfl fun t _ => ?_
  let h := fun a c : Word =>
    (drift S W D N A z (List.ofFn ω) x b t (Indexed.window (q z) a) (Indexed.slot (q z) c))^2
  refine Eq.trans ?_ (Indexed.two _ _ h)
  refine expect_congr rfl fun v _ => ?_
  dsimp only [g, h, ConditionalHKR.gap, drift]
  congr 1
  rw [retry, retry _ (fun j => Lottery.Retry.mean fun k => Tally.point
    (ConditionalHKR.trial S W _ z (rank _ x) [] false j k)), ← expect_sub_distrib]
  refine expect_congr rfl fun y _ => ?_
  rw [retry, retry, ← expect_sub_distrib]
  refine expect_congr rfl fun u _ => ?_
  simp only [ConditionalHKR.trial, Copies.pairAt, ConditionalHKR.tape, Equiv.symm_apply_apply,
    TrialTrace.feed,retag,left_pair,right_pair,p.good.keys z b,Record.Machine.ok p D N z _ t,
    Tally.point,Indexed.diff,Indexed.value,mark,test]
  rfl

variable
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem slot_small (p : Inputs S W m q r) (hk : HKR S W) (ht : Indexed.Time s A)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z k i, 1 ≤ k → k ≤ q z+2 → i ≤ q z →
        (𝔼 x, 𝔼 ω : Bits (L z), 𝔼 b, 𝔼 t, (drift S W D N A z (List.ofFn ω) x b t k i)^2) ≤ ε z := by
  obtain ⟨δ,small,law⟩ := ConditionalHKR.conditional_square p hk
    (TrialTrace.width_time p hD hN hL) (read_time p ht hD hN hL)
  refine ⟨_, small.polynomiallyBounded_mul (Indexed.count_poly p.size.queries),?_⟩
  intro z k i pos up hi
  rw [NNReal.coe_mul, NNReal.coe_natCast, law, expand p D N L A z]
  simp only [mul_expect]
  refine expect_le_expect fun x _ => expect_le_expect fun ω _ =>
    expect_le_expect fun b _ => expect_le_expect fun t _ => ?_
  simpa only [mul_expect] using
    Indexed.entry (q z) (drift S W D N A z (List.ofFn ω) x b t) pos up hi

end Proofs.BeeKEM.Security.ScalarTransfer.Product.HonestSource
end
