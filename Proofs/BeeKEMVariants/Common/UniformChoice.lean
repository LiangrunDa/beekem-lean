module

public import Proofs.BeeKEMVariants.Common.UniformEntry
public import CslibFrontier.Probability.PMF.UniformEval
public import Proofs.BeeKEM.PPT.Frontier.Layout
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

noncomputable section

namespace BeeKEMVariants.UniformChoice

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Finset MeasureTheory Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret Oracle Oracle.OneKey.Meter PPT PPT.Frontier
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open UniformEntry (rate encoded_accept)
open scoped BigOperators ENNReal

abbrev Params := (ℕ × ℕ) × (ℕ × ℕ) × Bool

def paramEncoding := encProd (encProd encUnary encUnary) (encProd (encProd encUnary encUnary) encBool)

structure Code where
  width : Params → ℕ
  read : (Params × Word) × Word → Bool
  count : ComputableInPolyTime width paramEncoding encUnary
  body : ComputableInPolyTime read (encProd (encProd paramEncoding encBits) encBits) encBool

def Code.accept (C : Code) (a : Params) (w : Word) : ℝ :=
  𝔼 t : Bits (C.width a), if C.read ((a,w), List.ofFn t) then (1 : ℝ) else 0

private theorem Code.accept_eq (C : Code) (a : Params) (w : Word) :
    (((PPT.toss (C.width a)).map fun t ↦ C.read ((a,w), t)) true).toReal = C.accept a w := by
  rw [toss_eq, BitString.uniformList, PMF.map_comp]
  change ((Cslib.Probability.PMF.uniformOfFintype (Bits (C.width a))).bind
    (fun t ↦ PMF.pure (C.read ((a,w), List.ofFn t))) true).toReal = _
  rw [PMF.uniformOfFintype_bind_apply_toReal, Code.accept, Fintype.expect_eq_sum_div_card]
  simp [PMF.pure_apply, apply_ite ENNReal.toReal]

variable {P : ℕ → Suite} {bits m q r N : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

abbrev Scores (P : ℕ → Suite) (N : ℕ → ℕ) :=
  ∀ z, ℕ → Fin (N z) → Fin (N z) → Bool → Input (P z) → ℝ

def Accepts (S : Setup P bits) (W : Wire P) (q N : ℕ → ℕ) (f : Scores P N) (C : Code) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ (i e : Fin (N z)) b v,
    f z k i e b v = C.accept ((z,k),(i.val,e.val),b) (Wire.keyInput S W frame z v)

def diff (S : Setup P bits) (f : Scores P N) (z k : ℕ) (i e : Fin (N z)) (b : Bool) : ℝ :=
  rate S z true (f z k i e b) - rate S z false (f z k i e b)

private def cap (q N : ℕ → ℕ) (z : ℕ) := (q z + 3) * N z * N z * 2

private def pack (k : ℕ) {n : ℕ} (i e : Fin n) (b : Bool) :=
  ((k * n + i.val) * n + e.val) * 2 + b.toNat

private def unpack (N : ℕ → ℕ) (p : ℕ × ℕ) : Params :=
  let n := N p.1
  let row := p.2 / 2
  let front := row / n
  ((p.1,front / n),(front % n, row % n), decide (p.2 % 2 = 1))

private theorem digit_div {n d : ℕ} (k : ℕ) (hd : d < n) : (k * n + d) / n = k := by
  rw [Nat.mul_comm k, Nat.mul_add_div (Nat.zero_lt_of_lt hd), Nat.div_eq_of_lt hd, Nat.add_zero]

private theorem unpack_pack (N : ℕ → ℕ) (z k : ℕ) (i e : Fin (N z)) (b : Bool) :
    unpack N (z, pack k i e b) = ((z,k),(i.val,e.val),b) := by
  simp only [unpack, pack, digit_div _ b.toNat_lt, digit_div _ e.isLt, digit_div _ i.isLt,
    Nat.mul_add_mod_of_lt b.toNat_lt, Nat.mul_add_mod_of_lt e.isLt, Nat.mul_add_mod_of_lt i.isLt]
  cases b <;> rfl

private theorem digit_bounds {k K d n : ℕ} (lo : 1 ≤ k) (hi : k < K) (hd : d < n) :
    1 ≤ k * n + d ∧ k * n + d < K * n := by
  refine ⟨(Nat.mul_pos lo (Nat.zero_lt_of_lt hd)).trans_le (Nat.le_add_right _ _), ?_⟩
  have h := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul] at h
  exact (Nat.add_lt_add_left hd _).trans_le h

private theorem pack_bounds (q N : ℕ → ℕ) (z k : ℕ) (lo : 1 ≤ k) (hi : k ≤ q z + 2)
    (i e : Fin (N z)) (b : Bool) :
    1 ≤ pack k i e b ∧ pack k i e b ≤ cap q N z + 2 := by
  obtain ⟨l,h⟩ := digit_bounds lo (Nat.lt_succ_of_le hi) i.isLt
  obtain ⟨l,h⟩ := digit_bounds l h e.isLt
  obtain ⟨l,h⟩ := digit_bounds l h b.toNat_lt
  exact ⟨l, h.le.trans (Nat.le_add_right _ _)⟩

private theorem unpack_time (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (unpack N) (encProd encUnary encUnary) paramEncoding := by
  have z := ComputableInPolyTime.fst encUnary encUnary
  have j := ComputableInPolyTime.snd encUnary encUnary
  have n := hN.comp z
  have row := unary_div' j (.const 2)
  have front := unary_div' row n
  have bit := (unary_mod' j (.const 2)).decide_eq' (.const 1)
  exact (z.prod (unary_div' front n)).prod (((unary_mod' front n).prod (unary_mod' row n)).prod bit)

private def widths (C : Code) (N : ℕ → ℕ) : RandomBits.Programs (fun _ ↦ Unit) :=
  fun z j ↦ ⟨C.width (unpack N (z,j)), fun _ ↦ ⟨none, 1⟩⟩

private def reader (C : Code) (N : ℕ → ℕ) (j : ℕ) : Reader :=
  fun p ↦ C.read ((unpack N (p.1.1, j), p.1.2), p.2)

private theorem reads (C : Code) (hN : ComputableInPolyTime N encUnary encUnary) :
    Reads (widths C N) (reader C N) := by
  refine ⟨C.count.comp (unpack_time hN), ?_⟩
  let left := encProd (encProd encUnary encUnary) encBits
  have input := ComputableInPolyTime.fst left encBits
  have tape := ComputableInPolyTime.snd left encBits
  exact C.body.comp ((((unpack_time hN).comp input.fst').prod input.snd').prod tape)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).SK] [∀ z, MeasurableSingletonClass (P z).DK]
    {f : Scores P N} {C : Code}

private theorem at_pack (ok : Accepts S W q N f C) (z k : ℕ) (lo : 1 ≤ k) (hi : k ≤ q z + 2)
    (i e : Fin (N z)) (b mode : Bool) :
    ((keyLaw S (Wire.keyInput S W frame) mode z).bind
      (readTest (width (atIndex (widths C N) (pack k i e b))) (reader C N (pack k i e b)) z)
      true).toReal = rate S z mode (f z k i e b) := by
  rw [encoded_accept]
  apply congrArg (rate S z mode)
  funext v
  rw [ok z k lo hi i e b v]
  simp only [readTest, width, atIndex, widths, reader, unpack_pack]
  exact C.accept_eq _ _

theorem entry_small (p : Inputs S W m q r) (hk : HKR S W)
    (hN : ComputableInPolyTime N encUnary encUnary) (ok : Accepts S W q N f C) :
    ∃ ε : ℕ → ℝ, Negligible (fun z ↦ ENNReal.ofReal (ε z)) ∧
      ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ i e b, |diff S f z k i e b| ≤ ε z := by
  have sample : Samplers (keyLaw S (Wire.keyInput S W frame)) :=
    fun b ↦ ⟨drawKey S p.program b,
      draw_key_time p.size.secret p.size.pairs p.good.time b,
      fun z ↦ (draw_key_law S p.program b z).trans (sample_key frame p.good.keys p.good.share b z)⟩
  have poly : PolyBound (cap q N) :=
    ((((bounded p.size.queries).add (PolyBound.const 3)).mul (bounded hN)).mul
      (bounded hN)).mul (PolyBound.const 2)
  obtain ⟨ε, small, bound⟩ := read_uniform hk poly sample (reads C hN)
  refine ⟨ε, small, fun z k lo hi i e b ↦ ?_⟩
  obtain ⟨lower, upper⟩ := pack_bounds q N z k lo hi i e b
  have close := bound z (pack k i e b) lower upper
  simpa only [diff, at_pack ok z k lo hi i e b true, at_pack ok z k lo hi i e b false] using close

theorem sum_small (p : Inputs S W m q r) (hk : HKR S W)
    (hN : ComputableInPolyTime N encUnary encUnary) (ok : Accepts S W q N f C) :
    WindowSmall q (fun z k ↦ |∑ i, ∑ e, (diff S f z k i e true - diff S f z k i e false)|) := by
  obtain ⟨ε, small, bound⟩ := entry_small p hk hN ok
  refine ⟨fun z ↦ ((N z * N z * 2 : ℕ) : ℝ) * ε z, ?_, fun z k lo hi ↦ ?_⟩
  · have poly := ((bounded hN).mul (bounded hN)).mul (PolyBound.const 2)
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
      small.mul_poly poly
  · calc
      _ ≤ ∑ _i : Fin (N z), ∑ _e : Fin (N z), (ε z + ε z) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦ ?_)
        exact (abs_sub _ _).trans (add_le_add (bound z k lo hi i e true) (bound z k lo hi i e false))
      _ = _ := by simp [nsmul_eq_mul]; ring

end BeeKEMVariants.UniformChoice
