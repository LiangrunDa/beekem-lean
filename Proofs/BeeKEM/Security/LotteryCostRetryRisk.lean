module

public import Proofs.BeeKEM.Security.LotteryCostRetryTrial

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

open MeasureTheory IdealSecret Batch.Path
open Cost (Tick)
open Meter.Actor (Tagged select)

variable {σ : Type} {P : Suite} {n m q h w a L r p t : Nat}
    {C : Menu m q w} (hh : 0 < h) (fill : P.SK) (g : MapKey P n) (pad : Bits n)
    (A : Tagged P m n q σ) (k : Nat) (b : Bool)

namespace Catalog

variable (U : Catalog C) (pos : 0 < L)

def run (s : Fin L → Fin w) (x : Session P m n q h) : Tick Bool :=
  let z := pack s
  let out := (U.program pos).trial hh fill g pad A k b z.value x
  ⟨out.value, z.steps + out.steps + 3⟩

def runBound (m q h w L p t : Nat) :=
  8 * Nat.clog 2 (w^L * L) + 2 + trialBound m q h L (Catalog.price q L p) t + 3

theorem run_steps (fee : U.Within p) (actor : Meter.Actor.Fits A t)
    (s : Fin L → Fin w) (x : Session P m n q h) :
    (U.run hh fill g pad A k b pos s x).steps ≤ runBound m q h w L p t :=
  Nat.add_le_add_right (Nat.add_le_add (pack_steps s)
    ((U.program pos).trial_steps hh fill g pad A k (U.program_within pos fee) actor b _ _)) 3

theorem run_poly {m q h w L p t : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pw : Short w) (pl : PolyBound L) (pp : PolyBound p) (pt : PolyBound t) :
    PolyBound (fun z ↦ runBound (m z) (q z) (h z) (w z) (L z) (p z) (t z)) :=
  let address := Short.mul (short_pow pw pl) pl.clog_two
  let index := ((PolyBound.const 8).mul address).add (PolyBound.const 2)
  (index.add (trial_poly pm pq ph pl (price_poly pq pl pp) pt)).add (PolyBound.const 3)

end Catalog

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] (S : Sources P Unit)

noncomputable def low (C : Menu m q w) (a : Nat) : ℝ :=
  (sessions S m n q h).real {x | sparseEvent C k (record hh fill g pad A k b x) a}

noncomputable def loss (U : Catalog C) (pos : 0 < L) : ℝ :=
  ((independent w L).prod (sessions S m n q h)).real
    {x | (U.run hh fill g pad A k b pos x.1 x.2).value = true}

theorem low_nonneg (C : Menu m q w) (a : Nat) : 0 ≤ low hh fill g pad A k b S C a :=
  measureReal_nonneg

theorem loss_nonneg (U : Catalog C) (pos : 0 < L) : 0 ≤ loss hh fill g pad A k b S U pos :=
  measureReal_nonneg

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem loss_eq (U : Catalog C) (pos : 0 < L) :
    loss hh fill g pad A k b S U pos = (U.program pos).rate hh fill g pad A k S b := by
  have : SFinite (independent w L) := by rw [independent_eq]; infer_instance
  let event := {x : Fin (w^L) × Session P m n q h |
    ((U.program pos).trial hh fill g pad A k b x.1 x.2).value = true}
  exact ((pack_law (w := w) (L := L)).prod (MeasurePreserving.id (sessions S m n q h))).measureReal_preimage
    (Set.to_countable event).measurableSet.nullMeasurableSet

theorem loss_le (U : Catalog C) (pos : 0 < a) (rep : 0 < r) :
    loss hh fill g pad A k b S U (Nat.mul_pos pos rep) ≤
      low hh fill g pad A k b S C a + delta q r := by
  rw [loss_eq, Program.rate_eq]
  exact sparse_bound (sessions S m n q h) C k pos rep (record hh fill g pad A k b)
    (Set.to_countable _).measurableSet (fun _ ↦ (Set.to_countable _).measurableSet)

variable {K : Keys P} {e : P.SK ↪ Bits n} {f : Transform (Draw P m q h) n}
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h) (go : Matches g e f)

include v room go

theorem residual_loss (U : Catalog C) (pos : 0 < L) :
    residual (table C pos) k hh K e f S (select A) =
      Residual.gap (clear q k) hh K e f S (select A) k +
      diff (fun b ↦ loss hh fill g pad A k b S U pos) := by
  simp_rw [loss_eq]
  exact (U.program pos).residual_eq hh fill g pad A k S v room go (total C L)

theorem low_iff (C : Menu m q w) (a : Nat) :
    (∀ b, low hh fill g pad A k b S C a = 0) ↔
      Abundant C k (generate m q h hh K e) f (fun x ↦ select A (Derived.tags x))
        (draws S m q h) a := by
  apply forall_congr'
  intro bit
  have ok (t : Transcript (User m)) : ¬ sparseEvent C k t a ↔
      (Game.Accept k true t → clear q k t = true → Rich C k t a) := by
    constructor
    · exact fun outside _ pass ↦ Classical.byContradiction fun bad ↦ outside ⟨pass,bad⟩
    · rintro good ⟨pass,bad⟩
      apply bad
      exact fun i score ↦ good score.1 pass i score
  have law := Audit.Honest.record_zero_iff hh fill g pad A k S v room go (fun _ ↦ bit)
    (fun t ↦ sparseEvent C k t a)
  simp only [ok] at law
  exact law

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile
