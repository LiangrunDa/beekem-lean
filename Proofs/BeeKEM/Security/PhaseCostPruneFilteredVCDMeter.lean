module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDProject
public import Proofs.BeeKEM.Security.PhaseCostPruneEdge

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Meter

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Neighborhood (Coord)
open Peel (Active)
open Peel.Meter (Program Step)
open Cost (Tick every every_true every_steps scan_poly scanBound)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (testSome testSome_value testSome_steps testBound test_poly
  fillBound fill_poly)
open Joint.Meter
open Pack.Labeling (coords)
open Learning.Meter (TraceCode)

section Cache

variable {m q W n p : Nat} {F : Feature m q W} (D : Feature.Program F) (k : Nat)
    (Y : Fin n → Trace m) (a : Active n)

abbrev Cache (m q n : Nat) := Fin n → Color.Sheet m q

def cache : Tick (Cache m q n) :=
  Cost.Path.table fun i ↦ Color.load D k (Y i)

theorem cache_value :
    (cache D k Y).value = fun i ↦ Color.sheet (Joint.limits F k (Y i)) := by
  simp only [cache,table_value,Color.load_value]

theorem cache_steps (fast : D.Within p) (len : TraceCode.Sized q Y) :
    (cache D k Y).steps ≤ fillBound n (Color.loadCost m q p) :=
  table_steps fun i ↦ Color.load_steps D k _ fast (len i).1 (len i).2

def active (W : Nat) (T : Cache m q n) (a : Active n) (c : Coord m q) : Tick Bool :=
  testSome n fun i ↦ testSome n fun j ↦
    ⟨a i && a j && Prune.Meter.conflict W (T i c) (T j c),2*Nat.clog 2 W+41⟩

def locate (W : Nat) (T : Cache m q n) (a : Active n) : Tick (Coord m q → Bool) :=
  let t := Cost.Path.table fun i : Fin (Color.width m q) ↦
    active W T a (finSumFinEquiv.symm i)
  ⟨fun c ↦ t.value (finSumFinEquiv c),t.steps+3⟩

theorem locate_value : (locate W (cache D k Y).value a).value = hot F k Y a := by
  funext c
  simp only [locate,table_value,Equiv.symm_apply_apply,active,testSome_value,cache_value]
  rfl

def locateCost (m q W n : Nat) :=
  fillBound (Color.width m q) (testBound n (testBound n (2*Nat.clog 2 W+41)))+3

theorem locate_steps (W : Nat) (T : Cache m q n) :
    (locate W T a).steps ≤ locateCost m q W n := by
  apply Nat.add_le_add_right _ 3
  exact table_steps fun _ ↦ testSome_steps fun _ ↦ testSome_steps fun _ ↦ le_rfl

def flag (b : Bool) (e : Color.Entry m q) := if b then e.low else !e.high

def matchAt (T : Cache m q n) (b : Bool) (h : Coord m q → Bool) (i j : Fin n) :
    Tick Bool :=
  let e := every (coords m q) fun c ↦
    ⟨(h c && flag b (T j c)) == (h c && flag b (T i c)),24⟩
  ⟨e.value,e.steps+5*Color.width m q+3⟩

theorem matchAt_value (b : Bool) (i j : Fin n) :
    (matchAt (cache D k Y).value b (hot F k Y a) i j).value =
      same (key F k b Y a) i j := by
  apply Bool.eq_iff_iff.mpr
  simp only [matchAt,cache_value,every_true,Pack.Labeling.mem_coords,true_implies,
    beq_iff_eq,same,decide_eq_true_eq,Finset.ext_iff,key,signature,Finset.mem_filter,
    Finset.mem_univ,true_and]
  apply forall_congr'
  intro c
  exact Bool.eq_iff_iff

def matchCost (m q : Nat) := scanBound (Color.width m q) 24 + 5 * Color.width m q + 3

theorem matchAt_steps (T : Cache m q n) (b : Bool) (h : Coord m q → Bool) (i j : Fin n) :
    (matchAt T b h i j).steps ≤ matchCost m q := by
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add_right _ (5 * Color.width m q)
  exact every_steps (Pack.Labeling.length_coords m q).le (fun _ _ ↦ le_rfl)

def cohort (T : Cache m q n) (b : Bool) (h : Coord m q → Bool) (i : Fin n) : Tick (Active n) :=
  Cost.Path.table (matchAt T b h i)

theorem cohort_value (b : Bool) (i : Fin n) :
    (cohort (cache D k Y).value b (hot F k Y a) i).value =
      same (key F k b Y a) i := by
  funext j
  simp only [cohort,table_value,matchAt_value]

theorem cohort_steps (T : Cache m q n) (b : Bool) (h : Coord m q → Bool) (i : Fin n) :
    (cohort T b h i).steps ≤ fillBound n (matchCost m q) :=
  table_steps fun j ↦ matchAt_steps T b h i j

end Cache

section Choose

variable {n p : Nat}
    (a : Active n) (f : Fin n → Tick (Active n))

def vote : List (Fin n) → Tick (Active n)
  | [] => ⟨fun _ ↦ false,1⟩
  | i::is =>
    let t := Blend.Meter.compare (fun _ ↦ f i) (fun _ ↦ vote is) a
    ⟨t.value,t.steps+3⟩

theorem vote_value {α : Type} [DecidableEq α] (g : Fin n → α)
    (eq : ∀ i, (f i).value = same g i) (xs : List (Fin n)) :
    (vote a f xs).value = best a g xs := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp only [vote,Blend.Meter.compare_value,ih,eq,best]

def voteCost (n p r : Nat) := 1+r*(p+Blend.Meter.scoreCost n+Blend.Meter.scoreCost n+8)

theorem vote_steps (cheap : ∀ i, (f i).steps ≤ p) (xs : List (Fin n)) :
    (vote a f xs).steps ≤ voteCost n p xs.length := by
  induction xs with
  | nil => simp [vote,voteCost]
  | cons i is ih =>
    have both := Blend.Meter.compare_steps (D := fun _ ↦ f i)
      (E := fun _ ↦ vote a f is) (a := a) (cheap i) ih
    rw [vote]
    refine (Nat.add_le_add_right both 3).trans ?_
    unfold Blend.Meter.price voteCost
    rw [List.length_cons,Nat.succ_mul]
    omega

end Choose

section Round

variable {m q n W p : Nat} {F : Feature m q W} (D : Feature.Program F) (k : Nat)
    (b : Bool) (Y : Fin n → Trace m)

def step (W : Nat) (b : Bool) (T : Cache m q n) : Step n := fun a ↦
  let h := locate W T a
  let u := vote a (cohort T b h.value) (List.finRange n)
  ⟨u.value,h.steps+u.steps+4*n+5⟩

theorem step_value (a : Active n) :
    (step W b (cache D k Y).value a).value = select F k b n Y a := by
  simp only [step,locate_value]
  exact vote_value _ _ _ (cohort_value D k Y a b) _

def cost (m q W n : Nat) :=
  locateCost m q W n+voteCost n (fillBound n (matchCost m q)) n+4*n+5

theorem step_steps (W : Nat) (T : Cache m q n) (a : Active n) :
    (step W b T a).steps ≤ cost m q W n := by
  apply Nat.add_le_add_right _ 5
  apply Nat.add_le_add_right _ _
  apply Nat.add_le_add (locate_steps a W T)
  simpa only [List.length_finRange] using vote_steps a (cohort T b (locate W T a).value)
    (cohort_steps _ _ _) (List.finRange n)

def program : Program F (select F k b) where
  field := D
  prepare _ X :=
    let t := cache D k X
    ⟨step W b t.value,t.steps+3⟩
  correct _ X a := step_value D k b X a

def price (m q W n p : Nat) :=
  p+(fillBound n (Color.loadCost m q p)+3)+cost m q W n

theorem within (n : Nat) (cheap : D.Within p) :
    (program D k b).Within n (price m q W n p) := by
  refine ⟨fun i xs len view ↦ (cheap i xs len view).trans ?_,?_,?_⟩
  · exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · intro X len
    exact (Nat.add_le_add_right (cache_steps D k X cheap len) 3).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  intro X _ a
  exact (step_steps b W _ a).trans (Nat.le_add_left _ _)

end Round

section Family

variable {bits m q W p n N : Nat → Nat} {F : Fields bits m q N W}

theorem price_poly (pm : PolyBound m) (pq : PolyBound q) (pW : Lottery.Short W)
    (pn : PolyBound n) (pp : PolyBound p) :
    PolyBound (fun z ↦ price (m z) (q z) (W z) (n z) (p z)) :=
  let w := Color.width_poly pm pq
  let mark := (fill_poly w (test_poly pn (test_poly pn
    (((PolyBound.const 2).mul pW).add (PolyBound.const 41))))).add (PolyBound.const 3)
  let pair := ((scan_poly w (PolyBound.const 24)).add
    ((PolyBound.const 5).mul w)).add (PolyBound.const 3)
  let score := (((PolyBound.const 1).add ((PolyBound.const 7).mul pn)).add
    ((PolyBound.const 4).mul pn)).add (PolyBound.const 2)
  let choose := (PolyBound.const 1).add
    (pn.mul ((((fill_poly pn pair).add score).add score).add (PolyBound.const 8)))
  let pass := (((mark.add choose).add ((PolyBound.const 4).mul pn)).add (PolyBound.const 5))
  (pp.add ((fill_poly pn (Color.load_poly pm pq pp)).add (PolyBound.const 3))).add pass

def choice (F : Fields bits m q N W) (b : Bool) : Peel.Actions bits m q N :=
  fun z k u ↦ select (F z k u) k b

def code (V : Programs F) (b : Bool) : Peel.Meter.Software F (choice F b) :=
  fun z k u ↦
    let t := V z k u
    ⟨program t.value k b,t.steps+3⟩

theorem ready {V : Programs F} (b : Bool) (pm : PolyBound m) (pq : PolyBound q)
    (pW : Lottery.Short W) (ok : Greedy.Meter.Ready V) : Peel.Meter.Fast (code V b) := by
  obtain ⟨p,pp,paid⟩ := ok
  intro n pn
  refine ⟨_,(pp.add (PolyBound.const 3)).add (price_poly pm pq pW pn pp),?_⟩
  intro z k hk u
  obtain ⟨build,fee⟩ := paid z k hk u
  have pay := within _ k b (n z) fee
  exact ⟨(Nat.add_le_add_right build 3).trans (Nat.le_add_right _ _),
    fun _ _ l v ↦ (pay.field _ _ l v).trans (Nat.le_add_left _ _),
    fun Y h ↦ (pay.init Y h).trans (Nat.le_add_left _ _),
    fun Y h a ↦ (pay.step Y h a).trans (Nat.le_add_left _ _)⟩

def actions (F : Fields bits m q N W) : Peel.Actions bits m q N :=
  fun z k u ↦ action (F z k u) k

def software (V : Programs F) : Peel.Meter.Software F (actions F) :=
  Blend.Meter.software (code V true) (code V false)

theorem fast {V : Programs F} (pm : PolyBound m) (pq : PolyBound q)
    (pW : Lottery.Short W) (ok : Greedy.Meter.Ready V) : Peel.Meter.Fast (software V) :=
  Blend.Meter.fast (ready true pm pq pW ok) (ready false pm pq pW ok)

end Family

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Meter
