module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredPlan
public import Proofs.BeeKEM.Security.PhaseLearningColorCostSheet
public import Proofs.BeeKEM.Security.PhaseCostPruneAtomic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Meter

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open Cost (Tick ViewBound)
open Cost.Path (table_value table_steps)
open Learning.Meter (TraceCode close close_value closeBound close_steps close_poly)
open Select.Meter.Log (extract extract_value extract_steps extractBound extract_poly fillBound fill_poly)
open Lottery.Audit (wallet wallet_steps wallet_value walletBound wallet_poly)

variable {m q B W n k p : Nat} {C : Plan m q B W}

def mark (q k : Nat) (v : Trace m) : Tick (Bool × Trace m) :=
  let need := close q v
  let audit := extract v.log
  let ok := wallet need.value audit.value k
  ⟨(ok.value,if ok.value then v else { v with log := [] }),need.steps+audit.steps+ok.steps+6⟩

theorem mark_value (q k : Nat) (v : Trace m) :
    (mark q k v).value = (possible q k v,clean q k v) := by
  simp only [mark,close_value,extract_value,wallet_value,clean,possible,Common.clear,
    Joint.Meter.Color.least_eq]

def checkCost (m q : Nat) :=
  closeBound m q (q+1)+extractBound (q+1)+walletBound q (q+1)+6

theorem mark_steps (q k : Nat) (v : Trace m) (len : v.log.length ≤ q+1)
    (views : ViewBound v.log (q+1)) : (mark q k v).steps ≤ checkCost m q := by
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add (Nat.add_le_add (close_steps q v len views) (extract_steps len))
  exact wallet_steps _ _ k (by rw [extract_value]; exact Select.Meter.Log.fits len views)

theorem short (k : Nat) {X : Fin n → Trace m} (len : TraceCode.Sized q X) :
    TraceCode.Sized q (clean q k ∘ X) := by
  intro i
  simp only [Function.comp_apply,clean]
  split
  · exact len i
  exact ⟨Nat.zero_le _,fun _ _ h ↦ by cases h⟩

variable (V : BatchFit.Meter.Code C)

def compile : BatchFit.Meter.Code (plan C) where
  field := V.field
  label k t X :=
    let table := Cost.Path.table fun j ↦ mark q k (X j)
    let previous := V.label k t fun j ↦ (table.value j).2
    ⟨Vector.ofFn fun j ↦ if (table.value j).1 then previous.value[j.val].castSucc else Fin.last B,
      table.steps+previous.steps+8*t+5⟩
  correct k t X := by
    simp only [table_value,mark_value,V.correct,Vector.getElem_ofFn]
    rfl

def price (m q n p : Nat) := fillBound n (checkCost m q)+p+8*n+5+p

theorem compile_within (fast : V.Within k n p) :
    (compile V).Within k n (price m q n p) := by
  constructor
  · exact fun j xs len view ↦ (fast.field j xs len view).trans (Nat.le_add_left _ _)
  intro X shortX
  apply le_trans _ (Nat.le_add_right _ p)
  apply Nat.add_le_add_right _ 5
  apply Nat.add_le_add_right _ (8*n)
  apply Nat.add_le_add
  · exact table_steps fun j ↦ mark_steps _ _ _ (shortX j).1 (shortX j).2
  simp only [table_value,mark_value]
  exact fast.label _ (short k shortX)

theorem price_poly {m q n p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pn : PolyBound n) (pp : PolyBound p) :
    PolyBound (fun z ↦ price (m z) (q z) (n z) (p z)) :=
  let count := pq.add (PolyBound.const 1)
  let per := (((close_poly pm pq count).add (extract_poly count)).add
    (wallet_poly pq count)).add (PolyBound.const 6)
  ((((fill_poly pn per).add pp).add ((PolyBound.const 8).mul pn)).add (PolyBound.const 5)).add pp

section Family

variable {bits m q N W B : Nat → Nat} {C : Plans bits m q N B W}
    (V : BatchFit.Meter.Codes C)

def codes : BatchFit.Meter.Codes (plans C) :=
  fun z k u ↦ ⟨compile (V z k u).value,(V z k u).steps+1⟩

theorem fast (pm : PolyBound m) (pq : PolyBound q) (ok : BatchFit.Meter.Fast V) :
    BatchFit.Meter.Fast (codes V) := by
  intro n pn
  obtain ⟨p,pp,ready⟩ := ok n pn
  refine ⟨_,(pp.add (PolyBound.const 1)).add (price_poly pm pq pn pp),?_⟩
  intro z k hk u
  obtain ⟨load,fee⟩ := ready z k hk u
  have paid := compile_within (V z k u).value fee
  exact ⟨(Nat.add_le_add_right load 1).trans (Nat.le_add_right _ _),
    fun i xs l v ↦ (paid.field i xs l v).trans (Nat.le_add_left _ _),
    fun Y len ↦ (paid.label Y len).trans (Nat.le_add_left _ _)⟩

def wrap {ι : Type*} (pm : PolyBound m) (pq : PolyBound q)
    (U : FixedCoins.Algorithms ι bits m q N) : FixedCoins.Algorithms ι bits m q N :=
  fun i d ↦
    let R := U i d
    ⟨_,_,plans R.plan,codes R.run,R.few.add (PolyBound.const 1),R.small,fast R.run pm pq R.fast⟩

end Family

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Meter
