module

public import Proofs.BeeKEM.Security.PhaseLearningPrunePeelFamily
public import Proofs.BeeKEM.Security.PhaseCostPruneAtomic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Meter

open IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Limits Site Buckets)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

open Cost (Tick)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly)
open Learning.Meter (TraceCode)

variable {m q W n k p B : Nat} {F : Feature m q W} {A : Action m}

abbrev Step (n : Nat) := Active n → Tick (Active n)

structure Program (F : Feature m q W) (A : Action m) where
  field : Feature.Program F
  prepare : ∀ n, (Fin n → Trace m) → Tick (Step n)
  correct : ∀ n Y v, ((prepare n Y).value v).value = A n Y v

structure Program.Within (D : Program F A) (n p : Nat) : Prop where
  field : D.field.Within p
  init : ∀ Y, TraceCode.Sized q Y → (D.prepare n Y).steps ≤ p
  step : ∀ Y, TraceCode.Sized q Y → ∀ a, ((D.prepare n Y).value a).steps ≤ p

variable (a : Active n) (f : Step n)

def round (d : Nat) (v : Fin n → Nat) : Tick (Fin n → Nat) :=
  let left := Cost.Path.table fun i ↦ ⟨fresh a v i,5⟩
  let selected := f left.value
  let next := Cost.Path.table fun i ↦
    ⟨if left.value i && selected.value i then d+1 else v i,7⟩
  ⟨next.value,left.steps+selected.steps+next.steps+4⟩

def play : Nat → Tick (Fin n → Nat)
  | 0 => ⟨fun _ ↦ 0,1⟩
  | d+1 =>
    let prev := play d
    let next := round a f d prev.value
    ⟨next.value,prev.steps+next.steps+3⟩

theorem play_value {D : Selector n} (eq : ∀ v, (f v).value = D v) (d : Nat) :
    (play a f d).value = rows a D d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [play,round,table_value,ih,eq,rows]
    rfl

def fee (n p : Nat) := fillBound n 5+p+fillBound n 7+4

theorem round_steps (cheap : ∀ v, (f v).steps ≤ p) (d : Nat) (v : Fin n → Nat) :
    (round a f d v).steps ≤ fee n p := by
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact table_steps fun _ ↦ le_rfl
    exact cheap _
  exact table_steps fun _ ↦ le_rfl

theorem play_steps (cheap : ∀ v, (f v).steps ≤ p) (d : Nat) :
    (play a f d).steps ≤ 1+d*(fee n p+3) := by
  induction d with
  | zero => simp [play]
  | succ d ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add ih (round_steps a f cheap d _)) 3

variable (D : Program F A)

def compile (pos : 0 < B) : BatchFit.Meter.Code (plan F A pos) where
  field := D.field
  label _ n Y :=
    let on := Cost.Path.table fun i ↦ ⟨start Y i,3⟩
    let choose := D.prepare n Y
    let colored := play on.value choose.value B
    ⟨Vector.ofFn fun i ↦ ⟨(colored.value i - 1) % B,Nat.mod_lt _ pos⟩,
      on.steps+choose.steps+colored.steps+9*n+6⟩
  correct _ n Y := by
    simp only [table_value,play_value _ _ (D.correct n Y)]
    rfl

def price (n B p : Nat) :=
  fillBound n 3+p+(1+B*(fee n p+3))+9*n+6+p

theorem compile_within (pos : 0 < B) (k : Nat) (ok : D.Within n p) :
    (compile D pos).Within k n (price n B p) := by
  constructor
  · exact fun i xs h v ↦ (ok.field i xs h v).trans (Nat.le_add_left _ _)
  intro Y short
  apply le_trans _ (Nat.le_add_right _ p)
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add_right _ (9*n)
  exact Nat.add_le_add (Nat.add_le_add (table_steps fun _ ↦ le_rfl) (ok.init Y short))
    (play_steps _ _ (ok.step Y short) B)

theorem price_poly {n B p : Nat → Nat} (pn : PolyBound n) (pb : PolyBound B) (pp : PolyBound p) :
    PolyBound (fun z ↦ price (n z) (B z) (p z)) :=
  let step := ((((fill_poly pn (PolyBound.const 5)).add pp).add
    (fill_poly pn (PolyBound.const 7))).add (PolyBound.const 4)).add (PolyBound.const 3)
  let loop := (PolyBound.const 1).add (pb.mul step)
  (((((fill_poly pn (PolyBound.const 3)).add pp).add loop).add
    ((PolyBound.const 9).mul pn)).add (PolyBound.const 6)).add pp

section Family

variable {bits m q N W B : Nat → Nat} {F : Fields bits m q N W} {C : Actions bits m q N}

abbrev Software (F : Fields bits m q N W) (C : Actions bits m q N) :=
  ∀ z k u, Tick (Program (F z k u) (C z k u))

def Fast (V : Software F C) : Prop :=
  ∀ n, PolyBound n → ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ u,
    (V z k u).steps ≤ p z ∧ (V z k u).value.Within (n z) (p z)

variable (V : Software F C)

def codes (pos : ∀ z, 0 < B z) (d : Nat) : BatchFit.Meter.Codes (plans F C pos d) :=
  fun z k u ↦ ⟨compile (V z k u).value (positive m q W pos d z),(V z k u).steps+1⟩

theorem fast (pos : ∀ z, 0 < B z) (d : Nat) (pm : PolyBound m) (pq : PolyBound q)
    (pB : PolyBound B) (pW : PolyBound W) (ok : Fast V) :
    BatchFit.Meter.Fast (codes V pos d) := by
  intro n pn
  obtain ⟨p,pp,ready⟩ := ok n pn
  let bound := price_poly pn (groups_poly pm pq pB pW d) pp
  refine ⟨_,(pp.add (PolyBound.const 1)).add bound,?_⟩
  intro z k hk u
  obtain ⟨build,fee⟩ := ready z k hk u
  have paid := compile_within (V z k u).value (positive m q W pos d z) k fee
  exact ⟨(Nat.add_le_add_right build 1).trans (Nat.le_add_right _ _),
    fun i xs l v ↦ (paid.field i xs l v).trans (Nat.le_add_left _ _),
    fun Y used ↦ (paid.label Y used).trans (Nat.le_add_left _ _)⟩

def restrict : Software (Cap.fields F) (clipped C) :=
  fun z k u ↦ ⟨(V z (cap (q z+1) k) u).value,(V z (cap (q z+1) k) u).steps+4⟩

theorem restricted (ok : Fast V) : Fast (restrict V) := by
  intro n pn
  obtain ⟨p,pp,ready⟩ := ok n pn
  refine ⟨_,pp.add (PolyBound.const 4),?_⟩
  intro z k hk u
  obtain ⟨build,fee⟩ := ready z (cap (q z+1) k) (cap_pos _ hk) u
  exact ⟨Nat.add_le_add_right build 4,
    fun i xs l v ↦ (fee.field i xs l v).trans (Nat.le_add_right _ _),
    fun Y h ↦ (fee.init Y h).trans (Nat.le_add_right _ _),
    fun Y h a ↦ (fee.step Y h a).trans (Nat.le_add_right _ _)⟩

def directory (pos : ∀ z, 0 < B z) (pm : PolyBound m) (pq : PolyBound q)
    (pB : PolyBound B) (pW : PolyBound W) (ok : Fast V) :
    FixedCoins.Algorithms Unit bits m q N :=
  fun _ d ↦ ⟨_,W,_,codes (restrict V) pos d,groups_poly pm pq pB pW d,pW,
    fast _ pos d pm pq pB pW (restricted V ok)⟩

end Family

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Meter
