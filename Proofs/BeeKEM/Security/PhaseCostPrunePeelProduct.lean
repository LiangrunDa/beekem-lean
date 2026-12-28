module

public import Proofs.BeeKEM.Security.PhaseLearningPrunePeelProduct
public import Proofs.BeeKEM.Security.PhaseCostPrunePeel

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Meter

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

variable {m q n d s B W p : Nat}

def width (n d s : Nat) := n+(d+1)*s+1

def op (n d s : Nat) := 16*(width n d s*width n d s) + 18

variable (w : Odds d) (R : Panel n d) (xs : List (Fin d)) (a : Active n)

theorem numbers (bound : ∀ i, total w i ≤ 2^s) (len : xs.length ≤ d) (G : Gate d) :
    product w G xs < 2^width n d s ∧ mass w R xs a < 2^width n d s := by
  have step : s*xs.length ≤ (d+1)*s := by
    rw [Nat.mul_comm s]
    exact Nat.mul_le_mul_right _ (len.trans (Nat.le_succ _))
  unfold width
  constructor
  · exact lt_of_le_of_lt ((product_le w xs G).trans (denom_le w xs bound))
      (Nat.pow_lt_pow_right (by decide) (by omega))
  exact (mass_bound w R xs a bound).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

variable (s : Nat)

def vote : Tick Nat :=
  let prices := Cost.Path.table fun i ↦
    let value := (xs.map (fun c ↦ goodBit w (R i) c)).prod
    ⟨bit (a i) * value,(xs.length+1)*op n d s⟩
  ⟨(List.ofFn prices.value).sum,prices.steps+n*op n d s+5⟩

theorem vote_value : (vote w R xs a s).value = mass w R xs a := by
  simp only [vote,table_value,List.sum_ofFn]
  rfl

def voteCost (n d s : Nat) :=
  fillBound n ((d+1)*op n d s) + n*op n d s + 5

theorem vote_steps (len : xs.length ≤ d) : (vote w R xs a s).steps ≤ voteCost n d s := by
  apply Nat.add_le_add_right _ 5
  apply Nat.add_le_add_right _ (n*op n d s)
  apply table_steps
  exact fun _ ↦ Nat.mul_le_mul_right _ (Nat.succ_le_succ len)

def turn (c : Fin d) : Tick (Active n) :=
  let lo := Cost.Path.table fun i ↦ ⟨restrict R c a false i,5⟩
  let hi := Cost.Path.table fun i ↦ ⟨restrict R c a true i,5⟩
  let l := vote w R xs lo.value s
  let r := vote w R xs hi.value s
  ⟨if l.value ≤ r.value then hi.value else lo.value,
    lo.steps+hi.steps+l.steps+r.steps+op n d s+5⟩

theorem turn_value (c : Fin d) : (turn w R xs a s c).value = step w R c xs a := by
  simp only [turn,table_value,vote_value,step,side]
  by_cases le : mass w R xs (restrict R c a false) ≤ mass w R xs (restrict R c a true)
  · rw [decide_eq_true le]
    exact ite_eq_left le
  rw [decide_eq_false le]
  exact ite_eq_right le

def turnCost (n d s : Nat) :=
  fillBound n 5+fillBound n 5+voteCost n d s+voteCost n d s+op n d s+5

theorem turn_steps (c : Fin d) (len : xs.length ≤ d) :
    (turn w R xs a s c).steps ≤ turnCost n d s := by
  apply Nat.add_le_add_right _ 5
  apply Nat.add_le_add_right _ (op n d s)
  apply Nat.add_le_add _ (vote_steps _ _ _ _ _ len)
  apply Nat.add_le_add _ (vote_steps _ _ _ _ _ len)
  exact Nat.add_le_add (table_steps fun _ ↦ le_rfl) (table_steps fun _ ↦ le_rfl)

def walk : List (Fin d) → Active n → Tick (Active n)
  | [], v => ⟨v,1⟩
  | c::ys, v =>
    let run := turn w R ys v s c
    let rest := walk ys run.value
    ⟨rest.value,rest.steps+run.steps+3⟩

theorem walk_value : (walk w R s xs a).value = play w R xs a := by
  induction xs generalizing a with
  | nil => rfl
  | cons c ys ih => simp only [walk,ih,turn_value,play]

theorem walk_steps (len : xs.length ≤ d) :
    (walk w R s xs a).steps ≤ 1+xs.length*(turnCost n d s+3) := by
  induction xs generalizing a with
  | nil => simp [walk]
  | cons c ys ih =>
    have short := (Nat.le_succ _).trans len
    rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add (ih _ short) (turn_steps w R ys a s c short)) 3

def roundCost (n d s : Nat) := 1+d*(turnCost n d s+3)+4*d+2

def round : Tick (Active n) :=
  let result := walk w R s (List.finRange d) a
  ⟨result.value,result.steps+4*d+2⟩

theorem round_value : (round w R a s).value = play w R (List.finRange d) a :=
  walk_value ..

theorem round_steps : (round w R a s).steps ≤ roundCost n d s := by
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add_right _ (4*d)
  simpa only [List.length_finRange] using
    walk_steps w R (List.finRange d) a s (by simp)

theorem round_poly {n d s : Nat → Nat} (pn : PolyBound n) (pd : PolyBound d) (ps : PolyBound s) :
    PolyBound (fun z ↦ roundCost (n z) (d z) (s z)) :=
  let digit := (pn.add ((pd.add (PolyBound.const 1)).mul ps)).add (PolyBound.const 1)
  let opTime := ((PolyBound.const 16).mul (digit.mul digit)).add (PolyBound.const 18)
  let price := ((fill_poly pn ((pd.add (PolyBound.const 1)).mul opTime)).add
    (pn.mul opTime)).add (PolyBound.const 5)
  let table := fill_poly pn (PolyBound.const 5)
  let step := ((((table.add table).add price).add price).add opTime).add (PolyBound.const 5)
  (((PolyBound.const 1).add (pd.mul (step.add (PolyBound.const 3)))).add
    ((PolyBound.const 4).mul pd)).add (PolyBound.const 2)

structure Source (F : Feature m q W) (w : Odds d) (s : Nat) (f : Rules m d) where
  field : Feature.Program F
  weight : Fin d → Bool → Tick Nat
  weight_value : ∀ i b, (weight i b).value = w.weight i b
  bound : ∀ i, total w i ≤ 2^s
  build : Trace m → Tick (Fin d → Bool → Tick Bool)
  gate : ∀ x i b, ((build x).value i b).value = f x i b

variable {w : Odds d} {s : Nat} {F : Feature m q W} {f : Rules m d}

structure Source.Within (D : Source F w s f) (p : Nat) : Prop where
  field : D.field.Within p
  weight : ∀ i b, (D.weight i b).steps ≤ p
  build : ∀ x : Trace m, x.log.length ≤ q+1 → Cost.ViewBound x.log (q+1) →
    (D.build x).steps ≤ p ∧ ∀ i b, ((D.build x).value i b).steps ≤ p

variable (D : Source F w s f)

def store {α : Type} (read : Fin d → Bool → Tick α) : Tick (Fin d → Bool → α) :=
  let cache := Cost.Path.table fun i ↦ Cost.Path.table fun j : Fin 2 ↦ read i (finTwoEquiv j)
  ⟨fun i b ↦ cache.value i (finTwoEquiv.symm b),cache.steps+3⟩

theorem store_value {α : Type} (read : Fin d → Bool → Tick α) (i : Fin d) (b : Bool) :
    (store read).value i b = (read i b).value := by
  simp only [store,table_value,Equiv.apply_symm_apply]

def storeCost (d p : Nat) := fillBound d (fillBound 2 p)+3

theorem store_steps {α : Type} {read : Fin d → Bool → Tick α}
    (fee : ∀ i b, (read i b).steps ≤ p) : (store read).steps ≤ storeCost d p :=
  Nat.add_le_add_right (table_steps fun i ↦ table_steps fun j ↦ fee i (finTwoEquiv j)) 3

def loaded : Tick (Odds d) :=
  let bank := store D.weight
  ⟨⟨bank.value,fun i ↦ by
    simp only [bank,store_value,D.weight_value]
    exact w.positive i⟩,bank.steps⟩

theorem loaded_eq : (loaded D).value = w := by
  have same : (store D.weight).value = w.weight :=
    funext fun i ↦ funext fun b ↦ (store_value _ i b).trans (D.weight_value i b)
  exact (show ∀ a b : Odds d, a.weight = b.weight → a = b by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ eq
    change x = y at eq
    cases eq
    rfl) _ _ same

def row (x : Trace m) : Tick (Gate d) :=
  let e := D.build x
  let out := store e.value
  ⟨out.value,e.steps+out.steps+2⟩

theorem row_eq (x : Trace m) : (row D x).value = f x :=
  funext fun i ↦ funext fun b ↦ (store_value _ i b).trans (D.gate x i b)

def setup (Y : Fin n → Trace m) : Tick (Peel.Meter.Step n) :=
  let bank := Cost.Path.table fun i ↦ row D (Y i)
  let prize := loaded D
  ⟨fun v ↦ round prize.value bank.value v s,prize.steps+bank.steps+4⟩

def program : Peel.Meter.Program F (action w f) where
  field := D.field
  prepare _ Y := setup D Y
  correct n Y v := by
    simp only [setup,round_value,table_value,row_eq,loaded_eq]
    rfl

def cost (n d s p : Nat) :=
  storeCost d p + fillBound n (p+storeCost d p+2)+4 + roundCost n d s + p

theorem within (fast : D.Within p) (n : Nat) : (program D).Within n (cost n d s p) := by
  constructor
  · exact fun i xs h v ↦ (fast.field i xs h v).trans (Nat.le_add_left _ _)
  · intro Y short
    apply le_trans _ (Nat.le_add_right _ p)
    apply le_trans _ (Nat.le_add_right _ (roundCost n d s))
    apply Nat.add_le_add_right _ 4
    apply Nat.add_le_add (store_steps fast.weight)
    apply table_steps
    intro i
    obtain ⟨mk,run⟩ := fast.build (Y i) (short i).1 (short i).2
    exact Nat.add_le_add_right (Nat.add_le_add mk (store_steps run)) 2
  intro Y _ v
  exact (round_steps ..).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem arithmetic (Y : Fin n → Trace m) (G : Gate d) (v : Active n)
    (short : xs.length ≤ d) :
    product (loaded D).value G xs < 2^width n d s ∧
      mass (loaded D).value (f ∘ Y) xs v < 2^width n d s := by
  rw [loaded_eq]
  exact numbers _ _ _ _ D.bound short G

theorem cost_poly {n d s p : Nat → Nat} (pn : PolyBound n) (pd : PolyBound d) (ps : PolyBound s)
    (pp : PolyBound p) : PolyBound (fun z ↦ cost (n z) (d z) (s z) (p z)) :=
  let slot := (fill_poly pd (fill_poly (PolyBound.const 2) pp)).add (PolyBound.const 3)
  let row := (pp.add slot).add (PolyBound.const 2)
  (((slot.add (fill_poly pn row)).add (PolyBound.const 4)).add (round_poly pn pd ps)).add pp

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Meter
