module

public import Proofs.BeeKEM.Security.LotteryCostRule
public import Proofs.BeeKEM.Security.PinsPositions

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open Cost (Tick collect collect_mem collect_length collect_steps scanBound scan_poly ViewBound)
open Cost.Path (table_value table_steps)
open Meter.Log (Tables records extract extract_value extract_steps extractBound extract_poly)
open Neighborhood (Coord value)

variable {m q N : Nat} (i : Slot q) (M : Mask m q) (c : Coord m q)

def flipped : Tick (Mask m q) :=
  let mask := Cover.mask i (Pins.flip (value M) c)
  let names := Cost.Path.table fun x ↦ ⟨mask.initial x, 8⟩
  let rows := Cost.Path.table fun j ↦ ⟨mask.row j, 12⟩
  ⟨⟨names.value, rows.value⟩, names.steps + rows.steps + 2⟩

theorem flipped_value : (flipped i M c).value = Cover.mask i (Pins.flip (value M) c) := by
  simp only [flipped, table_value]

theorem flipped_steps : (flipped i M c).steps ≤ buildBound m q := by
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add
  · exact table_steps fun _ ↦ le_rfl
  · exact table_steps fun _ ↦ le_rfl

def coords (m q : Nat) : List (Coord m q) := List.ofFn finSumFinEquiv.symm

theorem coords_length : (coords m q).length = m+1+(q+1) := List.length_ofFn

theorem coords_mem : c ∈ coords m q := List.mem_ofFn.mpr (finSumFinEquiv.symm.surjective c)

variable (g : DAG) (r : Tables m) (qs : List (Query (User m))) (k : Nat)

def changes : Tick (List (Coord m q)) :=
  collect (fun a ↦
    let mask := flipped i M a
    let pass := walletRule mask.value g r qs k
    ⟨if pass.value then none else some a, mask.steps + pass.steps + 4⟩) (coords m q)

theorem changes_mem : c ∈ (changes i M g (records qs) qs k).value ↔
    (!Scan.walletRule k i (Cover.mask i (Pins.flip (value M) c)) g qs) = true := by
  simp only [changes, collect_mem, coords_mem, true_and, flipped_value,
    walletRule_value _ _ _ k i, Bool.not_eq_true']
  constructor
  · rintro ⟨a, ha⟩
    split at ha
    · contradiction
    · cases ha
      exact Bool.eq_false_iff.mpr ‹_›
  · intro ha
    exact ⟨c, by rw [ha]; rfl⟩

def changesBound (m q N : Nat) :=
  scanBound (m+1+(q+1)) (buildBound m q + ruleBound m q N + 4)

theorem changes_steps (len : qs.length ≤ N) (ok : Meter.Log.Fits r N) :
    (changes i M g r qs k).steps ≤ changesBound m q N :=
  collect_steps coords_length.le fun a _ ↦ Nat.add_le_add_right
    (Nat.add_le_add (flipped_steps i M a) (walletRule_steps _ g r qs k len ok)) 4

variable (t : Transcript (User m))

def pins : Tick (List (Coord m q)) :=
  let log := extract t.log
  let mask := closure t.dag log.value t.log i
  let out := changes i mask.value t.dag log.value t.log k
  ⟨out.value, log.steps + mask.steps + out.steps + 5*(m+1+(q+1)) + 3⟩

theorem pins_value : (pins i k t).value.toFinset = Pins.positions k i t := by
  ext a
  simp only [pins, extract_value, closure_value, List.mem_toFinset, changes_mem,
    Pins.positions, Finset.mem_filter, Finset.mem_univ, true_and]

def pinsBound (m q : Nat) := extractBound (q+1) + closureBound m q (q+1) +
  changesBound m q (q+1) + 5*(m+1+(q+1)) + 3

theorem pins_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (pins i k t).steps ≤ pinsBound m q := by
  have ok : Meter.Log.Fits (extract t.log).value (q+1) := by
    rw [extract_value]
    exact Meter.Log.fits len views
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add_right _ (5*(m+1+(q+1)))
  exact Nat.add_le_add (Nat.add_le_add (extract_steps len) (closure_steps t.dag _ t.log i len ok))
    (changes_steps i _ t.dag _ t.log k len ok)

theorem pins_length : (pins i k t).value.length ≤ m+1+(q+1) :=
  (collect_length _ _).trans coords_length.le

def pinScanner (m q k : Nat) : Scanner (Pins.positions k (m := m) (q := q)) where
  list j tr := pins j k tr
  correct j tr := pins_value j k tr

theorem pin_steps : (pinScanner m q k).Within (pinsBound m q) := by
  intro a tr len views
  refine ⟨pins_steps a k tr len views, (pins_length a k tr).trans ?_⟩
  unfold pinsBound
  omega

theorem pins_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ pinsBound (m z) (q z)) :=
  let one := PolyBound.const 1
  let n := pq.add one
  let w := (pm.add one).add n
  let scan := scan_poly w (((build_poly pm pq).add (rule_poly pm pq n)).add (PolyBound.const 4))
  ((((extract_poly n).add (closure_poly pm pq n)).add scan).add ((PolyBound.const 5).mul w)).add
    (PolyBound.const 3)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit
