module

public import Proofs.BeeKEM.Security.SelectCostLookup
public import Proofs.BeeKEM.Security.SelectLevelsMachine
public import Proofs.BeeKEM.Security.SelectLevelsGate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter

open Cost (Tick scanBound scan_poly every every_steps)
open Cost.Path (gather gather_steps gather_value)
open Select.Meter (first_value first_steps)

variable {P : Suite} {m q h : Nat} (M : Profile m q) (hh : 0 < h)
    (s : Slot q) (tab : Table P m q h)

def allowed (l : Option Nat) : Address m q h → Bool :=
  match l with
  | none => M.mark
  | some r => M.allow s r

def locate (l : Option Nat) (p : P.PK) : Tick (Option (Index m q h)) :=
  let xs := gather fun i : Index m q h ↦ ⟨i, 1⟩
  let r := Select.Meter.first (fun a ↦ ⟨usable s (allowed M s l) tab p a, 18⟩) xs.value
  ⟨r.value, xs.steps + r.steps + 1⟩

theorem locate_value (l : Option Nat) (p : P.PK) :
    (locate M s tab l p).value = search s (allowed M s l) tab p := by
  simp only [locate, gather_value, first_value]
  rfl

def locateBound (N : Nat) := N * 4 + 1 + scanBound N 18 + 1

theorem locate_steps (l : Option Nat) (p : P.PK) :
    (locate M s tab l p).steps ≤ locateBound (count m q h) := by
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add (gather_steps (p := 1) (fun _ ↦ le_rfl))
  exact first_steps (by rw [gather_value, List.length_ofFn]) (fun _ _ ↦ le_rfl)

theorem locate_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ locateBound (N z)) :=
  (((pn.mul (PolyBound.const 4)).add (PolyBound.const 1)).add
    (scan_poly pn (PolyBound.const 18))).add (PolyBound.const 1)

def routedTo (l : Fin h) (p : P.PK) : Tick (Index m q h) :=
  let a := locate M s tab none p
  let dst : Tick (Index m q h) := match a.value with
    | some i => ⟨i, 1⟩
    | none => if l.val+1 < M.keep s then ⟨code m q h (spare s ⟨0,hh⟩), 4⟩
      else Wide.Meter.find tab s p
  ⟨dst.value, a.steps + dst.steps + 6⟩

theorem routedTo_value (l : Fin h) (p : P.PK) :
    (routedTo M hh s tab l p).value = route M hh s tab l p := by
  simp only [routedTo, locate_value, allowed, route, address]
  cases search s M.mark tab p <;> simp
  split
  · rfl
  · exact Wide.Meter.find_value tab s p

def routeBound (N : Nat) := locateBound N + (7*N+12) + 6

theorem routedTo_steps (l : Fin h) (p : P.PK) :
    (routedTo M hh s tab l p).steps ≤ routeBound (count m q h) := by
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add (locate_steps M s tab none p)
  split
  · change 1 ≤ _
    omega
  · split
    · change 4 ≤ _
      omega
    · exact Wide.Meter.find_steps tab s p

theorem route_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ routeBound (N z)) :=
  ((locate_poly pn).add (((PolyBound.const 7).mul pn).add (PolyBound.const 12))).add
    (PolyBound.const 6)

def inspect (op : Nat) (a : Patch P) : Tick Bool :=
  let r := every a.layers.reverse.zipIdx fun z ↦ every z.1.boxes fun x ↦
    (locate M (Repeated.slot q op) tab (some z.2) x.1).map Option.isSome
  ⟨r.value, r.steps + a.layers.length*4 + 3⟩

theorem inspect_value (op : Nat) (a : Patch P) :
    (inspect M tab op a).value = Gate.inspect (check M tab) op a := by
  rw [Bool.eq_iff_iff]
  simp [inspect, Tick.map, locate_value, Gate.inspect, List.all_eq_true,
    check, allowed]

def inspectBound (q h N : Nat) :=
  scanBound h (scanBound (q+2) (locateBound N+1)) + h*4 + 3

theorem inspect_steps (op : Nat) (a : Patch P) (len : a.layers.length ≤ h)
    (boxes : ∀ v ∈ a.layers, v.boxes.length ≤ q+2) :
    (inspect M tab op a).steps ≤ inspectBound q h (count m q h) := by
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add _ (Nat.mul_le_mul_right 4 len)
  apply every_steps (by simpa using len)
  intro z hz
  have inside := List.mem_reverse.mp <| List.mem_iff_getElem?.mpr
    ⟨z.2, List.mem_zipIdx_iff_getElem?.mp hz⟩
  exact every_steps (boxes z.1 inside) fun _ _ ↦
    Nat.add_le_add_right (locate_steps M (Repeated.slot q op) tab _ _) 1

theorem inspect_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ inspectBound (q z) (h z) (N z)) :=
  ((scan_poly ph (scan_poly (pq.add (PolyBound.const 2))
    ((locate_poly pn).add (PolyBound.const 1)))).add
      (ph.mul (PolyBound.const 4))).add (PolyBound.const 3)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter
