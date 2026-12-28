module

public import Proofs.BeeKEM.Security.SelectCostLookup
public import Proofs.BeeKEM.Security.SelectPlan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter

open Cost (Tick scanBound scan_poly collect collect_steps collect_value every every_steps)
open Wide.Meter (targets_length)

variable {α β : Type} {P : Suite} {m q h : Nat}

def relabel : List α → List (α × β) → Tick (List (α × β))
  | [], _ => ⟨[], 1⟩
  | _ :: _, [] => ⟨[], 1⟩
  | p :: ps, b :: bs =>
    let r := relabel ps bs
    ⟨(p, b.2) :: r.value, r.steps + 4⟩

theorem relabel_value (ps : List α) (bs : List (α × β)) :
    (relabel ps bs).value = ps.zip (bs.map Prod.snd) := by
  induction ps generalizing bs with
  | nil => simp [relabel]
  | cons _ _ ih => cases bs <;> simp [relabel, ih]

theorem relabel_steps (ps : List α) (bs : List (α × β)) :
    (relabel ps bs).steps ≤ ps.length * 4 + 1 := by
  induction ps generalizing bs with
  | nil => simp [relabel]
  | cons _ _ ih =>
    cases bs with
    | nil => simp [relabel]
    | cons _ bs =>
      have := ih bs
      simp only [relabel, List.length_cons]
      omega

variable (M : Mask m q) (hh : 0 < h) (tab : Table P m q h) (s : Slot q)
    (u : User m) (t : Tree (User m) P)

def addresses (xs : List P.PK) : Tick (List (Index m q h)) :=
  collect (fun p ↦ (routedTo M hh s tab p).map some) xs

theorem addresses_value (xs : List P.PK) :
    (addresses M hh tab s xs).value = xs.map (route M hh s tab) := by
  simp [addresses, collect_value, Tick.map, routedTo_value]

theorem addresses_steps {xs : List P.PK} (len : xs.length ≤ q+2) :
    (addresses M hh tab s xs).steps ≤ scanBound (q+2) (locateBound (count m q h)+5) :=
  collect_steps len fun _ _ ↦ Nat.add_le_add_right (routedTo_steps M hh s tab _) 1

def layer (l : Fin h) (v : Version P) : Tick (Version P) :=
  let ps := targets tab s u t l
  let a := addresses M hh tab s ps
  let z := Cost.Pool.restrict a.value v
  let r := relabel ps z.value.boxes
  ⟨{ z.value with boxes := r.value }, a.steps + z.steps + r.steps + 6⟩

theorem layer_value (l : Fin h) (v : Version P) :
    (layer M hh tab s u t l v).value = project M hh s tab (targets tab s u t l) v := by
  simp only [layer, addresses_value, Cost.Pool.restrict_value, relabel_value, project, label]

def layerBound (q N : Nat) :=
  scanBound (q+2) (locateBound N+5) + (scanBound (q+2) (2*N) + 2) + ((q+2)*4+1) + 6

theorem layer_steps (ok : Fits t (q+1)) (l : Fin h) (v : Version P) :
    (layer M hh tab s u t l v).steps ≤ layerBound q (count m q h) := by
  have len := targets_length ok tab s u l
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add
  · exact Nat.add_le_add (addresses_steps M hh tab s len) (Cost.Pool.restrict_steps
      ((Cost.collect_length _ _).trans len) _)
  · exact (relabel_steps _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_right 4 len) 1)

def build (vs : Fin h → Version P) : Tick (Patch P) :=
  let a := Cost.Path.gather (fun l ↦ layer M hh tab s u t l (vs l))
  ⟨⟨tab (focus s ⟨0, hh⟩), a.value.reverse⟩, a.steps + h + 4⟩

theorem build_value (vs : Fin h → Version P) :
    (build M hh tab s u t vs).value = packet M hh tab s vs u t := by
  simp only [build, Cost.Path.gather_value, layer_value, packet]

def buildBound (q h N : Nat) := h * (layerBound q N + 3) + 1 + h + 4

theorem build_steps (ok : Fits t (q+1)) (vs : Fin h → Version P) :
    (build M hh tab s u t vs).steps ≤ buildBound q h (count m q h) :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (Cost.Path.gather_steps (fun l ↦ layer_steps M hh tab s u t ok l (vs l))) h) 4

theorem build_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ buildBound (q z) (h z) (N z)) :=
  let length := pq.add (PolyBound.const 2)
  let addr := scan_poly length ((locate_poly pn).add (PolyBound.const 5))
  let box := (scan_poly length ((PolyBound.const 2).mul pn)).add (PolyBound.const 2)
  let labels := (length.mul (PolyBound.const 4)).add (PolyBound.const 1)
  let each := ((addr.add box).add labels).add (PolyBound.const 6)
  (((ph.mul (each.add (PolyBound.const 3))).add (PolyBound.const 1)).add ph).add
    (PolyBound.const 4)

def inspect (op : Nat) (a : Patch P) : Tick Bool :=
  every a.layers fun v ↦ every v.boxes fun x ↦
    (locate M (Repeated.slot q op) tab x.1).map Option.isSome

theorem inspect_value (op : Nat) (a : Patch P) :
    (inspect M tab op a).value = Gate.inspect (check M tab) op a := by
  rw [Bool.eq_iff_iff, Gate.inspect_iff]
  simp [inspect, Tick.map, locate_value, Gate.Pass, List.mem_map, check, eligible]

def inspectBound (q h N : Nat) :=
  scanBound h (scanBound (q+2) (locateBound N+1))

theorem inspect_steps (op : Nat) (a : Patch P) (len : a.layers.length ≤ h)
    (boxes : ∀ v ∈ a.layers, v.boxes.length ≤ q+2) :
    (inspect M tab op a).steps ≤ inspectBound q h (count m q h) :=
  every_steps len fun v hv ↦ every_steps (boxes v hv) fun _ _ ↦
    Nat.add_le_add_right (locate_steps M (Repeated.slot q op) tab _) 1

theorem inspect_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ inspectBound (q z) (h z) (N z)) :=
  scan_poly ph (scan_poly (pq.add (PolyBound.const 2))
    ((locate_poly pn).add (PolyBound.const 1)))

theorem box_limit (ok : Fits t (q+1)) (vs : Fin h → Version P) (d : Nat)
    (v : Version P) (mem : v ∈ ((packet M hh tab s vs u t).layers.reverse.take d).reverse) :
    v.boxes.length ≤ q+2 := by
  rw [packet, List.mem_reverse, List.reverse_reverse] at mem
  obtain ⟨l, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take mem)
  simp only [project, label, List.length_zip]
  exact (min_le_left _ _).trans (targets_length ok tab s u l)

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter
