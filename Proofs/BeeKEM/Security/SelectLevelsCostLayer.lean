module

public import Proofs.BeeKEM.Security.SelectLevelsCostLookup

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter

open Cost (Tick scanBound scan_poly collect collect_steps collect_value)
open Wide.Meter (targets_length)

variable {P : Suite} {m q h : Nat} (M : Profile m q) (hh : 0 < h) (tab : Table P m q h)
    (side : Draw P m q h) (s : Slot q) (u : User m) (t : Tree (User m) P)

def box (l : Fin h) (v : Version P) (p : P.PK) : Tick (Option (P.PK × P.CT)) :=
  let dst := routedTo M hh s tab l p
  if l.val < M.keep s ∧ M.mark ((code m q h).symm dst.value) = false then
    ⟨some (p, localBox tab side s l dst.value), dst.steps + 24⟩
  else
    let hit := Cost.Pool.lookup dst.value.val v.boxes
    ⟨hit.value.map (fun b ↦ (p,b.2)), dst.steps + hit.steps + 10⟩

theorem box_value (l : Fin h) (v : Version P) (p : P.PK) :
    (box M hh tab side s l v p).value = projectBox M hh s tab side l v p := by
  simp only [box, routedTo_value, Cost.Pool.lookup_value, projectBox]
  split <;> rfl

def boxBound (N : Nat) := routeBound N + 2*N + 24

theorem box_steps (l : Fin h) (v : Version P) (p : P.PK) :
    (box M hh tab side s l v p).steps ≤ boxBound (count m q h) := by
  have a := routedTo_steps M hh s tab l p
  have b := (Cost.Pool.lookup_steps (routedTo M hh s tab l p).value.val v.boxes).trans
    (Nat.mul_le_mul_left 2 (routedTo M hh s tab l p).value.isLt)
  simp only [box, boxBound]
  split <;> dsimp only <;> omega

def layer (l : Fin h) (v : Version P) : Tick (Version P) :=
  let ps := targets tab s u t l
  let a := collect (box M hh tab side s l v) ps
  ⟨{v with boxes := a.value}, a.steps + 6⟩

theorem layer_value (l : Fin h) (v : Version P) :
    (layer M hh tab side s u t l v).value =
      project M hh s tab side l (targets tab s u t l) v := by
  simp only [layer, collect_value, box_value, project]

def layerBound (q N : Nat) := scanBound (q+2) (boxBound N) + 6

theorem layer_steps (ok : Fits t (q+1)) (l : Fin h) (v : Version P) :
    (layer M hh tab side s u t l v).steps ≤ layerBound q (count m q h) :=
  Nat.add_le_add_right (collect_steps (targets_length ok tab s u l)
    fun p _ ↦ box_steps M hh tab side s l v p) 6

def build (vs : Fin h → Version P) : Tick (Patch P) :=
  let a := Cost.Path.gather (fun l ↦ layer M hh tab side s u t l (vs l))
  ⟨⟨tab (focus s ⟨0, hh⟩), a.value.reverse⟩, a.steps + h + 4⟩

theorem build_value (vs : Fin h → Version P) :
    (build M hh tab side s u t vs).value = packet M hh tab side s vs u t := by
  simp only [build, Cost.Path.gather_value, layer_value, packet]

def buildBound (q h N : Nat) := h * (layerBound q N + 3) + 1 + h + 4

theorem build_steps (ok : Fits t (q+1)) (vs : Fin h → Version P) :
    (build M hh tab side s u t vs).steps ≤ buildBound q h (count m q h) :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (Cost.Path.gather_steps (fun l ↦ layer_steps M hh tab side s u t ok l (vs l))) h) 4

theorem build_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ buildBound (q z) (h z) (N z)) :=
  let length := pq.add (PolyBound.const 2)
  let price := ((route_poly pn).add ((PolyBound.const 2).mul pn)).add (PolyBound.const 24)
  let each := (scan_poly length price).add (PolyBound.const 6)
  (((ph.mul (each.add (PolyBound.const 3))).add (PolyBound.const 1)).add ph).add
    (PolyBound.const 4)

theorem box_limit (ok : Fits t (q+1)) (vs : Fin h → Version P) (d : Nat)
    (v : Version P) (mem : v ∈ ((packet M hh tab side s vs u t).layers.reverse.take d).reverse) :
    v.boxes.length ≤ q+2 := by
  rw [packet, List.mem_reverse, List.reverse_reverse] at mem
  obtain ⟨l, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take mem)
  exact (List.length_filterMap_le _ _).trans (targets_length ok tab s u l)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter
