module

public import Proofs.BeeKEM.Security.SelectProject

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (M : Mask m q)

def bulk (fill : P.SK) (x : Draw P m q h) (start : Nat) (s : Slot q) : Fin h → Version P :=
  emit fill (root x s) (allKeys (table x)) (cells (table x) x s)
    (if s.val < start ∧ M.row s = true then h else 0)

def rest (fill : P.SK) (i : Slot q) (tab : Table P m q h) (side : Draw P m q h)
    (s : Slot q) : Fin h → Version P :=
  emit fill (root side s) (allKeys tab) (cells tab side s)
    (if s < i ∧ M.row s = true then h else 0)

def packet (hh : 0 < h) (tab : Table P m q h) (s : Slot q)
    (vs : Fin h → Version P) (u : User m) (t : Tree (User m) P) : Patch P :=
  ⟨tab (focus s ⟨0, hh⟩), (List.ofFn fun l : Fin h ↦
    project M hh s tab (targets tab s u t l) (vs l)).reverse⟩

def machine (hh : 0 < h) (tab : Table P m q h) (rows : Slot q → Fin h → Version P) :
    Public.Inputs (User m) P where
  initial a := tab (init a)
  patch u op t :=
    let s := Repeated.slot q op
    packet M hh tab s (rows s) u t
  compromise _ _ := []

def stage (hh : 0 < h) (fill : P.SK) (x : Draw P m q h) (start : Nat) :
    Public.Inputs (User m) P :=
  machine M hh (table x) (bulk M fill x start)

def render (hh : 0 < h) (fill : P.SK) (i : Slot q) (pool : Index m q h → P.PK)
    (side : Draw P m q h) (vs : Fin h → Version P) : Public.Inputs (User m) P :=
  let tab := rebuild M i side pool vs
  machine M hh tab fun s ↦ if s = i then vs else rest M fill i tab side s

variable (hh : 0 < h) (K : Keys P) (fill : P.SK) (i : Slot q) (x : Sample P n m q h)
    (start cut : Nat)

theorem rest_eq {s : Slot q} (ne : s ≠ i) (range : i.val ≤ start ∧ start ≤ i.val + 1) :
    rest M fill i (table (world M K i x)) x.1.1.2.1.1 s = bulk M fill (world M K i x) start s := by
  have same : s.val < start ↔ s < i := by
    have neq : s.val ≠ i.val := fun h ↦ ne (Fin.ext h)
    change s.val < start ↔ s.val < i.val
    omega
  simp only [rest, bulk, root, row_else M K i x ne, same]
  split
  · apply emit_filled
    · exact fun _ ↦ rfl
    · intro l
      simp only [cells, row_else M K i x ne]
  · rename_i ge
    have eq : cells (table (world M K i x)) x.1.1.2.1.1 s =
        cells (table (world M K i x)) (world M K i x) s := by
      funext l
      simp only [cells, row_else M K i x ne, name_keep M K i x ge ne]
    rw [eq]

theorem packet_eq (active : M.row i = true) (now : cut = if i.val < start then h else 0)
    (u : User m) (t : Tree (User m) P) :
    let tab := table (world M K i x)
    packet M hh tab i (given fill x cut) u t =
      packet M hh tab i (bulk M fill (world M K i x) start i) u t := by
  intro tab
  simp only [packet]
  congr 3
  funext l
  unfold project
  congr 1
  simp only [bulk, cells_now M K i x active, root, row_now, given, now, active, eq_self, and_true]
  apply extract_congr
  intro r mem
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
  have both := routed M hh i tab active p
  unfold allKeys
  change x.2 _ = table (world M K i x) _
  rw [name_old M K i x both.1 both.2, Equiv.apply_symm_apply]

theorem render_eq (active : M.row i = true) (when : i.val ≤ start ∧ start ≤ i.val + 1)
    (now : cut = if i.val < start then h else 0) :
    render M hh fill i x.2 x.1.1.2.1.1 (given fill x cut) =
      stage M hh fill (world M K i x) start := by
  simp only [render, rebuild_eq M K i x, stage, machine]
  congr 1
  funext u op t
  generalize Repeated.slot q op = s
  split
  · rename_i eq
    subst s
    exact packet_eq M hh K fill i x start cut active now u t
  · rename_i ne
    rw [rest_eq M K fill i x start ne when]

end Proofs.BeeKEM.Security.Live.Wide.Select
