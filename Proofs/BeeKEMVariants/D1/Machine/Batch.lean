module

public import Proofs.BeeKEMVariants.D1.Stage.Message
public import Proofs.BeeKEMVariants.D1.Simulation.SensorTable
public import Proofs.BeeKEMVariants.D1.Machine.PortBound

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Batch
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret (Bits)
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open BeeKEMVariants.Dynamic.Embedding
open Birth (Addr slot)

variable {Q M B : ℕ} {X : Type} {e : X ↪ Word}

abbrev Info := List (Bool × Sensor.Link × Sensor.Link)
def slotEncoding := encProd encBool Sensor.edgeEncoding
def infoEncoding := encList slotEncoding

def info (c : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M) : Info :=
  List.ofFn fun o : Fin (M+1) ↦
    (c.active q u o.val,Loop.link (Stage.linkAt c q u o false),
      Loop.link (Stage.linkAt c q u o true))

def make (M : ℕ) (active : ℕ → Bool) (links : ℕ → Bool → Sensor.Link) : Info :=
  (List.range (M+1)).map fun o ↦ (active o,links o false,links o true)

theorem make_eq {c : Stage.Index Q M} {q : Fin Q} {u : Stage.Command M}
    {active : ℕ → Bool} {links : ℕ → Bool → Sensor.Link}
    (ha : ∀ o : Fin (M+1), active o.val = c.active q u o.val)
    (hl : ∀ o : Fin (M+1), ∀ r, links o.val r = Loop.link (Stage.linkAt c q u o r)) :
    make M active links = info c q u := by
  unfold make info
  apply List.ext_getElem
  · simp
  intro i _ h
  let o : Fin (M+1) := ⟨i,by simpa using h⟩
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact congrArg₂ Prod.mk (ha o) (congrArg₂ Prod.mk (hl o false) (hl o true))

theorem make_time {m : X → ℕ} {active : X → ℕ → Bool} {links : X → ℕ → Bool → Sensor.Link}
    (hM : ComputableInPolyTime m e encUnary)
    (ha : ComputableInPolyTime (fun p : X × ℕ ↦ active p.1 p.2) (encProd e encUnary) encBool)
    (hl : ∀ r, ComputableInPolyTime (fun p : X × ℕ ↦ links p.1 p.2 r)
      (encProd e encUnary) Sensor.linkEncoding) :
    ComputableInPolyTime (fun x ↦ make (m x) (active x) (links x)) e infoEncoding :=
  mapWith (ha.prod ((hl false).prod (hl true))) id' (unary_range' (unary_add' hM (.const 1)))

def edges (data : Info) : Sensor.Edges := data.map Prod.snd

theorem edges_time {data : X → Info} (hd : ComputableInPolyTime data e infoEncoding) :
    ComputableInPolyTime (fun x ↦ edges (data x)) e Sensor.edgesEncoding :=
  (ComputableInPolyTime.snd encBool Sensor.edgeEncoding).map.comp hd

theorem info_size (c : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M) :
    (info c q u).length = M+1 := List.length_ofFn

theorem edges_size (c : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M) :
    (edges (info c q u)).length = M+1 := by rw [edges,List.length_map,info_size]

theorem info_get (c : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M)
    (o : Fin (M+1)) (fallback : Bool × Sensor.Link × Sensor.Link) :
    (info c q u).getD o.val fallback =
      (c.active q u o.val,Loop.link (Stage.linkAt c q u o false),
        Loop.link (Stage.linkAt c q u o true)) := by
  unfold info
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact o.isLt),List.getElem_ofFn]

section Sensors
variable {K S W A : Type} (tr : Stage.Trace Q M K S W A)

def row (q : Fin Q) := edges (info (tr.idx q) q (tr.cmd q))

theorem row_eq (q : Fin Q) :
    row tr q = List.ofFn fun o : Fin (M+1) ↦
      (Loop.link (tr.graph.edge false (slot q o) tr.lane),
       Loop.link (tr.graph.edge true (slot q o) tr.lane)) := by
  simp only [row,edges,info,List.map_ofFn,Function.comp_def,tr.edge_eq]

theorem edges_eq :
    (List.ofFn (row tr)).flatten = Sensor.edges tr.graph tr.lane := by
  rw [Sensor.edges,List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext q
  rw [row_eq]
  apply congrArg List.ofFn
  funext o
  have eq : slot q o = (⟨q.val * (M+1) + o.val,by
        rw [← Birth.slot_val]
        exact (slot q o).isLt⟩ : Addr Q M) := Fin.ext (Birth.slot_val q o)
  rw [eq]

end Sensors

end BeeKEMVariants.Dynamic.D1Batch
