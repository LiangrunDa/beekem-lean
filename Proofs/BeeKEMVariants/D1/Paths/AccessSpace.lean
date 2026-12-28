module

public import Proofs.BeeKEMVariants.D1.Paths.AccessPrefix

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M n k : ℕ} {α β γ A : Type} {e : ℕ → Fin Q}
    {order : Fin Q → List ℕ} {x : Fin M}

def Device.indexCells (u : Device Q M α β γ) :=
  u.names.index.size + u.records.entries.size + u.records.packets.nodes.size +
    u.records.packets.tops.size + u.privateKeys.tags.size

def indexSpace (Q M : ℕ) := M*(Q+2) + Q + Q*(M+1) + (Q+1) + Q

structure Space (u : Device Q M α β γ) (k rotations : ℕ) : Prop where
  names : u.names.index.size = M*(Q+2)
  headers : u.records.entries.size = Q
  parents : u.records.packets.nodes.size = Q*(M+1)
  sessions : u.records.packets.tops.size = Q+1
  tags : u.privateKeys.tags.size = Q
  total : u.indexCells = indexSpace Q M
  width : u.privateKeys.ring.head.width (min k Q) = min rotations k
  cells : ∀ j, (u.privateKeys.ring.cells j).isSome ↔ j < min rotations k

noncomputable section

variable (tr : Stage.Trace Q M α β γ A)

def localDevice (e : ℕ → Fin Q) (x : Fin M) (order : Fin Q → List ℕ) (n k : ℕ) :
    Device Q M α β γ :=
  ⟨directory tr e order n, station tr e x order n, account tr e (min k Q) x n⟩

theorem device_space (le : n ≤ Q) (sched : Schedule tr x order n)
    (pos : 0 < Q) (k : ℕ) :
    let id := allocation tr x order n pos
    Space (localDevice tr id x order n k) k (D1Ring.personal tr n x).card := by
  intro id
  have unique := distinct le sched pos
  have stored := running le unique (allocation_zero tr x order n pos) sched
  have name := (indexed id le sched).size
  have matchKeys := steady tr (min k Q) x n le unique
  have valid := strip_valid (D1Ring.stream_ok tr (min k Q) le x).valid
  have width := D1Ring.stream_width tr (min k Q) le x
  have count := D1Ring.stream_history tr le x
  have width' : (strip (D1Ring.stream tr (min k Q) x n).ring).head.width (min k Q) =
      min (D1Ring.personal tr n x).card k := by
    rw [strip]
    dsimp only
    omega
  obtain ⟨nodes,tops⟩ := stored.valid
  refine ⟨name,stored.headers,nodes,tops,matchKeys.size,?_,?_,?_⟩
  · dsimp only [Device.indexCells,localDevice,indexSpace]
    rw [name,stored.headers,nodes,tops,matchKeys.size]
  · dsimp only [localDevice]
    rw [matchKeys.cells]
    exact width'
  intro j
  dsimp only [localDevice]
  rw [matchKeys.cells,← width']
  constructor
  · intro yes
    by_contra! no
    rw [valid.outside j no] at yes
    contradiction
  intro yes
  obtain ⟨_,within,eq⟩ := valid.slot_spec yes
  rw [eq,List.getElem?_eq_getElem within]
  rfl

end
end BeeKEMVariants.Dynamic.D1Access
