module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireReserve

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire

variable {α β γ A : Type} {Q M n i j k l : ℕ} {x : Fin M} {q : Fin Q}
  {e f : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}
  {order : Fin Q → List ℕ}

abbrev Rotation (M : ℕ) (β : Type) := Option (Label M × β)

def assign (names : Directory Q M) (pos : 0 < Q) (key : Rotation M β) :=
  key.map fun p ↦ (names.resolve ⟨0,pos⟩ p.1,p.2)

def advance (s : Station Q M α β γ) (x : Fin M) (pos : 0 < Q) (k : ℕ)
    (messages : List (Named M α γ)) (key : Rotation M β) : Station Q M α β γ :=
  let dir := s.device.names.feed (reserve pos s.size messages)
  let localItems := messages.map (Named.parse (dir.resolve ⟨0,pos⟩))
  ⟨s.size+messages.length,dir,s.device.records.feed x localItems,
    s.device.privateKeys.advance (min k Q) (assign dir pos key)⟩

noncomputable section

def rotation (tr : Stage.Trace Q M α β γ A) (x : Fin M) (q : Fin Q) : Rotation M β :=
  if ((tr.idx q).event (tr.cmd q)).bind Event.row = some x then
    some (labelAt tr (q.val+1) (tr.idx q).state.hist.rank,(tr.lane (member M q)).1.pair.2)
  else none

theorem assigned {d : Directory Q M}
    (found : Indexed tr e (q.val+1) ((tr.base (q.val+1)).state.hist.inbox x) d) :
    assign d q.pos (rotation tr x q) = own tr e x q := by
  dsimp only [assign,rotation,own]
  split
  · rename_i mine
    dsimp only [Option.map_some,Directory.resolve,labelAt]
    rw [found.found _ (own_here mine)]
    rfl
  rfl

theorem belongs (sched : Schedule tr x order (q.val+1)) (here : i ∈ order q) :
    i ∈ (tr.base (q.val+1)).state.hist.inbox x := by
  have listed := List.mem_toFinset.mpr here
  rw [(sched q q.val.lt_succ_self).listed] at listed
  exact (Finset.mem_sdiff.mp listed).1

theorem applied_items {d : Directory Q M}
    (sched : Schedule tr x order (q.val+1))
    (given : Indexed tr e (q.val+1) ((tr.base (q.val+1)).state.hist.inbox x) d) :
    (rows tr q (order q)).map (Named.parse (d.resolve ⟨0,q.pos⟩)) =
      batch tr e q (order q) := by
  rw [rows,List.map_map]
  exact List.map_congr_left fun i hi ↦ resolve_item q.isLt
    (belongs (q := q) sched hi) given q _

theorem advanced (sched : Schedule tr x order (q.val+1)) (k : ℕ) :
    advance (home tr x order q.val q.pos k) x q.pos k (rows tr q (order q))
        (rotation tr x q) =
      home tr x order (q.val+1) q.pos k := by
  have after := online_step (q := q) sched k
  have given := online_index q.isLt sched q.pos k
  rw [after] at given
  dsimp only [Device.step,delta] at given
  dsimp only [advance,home]
  rw [places_eq (q := q) sched,grew (q := q) sched,after]
  rw [applied_items (q := q) sched given,assigned (q := q) given]
  rfl

end
end BeeKEMVariants.Dynamic.D1ReadWire
