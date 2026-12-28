module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireBatch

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
variable (pk : α → Word) (box : γ → Word)

theorem map_reserve (pos : 0 < Q) (messages : List (Named M α γ)) (n : ℕ) :
    reserve pos n (messages.map (shown pk box)) = reserve pos n messages := by
  induction messages generalizing n with
  | nil => rfl
  | cons msg tail ih => rw [List.map_cons,reserve,reserve,ih]; rfl

theorem map_feed (s : Site Q M α γ) (x : Fin M) (messages : List (Named M α γ))
    (loc : Label M → Fin Q) :
    (archive pk box s).feed x ((messages.map (shown pk box)).map (Named.parse loc)) =
      archive pk box (s.feed x (messages.map (Named.parse loc))) := by
  induction messages generalizing s with
  | nil => rfl
  | cons msg tail ih =>
    have same : (shown pk box msg).parse loc = mapped pk box (msg.parse loc) := rfl
    rw [List.map_cons,List.map_cons,List.map_cons,same]
    change ((archive pk box s).applyOne x (mapped pk box (msg.parse loc))).feed x _ =
      archive pk box ((s.applyOne x (msg.parse loc)).feed x _)
    rw [apply_eq,ih]

theorem map_advance (s : Station Q M α β γ) (x : Fin M) (pos : 0 < Q)
    (k : ℕ) (xs : List (Named M α γ)) (key : Rotation M β) :
    advance (station pk box s) x pos k (xs.map (shown pk box)) key =
      station pk box (advance s x pos k xs key) := by
  dsimp only [advance,station,deviceView]
  rw [List.length_map,map_reserve,map_feed]

def empty (Q M : ℕ) (β : Type) : Station Q M Word β Word :=
  ⟨0,Device.start Q M Word β Word⟩

noncomputable section

theorem empty_eq (tr : Stage.Trace Q M α β γ A) (x : Fin M) (order : Fin Q → List ℕ)
    (pos : 0 < Q) (k : ℕ) :
    empty Q M β = station pk box (home tr x order 0 pos k) := by
  rw [home,Trace.base,tr.start,online_zero]
  simp [empty,station,deviceView,archive,project,Device.start,Site.start,Arrays.blank]
  rfl

theorem map_step (sched : Schedule tr x order (q.val+1)) (k : ℕ) :
    advance (station pk box (home tr x order q.val q.pos k)) x q.pos k
      ((rows tr q (order q)).map (shown pk box)) (rotation tr x q) =
      station pk box (home tr x order (q.val+1) q.pos k) := by
  rw [map_advance,advanced (q := q) sched]

end
end BeeKEMVariants.Dynamic.D1ReadWire
