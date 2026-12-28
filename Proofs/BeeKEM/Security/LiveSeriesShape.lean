module

public import Proofs.BeeKEM.Security.LiveSeriesPlan
public import Proofs.BeeKEM.Security.LiveMultiBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

variable {P : Suite} {t : Tree Bool P} {good more : Bool → P.PK → Prop}

theorem Shape.install (shape : Shape t) (u : Bool) (path : Patch P) :
    Shape (t.install u path) := by
  obtain ⟨a, b, inner, top, rfl⟩ := shape
  cases u
  · exact ⟨path.personal, b, path.down.layers.take 1, path.layers.take 1, rfl⟩
  · exact ⟨a, path.personal, path.down.layers.take 1, path.layers.take 1, rfl⟩

theorem Shape.splice (shape : Shape t) (u : Bool) (path : Patch P) (ds : List P.PK) :
    Shape (t.splice u path ds) := by
  obtain ⟨a, b, inner, top, rfl⟩ := shape
  let l : Tree Bool P := .leaf false (if u then a else path.personal)
  let r : Tree Bool P := .leaf true (if u then path.personal else b)
  let atLeft := Tree.mergeNode l r inner ds path.layers.reverse[0]?
  have eq : (layout a b inner top).splice u path ds =
      Tree.mergeNode atLeft (.node .empty .empty []) top ds path.layers.reverse[1]? := by
    cases u <;> rfl
  obtain ⟨vs, hvs⟩ := Tree.mergeNode_shape l r inner ds path.layers.reverse[0]?
  obtain ⟨ws, hws⟩ := Tree.mergeNode_shape atLeft (.node .empty .empty []) top ds
    path.layers.reverse[1]?
  rw [eq, hws]
  change Shape (.node (Tree.mergeNode l r inner ds path.layers.reverse[0]?) _ _)
  rw [hvs]
  exact ⟨_, _, vs, ws, rfl⟩

theorem Shape.finish (shape : Shape t) : Shape (Batch.finish t) := by
  obtain ⟨a, b, inner, top, rfl⟩ := shape
  match top with
  | [] | [_] => exact ⟨a, b, inner, [], rfl⟩
  | x :: y :: rest => exact ⟨a, b, inner, x :: y :: rest, rfl⟩

structure Labeled (good : Bool → P.PK → Prop) (t : Tree Bool P) : Prop where
  shape : Shape t
  labels : ∀ x p, t.key x = some p → good x p

def Rotation (good : Bool → P.PK → Prop) : Message Bool P → Prop
  | .update u path _ => good u path.personal
  | _ => False

namespace Labeled

theorem mono (h : Labeled good t) (le : ∀ x p, good x p → more x p) : Labeled more t :=
  ⟨h.shape, fun x p hp ↦ le x p (h.labels x p hp)⟩

theorem install (h : Labeled good t) (u : Bool) (path : Patch P) (new : good u path.personal) :
    Labeled good (t.install u path) := by
  refine ⟨h.shape.install u path, ?_⟩
  intro x p hp
  rw [Tree.key_install] at hp
  split at hp
  · rename_i same
    rw [same.1, ← Option.some.inj hp]
    exact new
  · exact h.labels x p hp

theorem splice (h : Labeled good t) (u : Bool) (path : Patch P) (ds : List P.PK)
    (new : good u path.personal) : Labeled good (t.splice u path ds) := by
  refine ⟨h.shape.splice u path ds, ?_⟩
  intro x p hp
  rw [Tree.key_splice] at hp
  split at hp
  · rename_i same
    rw [same.1, ← Option.some.inj hp]
    exact new
  · exact h.labels x p hp

theorem apply (h : Labeled good t) {m : Message Bool P} (msg : Rotation good m) :
    Labeled good (m.apply t) := by
  cases m with
  | update u patch _ => exact h.install u patch msg
  | _ => contradiction

theorem applyOne (h : Labeled good t) {m : Message Bool P} (msg : Rotation good m) :
    Labeled good (Batch.applyOne t m) := by
  cases m with
  | update u patch ds => exact h.splice u patch ds msg
  | _ => contradiction

theorem pass (h : Labeled good t) {ms : List (Message Bool P)}
    (updates : ∀ m ∈ ms, Rotation good m) : Labeled good (Batch.pass t ms) ∧
    ms.filterMap Message.added = [] ∧ ms.filterMap Message.removed = [] := by
  induction ms generalizing t with
  | nil => exact ⟨h, rfl, rfl⟩
  | cons m rest ih =>
    have first := updates m List.mem_cons_self
    obtain ⟨out, emptyA, emptyR⟩ := ih (h.applyOne first)
      (fun m hm ↦ updates m (List.mem_cons_of_mem _ hm))
    refine ⟨out, ?_⟩
    cases m with
    | update => exact ⟨emptyA, emptyR⟩
    | _ => contradiction

theorem merge (h : Labeled good t) {ms : List (Message Bool P)}
    (updates : ∀ m ∈ ms, Rotation good m) : Labeled good (Batch.merge t ms) := by
  obtain ⟨out, emptyA, emptyR⟩ := h.pass updates
  rw [Batch.merge, emptyA, emptyR]
  change Labeled good (Batch.finish (Batch.pass t ms))
  exact ⟨out.shape.finish, fun x p hp ↦ out.labels x p (by rwa [Batch.key_finish] at hp)⟩

end Labeled
end Proofs.BeeKEM.Security.Live.Series
