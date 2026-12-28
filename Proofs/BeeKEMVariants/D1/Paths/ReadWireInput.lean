module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireHistory

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire

variable {M Q b : ℕ} {α β γ : Type} {c : Code Word}

structure Batch (M : ℕ) (β : Type) where
  frames : List Word
  key : Rotation M β

abbrev Reader (M : ℕ) := Word → Option (Named M Word Word)

def original (x : Fin M) (f : Codec.Field c) (b : ℕ) : Reader M :=
  fun w ↦ (readPrefix x f b w).1

def authenticated (x : Fin M) (f : Codec.Field c) (b : ℕ) (group : Word)
    (auth : Meta.Auth M) : Reader M :=
  fun w ↦ (read x f b auth group w).message

def extend (x : Fin M) (pos : 0 < Q) (k : ℕ) (reader : Reader M)
    (prev : Option (Station Q M Word β Word)) (input : Batch M β) :=
  prev.bind fun s ↦
    (input.frames.mapM reader).map fun msgs ↦
      advance s x pos k msgs input.key

def load (x : Fin M) (pos : 0 < Q) (k : ℕ) (reader : Reader M) (inputs : List (Batch M β)) :=
  inputs.foldl (extend x pos k reader) (some (empty Q M β))

theorem map_messages (xs : List ℕ) (reader : Reader M) (sent : ℕ → Word)
    (expected : ℕ → Named M Word Word)
    (ok : ∀ i ∈ xs, reader (sent i) = some (expected i)) :
    (xs.map sent).mapM reader = some (xs.map expected) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have tail := ih fun j hj ↦ ok _ (List.mem_cons_of_mem i hj)
    rw [List.map_cons,List.mapM_cons,ok _ List.mem_cons_self,tail]
    rfl

end BeeKEMVariants.Dynamic.D1ReadWire
