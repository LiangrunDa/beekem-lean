module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryFromEmpty

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space.Archives

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire Directory Delivery

variable {M b : ℕ} {x y : Fin M} {k : Code Word} {pool : Frame M → Prop}
    {s : IndexState M} {d : Store M} {vs ws : List (Frame M)} {v w : Frame M}
    {h : Handle} {a : Directory.Record M Unit}

def fresh (s : IndexState M) : List (Frame M) → List (Frame M)
  | [] => []
  | v :: vs =>
    let p := Wire.process s v
    if p.added then v :: fresh p.state vs else fresh p.state vs

theorem subsequence (s : IndexState M) (vs : List (Frame M)) :
    (fresh s vs).Sublist vs := by
  induction vs generalizing s with
  | nil => exact .slnil
  | cons v vs ih =>
    dsimp only [fresh]
    split
    · exact .cons_cons _ (ih _)
    exact .cons _ (ih _)

theorem missing (ok : s.Valid) (v : Frame M) (p : Id M) :
    (Wire.process s v).state.read p = none ↔ p ≠ address v ∧ s.read p = none := by
  have extra := (Wire.identify_spec ok (Wire.who v)).1
  have lookup := (Archive.register_spec extra.valid (Meta.cachePacket v)).miss extra.valid p
  rw [extra.read_eq ok] at lookup
  exact lookup

theorem absent (ok : s.Valid) (slot : w ∈ fresh s vs) : s.read (address w) = none := by
  induction vs generalizing s with
  | nil => contradiction
  | cons v vs ih =>
    have step := Wire.process_spec ok v
    dsimp only [fresh] at slot
    split at slot
    · rename_i yes
      rcases List.mem_cons.mp slot with rfl|mem
      · exact step.added.mp yes
      exact ((missing ok v _).mp (ih step.valid mem)).2
    exact ((missing ok v _).mp (ih step.valid slot)).2

theorem nodup (ok : s.Valid) (vs : List (Frame M)) : ((fresh s vs).map address).Nodup := by
  induction vs generalizing s with
  | nil => exact .nil
  | cons v vs ih =>
    have step := Wire.process_spec ok v
    dsimp only [fresh]
    split
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih step.valid⟩
      intro bad
      obtain ⟨w,mem,same⟩ := List.mem_map.mp bad
      exact ((missing ok v _).mp (absent step.valid mem)).1 same
    exact ih step.valid

theorem present (ok : s.Valid) (unq : Unique pool)
    (src : ∀ v ∈ vs, pool v) (mem : w ∈ vs) (notYet : s.read (address w) = none) :
    w ∈ fresh s vs := by
  induction vs generalizing s with
  | nil => contradiction
  | cons v vs ih =>
    have step := Wire.process_spec ok v
    have made := src v List.mem_cons_self
    have original := src w mem
    dsimp only [fresh]
    by_cases eq : w = v
    · subst w
      rw [ite_eq_left (step.added.mpr notYet)]
      exact List.mem_cons_self
    have still := (missing ok v (address w)).mpr
      ⟨fun same ↦ eq (unq original made same),notYet⟩
    have tail := ih step.valid (fun z hz ↦ src z (List.mem_cons_of_mem v hz))
      ((List.mem_cons.mp mem).resolve_left eq) still
    split
    · exact List.mem_cons_of_mem _ tail
    exact tail

def Identified (s : IndexState M) (pool : Frame M → Prop) :=
  ∀ w, pool w → s.read (address w) ≠ none →
    ∀ y, Wire.who w = some y → ∃ i, s.book.people.lookup (person y) = some i

theorem target (ok : s.Valid) (v : Frame M) (hit : Wire.who v = some y) :
    ∃ i, (Wire.process s v).state.book.people.lookup (person y) = some i := by
  have full := (Wire.identify_spec ok (Wire.who v)).1
  have r := Archive.register_spec full.valid (Meta.cachePacket v)
  refine ⟨(s.book.enroll (person y)).id,r.grows.person ?_⟩
  rw [hit]
  exact (Book.enroll_spec ok.book (person y)).found

theorem next (ok : s.Valid) (unq : Unique pool) (saved : Identified s pool) (made : pool v) :
    Identified (Wire.process s v).state pool := by
  intro w posted got u hit
  by_cases same : address w = address v
  · have eq := unq posted made same
    exact target ok _ (eq ▸ hit)
  have old : s.read (address w) ≠ none := fun gap ↦ got ((missing ok v _).mpr ⟨same,gap⟩)
  obtain ⟨a,found⟩ := saved w posted old u hit
  exact ⟨_,(Wire.process_spec ok v).grows.person found⟩

end BeeKEMVariants.Dynamic.Space.Archives
