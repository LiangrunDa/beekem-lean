module

public import Proofs.BeeKEM.Security.PoolBox

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Pool

structure Selection (N : Nat) where
  rows : List (Fin N)
  distinct : rows.Nodup

namespace Selection

variable {N r : Nat} {P : Suite} {α : Type} (s : Selection N)

def empty (N : Nat) : Selection N := ⟨[], List.nodup_nil⟩

def all (N : Nat) : Selection N :=
  ⟨List.ofFn id, List.nodup_ofFn.mpr Function.injective_id⟩

def single (i : Fin N) : Selection N := ⟨[i], by simp⟩

def ofEmbedding (e : Fin r ↪ Fin N) : Selection N :=
  ⟨List.ofFn e, List.nodup_ofFn.mpr e.injective⟩

def filter (keep : Fin N → Bool) : Selection N :=
  ⟨s.rows.filter keep, s.distinct.filter keep⟩

abbrev width := s.rows.length

theorem width_le : s.width ≤ N := by
  simpa using s.distinct.length_le_card

def index : Fin s.width ↪ Fin N :=
  ⟨s.rows.get, List.nodup_iff_injective_get.mp s.distinct⟩

def read (x : Fin N → α) : Fin s.width → α := fun j ↦ x (s.index j)

theorem read_list (x : Fin N → α) : List.ofFn (s.read x) = s.rows.map x :=
  List.ofFn_getElem_eq_map s.rows x

def compose (part : Selection s.width) : Selection N :=
  ⟨part.rows.map s.index, part.distinct.map s.index.injective⟩

theorem compose_list (part : Selection s.width) (x : Fin N → α) :
    List.ofFn ((s.compose part).read x) = List.ofFn (part.read (s.read x)) := by
  rw [read_list, read_list, compose, List.map_map]
  rfl

def publicView (p : Public P N) : Public P s.width := ⟨p.focus, s.read p.peer⟩

def trim (v : Version P) : Version P :=
  { v with boxes := s.rows.filterMap fun i ↦ v.boxes[i.val]? }

theorem trim_pack_list (p : Public P N) (pk : P.PK) (ct : Fin N → P.CT) :
    s.trim (p.pack pk ct) = ⟨pk, p.focus, s.rows.map fun i ↦ (p.peer i, ct i)⟩ := by
  change Version.mk pk p.focus _ = _
  congr 1
  exact List.filterMap_eq_map_iff_forall_eq_some.mpr (fun i _ ↦ box_pack p pk ct i)

theorem trim_pack (p : Public P N) (pk : P.PK) (ct : Fin N → P.CT) :
    s.trim (p.pack pk ct) = (s.publicView p).pack pk (s.read ct) := by
  rw [trim_pack_list]
  exact congrArg (Version.mk pk p.focus) (s.read_list (fun i ↦ (p.peer i, ct i))).symm

theorem trim_encrypt (p : Public P N) (pk : P.PK) (d : Fin N → P.DK) (m : P.SK)
    (r : Fin N → P.Coins) :
    s.trim (p.pack pk (encrypt (P := P) d m r)) =
      (s.publicView p).pack pk (encrypt (P := P) (s.read d) m (s.read r)) :=
  s.trim_pack p pk _

theorem trim_compose (part : Selection s.width) (p : Public P N) (pk : P.PK)
    (ct : Fin N → P.CT) :
    (s.compose part).trim (p.pack pk ct) = part.trim (s.trim (p.pack pk ct)) := by
  rw [trim_pack_list, s.trim_pack, part.trim_pack_list, compose, List.map_map]
  rfl

section Keys

variable [DecidableEq α] (y : Fin N → α) (qs : List α)
    (present : ∀ q ∈ qs, q ∈ List.ofFn y)

theorem map_first {β : Type} (f : α → β) :
    (qs.pmap (first y) present).map (fun i ↦ f (y i)) = qs.map f := by
  rw [List.map_pmap]
  simp_rw [first_eq y]
  exact List.pmap_eq_map present

def keys (uniq : qs.Nodup) : Selection N :=
  ⟨qs.pmap (first y) present, List.Nodup.of_map y (by
    have e : (qs.pmap (first y) present).map y = qs := by simpa using map_first y qs present id
    exact e.symm ▸ uniq)⟩

theorem keys_order (uniq : qs.Nodup) :
    List.ofFn ((keys y qs present uniq).read y) = qs := by
  rw [read_list, keys]
  simpa using map_first y qs present id

end Keys

theorem keys_wrap (p : Public P N) (pk : P.PK) (sk m : P.SK)
    (r : Fin N → P.Coins) (fallback : P.Coins) (qs : List P.PK)
    (present : ∀ q ∈ qs, q ∈ List.ofFn p.peer) (uniq : qs.Nodup) :
    (keys p.peer qs present uniq).trim
      (p.pack pk (encrypt (P := P) (fun i ↦ P.share (p.peer i) sk) m r)) =
    Version.wrap (P := P) p.focus sk pk m qs (byKey p.peer r fallback) := by
  rw [trim_pack_list, Version.wrap]
  congr 1
  simp only [keys, List.map_pmap, first_eq p.peer, encrypt]
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.pmap_cons, List.map_cons, byKey_mem p.peer q (present q (by simp))]
    exact congrArg _ (ih _ uniq.of_cons)

end Selection
end Proofs.BeeKEM.Security.Batch.Pool
