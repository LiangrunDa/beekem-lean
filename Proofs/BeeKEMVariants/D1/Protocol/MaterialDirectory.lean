module

public import Proofs.BeeKEMVariants.D1.Protocol.MaterialLog
public import Proofs.BeeKEMVariants.D1.Index.DirectoryBulk
public import Proofs.BeeKEMVariants.D1.Index.DirectoryWire

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Material

open Security Head.LocalName
open Head.Relay
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

open BeeKEMVariants.Dynamic.Directory (Archive wireBits)

theorem consistent (bound : n ≤ Q) : Directory.Archive.Consistent (Meta.pool tr n) := by
  have eq : Hot.OnWire (Meta.localToken M) tr.anchor (Meta.requests tr n) = Meta.pool tr n := by
    rw [Hot.source,Meta.pool,← Meta.requests_run tr n bound]
    rfl
  rw [← eq]
  exact Directory.Archive.onWire_consistent ..

def directory (ps : List (Meta.Item M)) :=
  (Directory.Archive.empty M Unit).load ps

theorem origin {s : Archive M Unit} (ok : s.Valid) (before : Directory.Archive.Origin (Meta.pool tr n) s)
    (ps : List (Meta.Item M)) (source : ∀ p ∈ ps, Meta.pool tr n p) :
    Directory.Archive.Origin (Meta.pool tr n) (s.load ps).state := by
  induction ps generalizing s with
  | nil => exact before
  | cons p ps ih =>
    have one := Directory.Archive.register_spec ok p
    intro k a hit
    exact ih one.valid (one.origin before (source _ (List.mem_cons_self ..)))
      (fun y hy ↦ source y (List.mem_cons_of_mem p hy)) hit

theorem missing (s : Archive M Unit) (ok : s.Valid) (ps : List (Meta.Item M))
    (key : Ptr (Fin M)) :
    (s.load ps).state.read key = none ↔ key ∉ ps.map Packet.id ∧ s.read key = none := by
  induction ps generalizing s with
  | nil => simp [Directory.Archive.load]
  | cons p ps ih =>
    have one := Directory.Archive.register_spec ok p
    rw [Directory.Archive.load]
    dsimp only
    rw [ih _ one.valid,one.miss ok,List.map_cons,List.mem_cons]
    tauto
theorem load_append (s : Archive M Unit) (ps qs : List (Meta.Item M)) :
    (s.load (ps ++ qs)).state = ((s.load ps).state.load qs).state ∧
    (s.load (ps ++ qs)).frames + 1 = (s.load ps).frames + ((s.load ps).state.load qs).frames := by
  induction ps generalizing s with
  | nil => simp [Directory.Archive.load,Nat.add_comm]
  | cons p ps ih =>
    obtain ⟨st,cost⟩ := ih (s.register p).state
    simp only [List.cons_append,Directory.Archive.load]
    exact ⟨st,by omega⟩

def front (n : ℕ) (x : Fin M) := directory (packets (log tr n x))

theorem installed_docs (cmd : tr.cmd q = .inr (.deliver a j x))
    (idx : (tr.idx q).state.index a j = some i)
    (src : Home.Origin tr q.val i b r e) :
    let old := front tr q.val x
    let new := front tr (q.val+1) x
    let ps := (response tr q.val b e).map Packet.aux
    let step := old.state.load ps
    new.state = step.state ∧ new.frames + 1 = old.frames + step.frames ∧
      Directory.Archive.Census old.state ps step := by
  dsimp only
  have ok := (Directory.Archive.census (Directory.Archive.valid_empty M Unit)
    (packets (log tr q.val x))).valid
  unfold front directory
  rw [batch tr cmd idx src]
  have eq : packets (bundle tr q.val x b e) =
      packets (log tr q.val x) ++ (response tr q.val b e).map Packet.aux := by
    simp [packets,bundle,report]
  rw [eq]
  have app := load_append (Directory.Archive.empty M Unit) (packets (log tr q.val x))
    ((response tr q.val b e).map Packet.aux)
  exact ⟨app.1,app.2,Directory.Archive.census ok _⟩
def Confirmed (n : ℕ) (s : Archive M Unit) (xs : List (Meta.Item M)) : Prop :=
  ∀ p ∈ xs, ∃ h a, s.book.resolve p.id = some h ∧ s.cell h = some a ∧
    a.packet = p ∧ Directory.Archive.Wired s.book p.refs a.links ∧
    Meta.pool tr n p

theorem confirmed (bound : n ≤ Q) (ps : List (Meta.Item M))
    (inside : ∀ p ∈ ps, Meta.pool tr n p) :
    Confirmed tr n (directory ps).state ps := by
  have ok := Directory.Archive.valid_empty M Unit
  have valid := (Directory.Archive.census ok ps).valid
  have source : Directory.Archive.Origin (Meta.pool tr n) (directory ps).state :=
    origin tr ok (Directory.Archive.origin_empty _) ps inside
  intro p hp
  have hit : (directory ps).state.read p.id ≠ none := fun bad ↦
    ((missing _ ok ps p.id).mp bad).1 (List.mem_map_of_mem hp)
  obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hit)
  obtain ⟨h,slot,entry⟩ := Option.bind_eq_some_iff.mp eq
  have same := consistent tr bound (source entry) (inside _ hp) (valid.key eq)
  exact ⟨h,v,slot,entry,same,same ▸ valid.links entry,inside p hp⟩
end Proofs.BeeKEM.Variants.C1.Material
