module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryReceive
public import Proofs.BeeKEMVariants.D1.Index.DirectoryCanonical

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory

open Proofs.BeeKEM.Variants.C1
open Head.LocalName
open Proofs.BeeKEM.Security.PPT (Word)

variable {M : Nat} {Sig : Type} {s : Archive M Sig} {p : Id M}
    {d e : Book} {x y : Fin M} {k : Handle}

theorem person_stable (ok : e.Valid) (grow : d.Extends e) {j : Nat}
    (old : d.people.lookup (person x) = some j) :
    e.people.lookup (person x) = some j ∧ j < e.people.used ∧
      ∀ y : Fin M, e.people.lookup (person y) = some j → y = x :=
  ⟨grow.person old,ok.people.bound (grow.person old),
    fun _ later ↦ person_inj (ok.people.unique later (grow.person old))⟩

theorem known_handle (ok : s.Valid) (known : Known s.cache p) :
    ∃ h a, s.book.resolve p = some h ∧ s.book.live h ∧ s.cell h = some a ∧
      a.packet.id = p ∧ a.ready = true ∧ Archive.Wired s.book a.packet.refs a.links := by
  obtain ⟨xs,found⟩ := known
  obtain ⟨a,loaded,on⟩ := Option.bind_eq_some_iff.mp found
  have id := ok.key loaded
  obtain ⟨h,slot,stored⟩ := Option.bind_eq_some_iff.mp loaded
  have ready : a.ready = true := by
    unfold Archive.present at on
    split at on
    · assumption
    contradiction
  exact ⟨h,a,slot,ok.live stored,stored,id,ready,ok.links stored⟩

theorem address_stays {st ft : Ledger.State (Fin M)} {i : Nat}
    (initial : Ledger.Valid st) (later : Ledger.Progress st ft) (seen : i ∈ st.hist.seen)
    (grow : d.Extends e) (slot : d.resolve (.inl (address st i)) = some k) :
    e.resolve (.inl (address ft i)) = some k := by
  rw [address_stable initial later seen]
  exact grow.address slot

theorem same_event {st : Ledger.State (Fin M)} {i j : Nat}
    (initial : Ledger.Valid st) (a : i ∈ st.hist.seen) (b : j ∈ st.hist.seen)
    (ok : d.Valid) (left : d.resolve (.inl (address st i)) = some k)
    (right : d.resolve (.inl (address st j)) = some k) : i = j :=
  address_injective initial a b (Sum.inl.inj (ok.resolve_unique left right))

theorem execute_path {sign : Hot.Authorize (Fin M) Sig}
    {rs : List (Proofs.BeeKEM.Security.Request (Fin M))} {ps : List (Document M Sig)}
    {out : Cache (Fin M)}
    (path : Path (Hot.OnWire sign x rs) (fun _ ↦ none) ps out) :
    let initial := Archive.empty M Sig
    ∃ u, (initial.applyAll ps).1 = some u ∧ u.Valid ∧ u.cache = out ∧
      (initial.applyAll ps).2 ≤ 54*Archive.charged ps + 1 := by
  obtain ⟨u,result,ok,_,_,eq,bound⟩ :=
    Archive.applyAll_spec path (Archive.valid_empty M Sig) rfl (Archive.origin_empty _)
      (Archive.onWire_consistent ..)
  exact ⟨u,result,ok,eq,bound⟩

namespace Wire

open D1Wire.Meta

def stream (s : Archive M Unit) : List (Option (Frame (Fin M))) → Archive M Unit × Nat
  | [] => (s,1)
  | input :: us =>
    let first := collect s input
    let more := stream first.1 us
    (more.1,first.2+more.2+1)

theorem stream_spec {s : Archive M Unit} (ok : s.Valid) (x : Fin M) (auth : Auth M)
    (group : Word) (us : List Word) :
    let out := stream s (us.map (accept x auth group))
    let total := (us.map List.length).sum
    out.1.Valid ∧ s.book.Extends out.1.book ∧ out.1.cache = s.cache ∧
    out.2 ≤ 63*total + 2*us.length + 1 ∧ out.1.book.bits ≤ s.book.bits + total := by
  induction us generalizing s with
  | nil => exact ⟨ok,.id _,rfl,le_rfl,le_rfl⟩
  | cons u us ih =>
    obtain ⟨valid,grow,same,cost,bits⟩ := collect_spec ok x auth group u
    obtain ⟨finish,ext,eq,steps,stored⟩ := ih valid
    simp only [List.map_cons,stream,List.sum_cons,List.length_cons]
    exact ⟨finish,grow.trans ext,eq.trans same,by omega,by omega⟩

end Wire

end BeeKEMVariants.Dynamic.Directory
