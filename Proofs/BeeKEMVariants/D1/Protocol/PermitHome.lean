module

public import Proofs.BeeKEMVariants.D1.Protocol.PermitPending

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Permit

open Security

variable {U : Type} [DecidableEq U] {g h : History U} {s t : View}
    {i j : Nat} {a x y creator : U} {e : Event U} {st : Ledger.State U}
    {r : Request U}

structure Home (U : Type) where
  first : Bool
  pending : Bool
  tally : Tally U
  last : U → Option Stamp

def blank (U : Type) : Home U := ⟨false,false,zero U,fun _ ↦ none⟩

def Home.sent (c : Home U) (e : Event U) : Home U :=
  ⟨false,false,push c.tally e,save c.tally c.last e⟩

def Home.accept (c : Home U) (x : U) (e : Event U) (inside : Bool)
    (extra : List (Event U)) : Home U :=
  { c with pending := nextPending x e inside, tally := extra.foldl push c.tally }

structure Fits (owner : Option U) (g : History U) (a : U) (c : Home U) : Prop where
  first : c.first = startRight owner g.seen a
  pending : c.pending = Policy.pending g.dag g.event (g.inbox a) a
  tally : c.tally = totals g.event (g.inbox a)
  last : ∀ x, Last g a x (c.last x)

variable {c : Home U} {owner : Option U}

theorem fits_blank (anchor a : U) : Fits none (History.empty anchor) a (blank U) := by
  refine ⟨by simp [blank, startRight], (empty_pending rfl a).symm,
    (totals_empty _).symm, ?_⟩
  intro y i hi
  exact (Finset.notMem_empty i hi).elim

theorem Fits.issue (ok : Fits owner g e.author c) :
    issue c.tally e = packet (g.publish e) g.rank := by
  rw [ok.tally, issue_eq]

theorem Fits.sent (ok : Fits owner g e.author c) (auth : Roster.Permit g creator r e) :
    Fits owner (g.publish e) e.author (c.sent e) := by
  constructor
  · simp [Home.sent, startRight]
  · rw [Home.sent, ← History.publish_slice]
    exact (pending_clear (Roster.author_active auth)).symm
  · have hi : g.rank ∉ g.inbox e.author := fun h ↦ g.fresh (g.sub _ h)
    rw [Home.sent, History.publish_inbox, ← push_totals _ hi, History.publish_event,
      totals_stable (g.publish_extends e) (g.sub _), ok.tally]
  · rw [Home.sent, ok.tally]
    exact Last.publish ok.last

theorem Fits.other (ok : Fits (some creator) g a c) (auth : Roster.Permit g creator r e)
    (ne : a ≠ e.author) :
    Fits (some creator) (g.publish e) a c := by
  have ext := g.publish_extends e
  constructor
  · have deny : ¬ (g.seen = ∅ ∧ some creator = some a) := by
      rintro ⟨empty,own⟩
      exact ne (by rw [first_event auth empty, Event.author, Option.some.inj own])
    rw [ok.first, startRight, decide_eq_false deny]
    simp [startRight]
  · rw [History.publish_other _ _ ne, pending_stable ext (g.sub _) (g.localClosed _), ok.pending]
  · rw [History.publish_other _ _ ne, totals_stable ext (g.sub _), ok.tally]
  intro y
  exact (ok.last y).other (fun h ↦ ne (by rw [h]; rfl))

structure Delta (g : History U) (x : U) (i : Nat) (xs : List Nat) : Prop where
  unique : xs.Nodup
  exact : xs.toFinset = g.dag.atEvent i \ g.inbox x

variable {xs : List Nat}

omit [DecidableEq U] in
theorem Delta.single (out : i ∉ g.inbox x) (full : g.dag.past i ⊆ g.inbox x) :
    Delta g x i [i] := by
  refine ⟨by simp,?_⟩
  ext j
  simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_sdiff, DAG.atEvent, Finset.mem_insert]
  exact ⟨fun eq ↦ ⟨.inl eq,eq.symm ▸ out⟩,fun ⟨p,n⟩ ↦ p.resolve_right fun h ↦ n (full h)⟩

theorem Delta.totals_eq (d : Delta g x i xs) :
    (xs.map g.event).foldl push (totals g.event (g.inbox x)) =
      totals g.event (merged g x i) := by
  rw [replay _ xs d.unique, d.exact, Finset.union_sdiff_self_eq_union]
  · rfl
  intro j hj
  have mem : j ∈ xs.toFinset := List.mem_toFinset.mpr hj
  rw [d.exact] at mem
  exact (Finset.mem_sdiff.mp mem).2

theorem Fits.accept (ok : Fits owner g x c) (ready : Policy.ready g.dag g.event g.seen g.inbox i x)
    (d : Delta g x i xs) :
    Fits owner (g.receive x i) x (c.accept x (g.event i)
      (Policy.active g.dag g.event (merged g x i) x) (xs.map g.event)) := by
  have box := History.receive_inbox g x i (Policy.ready_mem ready)
  constructor
  · exact ok.first
  · rw [box]
    exact pending_receive ready
  · rw [box, Home.accept, ok.tally]
    exact d.totals_eq
  exact ok.last

theorem Fits.pass (ok : Fits owner g a c) (ne : a ≠ x) (i : Nat) :
    Fits owner (g.receive x i) a c := by
  constructor
  · exact ok.first
  · rw [History.receive_other _ _ _ ne]
    exact ok.pending
  · rw [History.receive_other _ _ _ ne]
    exact ok.tally
  exact ok.last

end Proofs.BeeKEM.Variants.C1.Permit
