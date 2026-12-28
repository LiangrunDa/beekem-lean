module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryLinks

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Archive

open Proofs.BeeKEM.Variants.C1.Head.LocalName

variable {M : Nat} {Sig : Type} {s : Archive M Sig} {p : Document M Sig}
  {a : Record M Sig} {h k : Handle} {q : Id M}

def write (s : Archive M Sig) (h : Handle) (a : Record M Sig) : Archive M Sig :=
  ⟨s.book, Function.update s.cell h (some a)⟩

theorem write_valid (ok : Valid s) (hit : s.book.resolve a.packet.id = some h)
    (refs : Wired s.book a.packet.refs a.links) : Valid (s.write h a) := by
  refine ⟨ok.book,?_,?_⟩
  · intro k r bound
    by_cases eq : k = h
    · rw [eq] at bound ⊢
      simp only [write,Function.update_self,Option.some.injEq] at bound
      exact bound ▸ hit
    simp only [write,Function.update_of_ne eq] at bound
    exact ok.id bound
  · intro k r bound
    by_cases eq : k = h
    · rw [eq] at bound
      simp only [write,Function.update_self,Option.some.injEq] at bound
      exact bound ▸ refs
    simp only [write,Function.update_of_ne eq] at bound
    exact ok.links bound

theorem write_read (ok : Valid s) (hit : s.book.resolve a.packet.id = some h) (q : Id M) :
    (s.write h a).read q = if q = a.packet.id then some a else s.read q := by
  by_cases same : q = a.packet.id
  · simp only [same,read,write,hit,ite_true,Option.bind_some,Function.update_self]
  rw [ite_eq_right same]
  dsimp only [read,write]
  cases eq : s.book.resolve q with
  | none => rfl
  | some k =>
    have ne : k ≠ h := fun e ↦ same (ok.book.resolve_unique (eq.trans (congrArg some e)) hit)
    exact Function.update_of_ne ne _ _

def fetch (s : Archive M Sig) (q : Id M) : Option (Handle × Record M Sig) × Nat :=
  let x := s.book.search q
  (x.1.bind fun k ↦ (s.cell k).map (Prod.mk k), x.2+2)

theorem fetch_spec (ok : Valid s) (q : Id M) :
    (s.fetch q).2 ≤ 4*weight q + 14 ∧
    ((s.fetch q).1 = none ↔ s.read q = none) ∧
    (∀ k a, (s.fetch q).1 = some (k,a) ↔ s.book.resolve q = some k ∧ s.cell k = some a) := by
  obtain ⟨same,cost⟩ := ok.book.search q
  refine ⟨Nat.add_le_add_right cost 2,?_⟩
  simp only [fetch,same,read]
  cases key : s.book.resolve q with
  | none => simp
  | some i =>
    cases cell : s.cell i with
    | none => simp; aesop
    | some r => simp; aesop

structure Intake (M : Nat) (Sig : Type) where
  state : Archive M Sig
  slot : Handle
  saved : Record M Sig
  added : Bool
  frames : Nat

def register (s : Archive M Sig) (p : Document M Sig) : Intake M Sig :=
  let old := s.fetch p.id
  match old.1 with
  | some (k,a) => ⟨s,k,a,false,old.2+1⟩
  | none =>
    let ready := s.prepare p
    let a := Record.mk p ready.links false
    ⟨ready.state.write ready.slot a,ready.slot,a,true,old.2+ready.frames+2⟩

structure Registered (s : Archive M Sig) (p : Document M Sig) (o : Intake M Sig) : Prop where
  valid : o.state.Valid
  grows : s.book.Extends o.state.book
  here : o.state.book.resolve p.id = some o.slot
  saved : o.state.cell o.slot = some o.saved
  first : o.added = true ↔ s.read p.id = none
  fresh : o.added = true → o.saved.packet = p ∧ o.saved.ready = false
  duplicate : o.added = false → o.state = s ∧ s.cell o.slot = some o.saved
  old : ∀ k, k ≠ o.slot → o.state.cell k = s.cell k
  cache : o.state.cache = s.cache
  users : o.state.book.people.used ≤ s.book.people.used + (if o.added then 1+p.refs.length else 0)
  leaves : o.state.book.files ≤ s.book.files + (if o.added then 1+p.refs.length else 0)
  bits : o.state.book.bits ≤ s.book.bits + (if o.added then wireBits p else 0)
  charge : o.frames ≤ 50*wireBits p

theorem register_spec (ok : Valid s) (p : Document M Sig) : Registered s p (s.register p) := by
  obtain ⟨cost,empty,loaded⟩ := fetch_spec ok p.id
  have w : weight p.id ≤ wireBits p := Nat.le_add_right ..
  have len := refs_le p
  dsimp only [register]
  cases hit : (s.fetch p.id).1 with
  | some pair =>
    obtain ⟨k,a⟩ := pair
    obtain ⟨who,stored⟩ := (loaded k a).mp hit
    have full : s.read p.id = some a := Option.bind_eq_some_iff.mpr ⟨k,who,stored⟩
    refine ⟨ok,.id _,who,stored,?_,fun h ↦ by contradiction,fun _ ↦ ⟨rfl,stored⟩,
      fun _ _ ↦ rfl,rfl,le_rfl,le_rfl,le_rfl,?_⟩
    · simp [full]
    change (s.fetch p.id).2 + 1 ≤ _
    omega
  | none =>
    let r := s.prepare p
    let a := Record.mk p r.links false
    have done : PreparedFor s p r := prepare_spec ok p
    have patch : Valid (r.state.write r.slot a) :=
      write_valid done.expand.valid done.here done.attached
    have gap := empty.mp hit
    refine ⟨patch,done.expand.grows,done.here,Function.update_self _ _ _,
      iff_of_true rfl gap,fun _ ↦ ⟨rfl,rfl⟩,fun h ↦ by contradiction,?_,?_,?_,?_,done.bits,?_⟩
    · intro k ne
      exact (Function.update_of_ne ne _ _).trans (congrFun done.expand.same k)
    · funext q
      change ((r.state.write r.slot a).read q).bind present = (s.read q).bind present
      rw [write_read done.expand.valid (a := a) done.here,done.expand.read_eq ok]
      split
      · rename_i same
        change q = p.id at same
        rw [same,gap]
        rfl
      rfl
    · exact done.users.trans (Nat.add_assoc ..).le
    · exact done.records.trans (Nat.add_assoc ..).le
    · have inside := done.cost
      change (s.fetch p.id).2 + r.frames + 2 ≤ _
      omega

variable {o : Intake M Sig}

theorem Registered.attached (r : Registered s p o) : Wired o.state.book o.saved.packet.refs
    o.saved.links := r.valid.links r.saved

theorem Registered.name (r : Registered s p o) : o.saved.packet.id = p.id :=
  r.valid.book.resolve_unique (r.valid.id r.saved) r.here

theorem Registered.retains (r : Registered s p o) (ok : Valid s) (old : s.cell k = some a) :
    o.state.cell k = some a := by
  by_cases same : k = o.slot
  · have prev : s.book.resolve p.id = some k := ok.book.back r.valid.book r.grows
      (ok.live old) (by rw [same];exact r.here)
    have read : s.read p.id = some a := Option.bind_eq_some_iff.mpr ⟨k,prev,old⟩
    have no := Bool.eq_false_iff.mpr (fun h ↦ by
      have miss := r.first.mp h
      rw [read] at miss
      contradiction)
    rw [(r.duplicate no).1]
    exact old
  rw [r.old _ same,old]

theorem Registered.fills (r : Registered s p o) (placeholder : s.book.resolve p.id = some k)
    (missing : s.cell k = none) :
    o.slot = k ∧ o.added = true ∧ o.saved.packet = p ∧ o.saved.ready = false := by
  have yes := r.first.mpr (show s.read p.id = none by rw [read,placeholder]; exact missing)
  exact ⟨Option.some.inj (r.here.symm.trans (r.grows.address placeholder)),yes,r.fresh yes⟩

end BeeKEMVariants.Dynamic.Directory.Archive
