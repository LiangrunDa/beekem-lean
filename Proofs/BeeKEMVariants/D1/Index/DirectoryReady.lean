module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryRegister

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Archive

open Proofs.BeeKEM.Variants.C1.Head.LocalName

variable {M : Nat} {Sig : Type} {s : Archive M Sig} {p : Document M Sig}
  {a : Record M Sig} {h k : Handle} {qs : List (Id M)} {hs : List Handle}

def inspect (s : Archive M Sig) : List Handle → Bool × Nat
  | [] => (true,0)
  | k :: ks =>
    match s.cell k with
    | none => (false,1)
    | some a =>
      if a.ready then
        let more := s.inspect ks
        (more.1,more.2+1)
      else (false,1)

theorem inspect_eq (s : Archive M Sig) (wire : Wired s.book qs hs) :
    s.inspect hs = check s.cache qs := by
  induction wire with
  | nil => rfl
  | @cons x k xs ks hit rest ih =>
    have found : s.cache x = (s.cell k).bind present := by rw [cache,read,hit]; rfl
    rw [inspect,check,found]
    cases eq : s.cell k with
    | none => rfl
    | some a => cases ready : a.ready <;> simp only [present,Option.bind_some,ready,
        Bool.false_eq_true,ite_false,ite_true,ih]

theorem inspect_bound (ok : Valid s) (stored : s.cell h = some a) :
    (s.inspect a.links).2 ≤ a.packet.refs.length ∧
      ((s.inspect a.links).1 = true ↔ Ready s.cache a.packet) := by
  rw [inspect_eq s (ok.links stored)]
  exact ⟨(check_cost ..).1,check_iff ..⟩

theorem release_cache (ok : Valid s) (stored : s.cell h = some a) :
    (s.write h {a with ready := true}).cache = store s.cache a.packet := by
  have hit := ok.id stored
  have prev : s.read a.packet.id = some a := Option.bind_eq_some_iff.mpr ⟨h,hit,stored⟩
  funext q
  change ((s.write h {a with ready := true}).read q).bind present = _
  rw [write_read ok (a := {a with ready := true}) hit]
  change (if q = a.packet.id then some {a with ready := true} else s.read q).bind present = _
  by_cases eq : q = a.packet.id
  · subst q
    cases ready : a.ready <;> simp [store,cache,prev,present,ready]
  rw [ite_eq_right eq,store]
  split
  · rfl
  rw [Function.update_of_ne eq]
  rfl

structure Delivery (M : Nat) (Sig : Type) where
  state : Archive M Sig
  success : Bool
  frames : Nat

def release (s : Archive M Sig) (h : Handle) : Delivery M Sig :=
  match s.cell h with
  | none => ⟨s,false,1⟩
  | some a =>
    let test := s.inspect a.links
    let out := if test.1 then s.write h {a with ready := true} else s
    ⟨out,test.1,test.2+2⟩

structure Reflects (s : Archive M Sig) (p : Document M Sig) (o : Delivery M Sig) : Prop where
  valid : o.state.Valid
  ready : o.success = true ↔ Ready s.cache p
  meaning : (if o.success then some o.state.cache else none) = receive s.cache p
  reject : o.success = false → o.state = s
  cost : o.frames ≤ p.refs.length + 2

theorem release_spec (ok : Valid s) (stored : s.cell h = some a) :
    Reflects s a.packet (s.release h) := by
  obtain ⟨price,legal⟩ := inspect_bound ok stored
  rw [release,stored]
  refine ⟨?_,legal,?_,?_,Nat.add_le_add_right price 2⟩
  · dsimp only
    split
    · exact write_valid ok (ok.id (a := a) stored) (ok.links (a := a) stored)
    exact ok
  · dsimp only
    rw [receive, ← inspect_eq s (ok.links stored)]
    split
    · rw [release_cache ok stored]
    rfl
  dsimp only
  exact fun flag ↦ ite_eq_right (Bool.eq_false_iff.mp flag)

theorem release_same (s : Archive M Sig) (h : Handle) :
    (s.release h).state.book = s.book ∧
    (∀ k, k ≠ h → (s.release h).state.cell k = s.cell k) ∧
    (∀ k, ((s.release h).state.cell k).map Record.packet = (s.cell k).map Record.packet) := by
  cases stored : s.cell h with
  | none =>
    rw [release,stored]
    exact ⟨rfl,fun _ _ ↦ rfl,fun _ ↦ rfl⟩
  | some a =>
    rw [release,stored]
    dsimp only
    split
    · refine ⟨rfl,fun _ ne ↦ Function.update_of_ne ne _ _,?_⟩
      intro k
      by_cases same : k = h
      · simp [same,write,stored]
      rw [write]
      simp only [Function.update_of_ne same]
    exact ⟨rfl,fun _ _ ↦ rfl,fun _ ↦ rfl⟩

theorem placeholder (missing : s.cell h = none) : s.release h = ⟨s,false,1⟩ := by
  rw [release,missing]

end BeeKEMVariants.Dynamic.Directory.Archive
