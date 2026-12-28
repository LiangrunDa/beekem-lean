module

public import Proofs.BeeKEMVariants.D1.Protocol.PermitDelivery

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Permit

open Security

variable {U : Type} [DecidableEq U] {g h : History U} {s t : View}
    {i j : Nat} {a x y creator : U} {e : Event U} {st : Ledger.State U}
    {r : Request U}

structure Receipt (U : Type) where
  event : Event U
  inside : Bool
  delta : List (Event U)

def single (x : U) (p : Packet U) (me : Row) : Receipt U :=
  ⟨p.event,entered x p me.position,[p.event]⟩

def advance (homes : U → Home U) (v : Option (Receipt U)) : Ledger.Decision U → U → Home U
  | .create x => Function.update homes x {homes x with first := true}
  | .publish a => Function.update homes a.author ((homes a.author).sent a)
  | .receive x _ => match v with
    | some t => Function.update homes x ((homes x).accept x t.event t.inside t.delta)
    | none => homes
  | _ => homes

def Supplied (g : History U) (v : Option (Receipt U)) : Ledger.Decision U → Prop
  | .receive x i => ∃ xs, Delta g x i xs ∧ v =
      some ⟨g.event i, Policy.active g.dag g.event (merged g x i) x, xs.map g.event⟩
  | _ => True

variable {homes : U → Home U} {v : Option (Receipt U)} {p : Packet U}

theorem supply_single (known : i ∈ g.seen) (out : i ∉ g.inbox x)
    (full : g.dag.past i ⊆ g.inbox x) (homes : U → Home U) :
    Supplied g (some (single x (packet g i) (expected g homes x x))) (.receive x i) := by
  refine ⟨[i], Delta.single out full, ?_⟩
  rw [single, expected, row]
  dsimp only
  rw [entered_eq known out full]
  rfl

theorem created (empty : g.seen = ∅) (old : ∀ a, Fits none g a (homes a)) (x a : U) :
    Fits (some x) g a (advance homes v (.create x) a) := by
  rw [advance]
  by_cases eq : a = x
  · subst a
    rw [Function.update_self]
    exact ⟨by simp [startRight, empty], (old x).pending, (old x).tally, (old x).last⟩
  rw [Function.update_of_ne eq]
  exact ⟨by simp [startRight, (old a).first, empty, Ne.symm eq],
    (old a).pending, (old a).tally, (old a).last⟩

theorem started (anchor : U) : Valid (Ledger.init anchor) (fun _ ↦ blank U) := by
  refine ⟨Ledger.valid_init anchor,?_,fun a ↦ fits_blank anchor a⟩
  intro i hi
  exact (Finset.notMem_empty i hi).elim

theorem Valid.step (ok : Valid st homes) (r : Request U)
    (available : Supplied st.hist v (Ledger.plan st r)) :
    Valid (Ledger.step st r) (advance homes v (Ledger.plan st r)) := by
  constructor
  · exact Ledger.valid_step ok.control r
  · change Good (Ledger.nextHist st (Ledger.plan st r))
    cases hit : Ledger.plan st r with
    | publish e =>
      obtain ⟨_,_,auth⟩ := Ledger.publish_origin hit
      exact ok.good.publish auth
    | _ => exact ok.good
  intro a
  change Fits (Ledger.nextOwner st (Ledger.plan st r)) (Ledger.nextHist st (Ledger.plan st r))
    a (advance homes v (Ledger.plan st r) a)
  cases hit : Ledger.plan st r with
  | create x =>
    have own := (Ledger.create_origin hit).2
    have old := ok.fits
    rw [own] at old
    exact created (ok.control.empty own) old x a

  | publish e =>
    obtain ⟨who,own,auth⟩ := Ledger.publish_origin hit
    simp only [advance, Ledger.nextOwner, Ledger.nextHist]
    by_cases eq : a = e.author
    · subst a
      rw [Function.update_self]
      exact (ok.fits _).sent auth
    rw [Function.update_of_ne eq, own]
    have old := ok.fits a
    rw [own] at old
    exact old.other auth eq
  | receive x i =>
    have ready := (Ledger.receive_origin hit).2.1
    rw [hit] at available
    obtain ⟨xs,d,rfl⟩ := available
    simp only [advance, Ledger.nextOwner, Ledger.nextHist]
    by_cases eq : a = x
    · subst a
      rw [Function.update_self]
      exact (ok.fits _).accept ready d
    rw [Function.update_of_ne eq]
    exact (ok.fits a).pass eq i
  | _ => exact ok.fits a

theorem Valid.packet_at (ok : Valid st homes) (hit : Ledger.plan st r = .publish e) :
    issue (homes e.author).tally e = packet (Ledger.step st r).hist st.hist.rank := by
  change _ = packet (Ledger.nextHist st (Ledger.plan st r)) st.hist.rank
  rw [hit]
  exact (ok.fits _).issue

theorem Valid.ordinary_step (ok : Valid st homes) (hit : Ledger.plan st r = .receive x i)
    (full : st.hist.dag.past i ⊆ st.hist.inbox x) :
    Valid (Ledger.step st r)
      (advance homes (some (single x (packet st.hist i) (expected st.hist homes x x)))
        (.receive x i)) := by
  obtain ⟨_,_,known,out,_⟩ := Ledger.receive_origin hit
  have haveIt := supply_single known out full homes
  rw [← hit] at haveIt ⊢
  exact ok.step r haveIt

theorem supply_exists (g : History U) (d : Ledger.Decision U) :
    ∃ v, Supplied g v d := by
  cases d with
  | receive x i =>
    let fresh := g.dag.atEvent i \ g.inbox x
    exact ⟨_,fresh.toList,⟨Finset.nodup_toList _,Finset.toList_toFinset _⟩,rfl⟩
  | _ => exact ⟨none,trivial⟩

inductive Follows : Ledger.State U → (U → Home U) → List (Request U) → (U → Home U) → Prop
  | nil (s : Ledger.State U) (c : U → Home U) : Follows s c [] c
  | cons {s : Ledger.State U} {c out : U → Home U} {u : Request U} {rs : List (Request U)}
      {inbox : Option (Receipt U)}
      (h : Supplied s.hist inbox (Ledger.plan s u))
      (tail : Follows (Ledger.step s u) (advance c inbox (Ledger.plan s u)) rs out) :
      Follows s c (u::rs) out

theorem Follows.valid {rs : List (Request U)} {out : U → Home U}
    (f : Follows st homes rs out) (ok : Valid st homes) :
    Valid (Ledger.run st rs) out := by
  induction f with
  | nil => exact ok
  | cons h _ ih => exact ih (ok.step _ h)

theorem follows_exists (s : Ledger.State U) (c : U → Home U) (rs : List (Request U)) :
    ∃ out, Follows s c rs out := by
  induction rs generalizing s c with
  | nil => exact ⟨_,.nil s c⟩
  | cons u rs ih =>
    obtain ⟨v,h⟩ := supply_exists s.hist (Ledger.plan s u)
    obtain ⟨out,tail⟩ := ih (Ledger.step s u) (advance c v (Ledger.plan s u))
    exact ⟨out,.cons h tail⟩

theorem valid_run (anchor : U) (rs : List (Request U)) :
    ∃ c, Valid (Ledger.run (Ledger.init anchor) rs) c :=
  (follows_exists (Ledger.init anchor) (fun _ ↦ blank U) rs).imp
    (fun _ h ↦ h.valid (started anchor))

end Proofs.BeeKEM.Variants.C1.Permit
