module

public import Proofs.BeeKEMVariants.D1.Protocol.Permit

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Permit

open Security

variable {U : Type} [DecidableEq U] {g h : History U} {s t : View}
    {i j : Nat} {a x y creator : U} {e : Event U} {st : Ledger.State U}
    {r : Request U}

def Good (g : History U) : Prop :=
  ∀ i ∈ g.seen, ∀ a x, g.event i = .grant a x →
    a ≠ x ∧ Active g.dag g.event (g.dag.past i) a ∧ ¬ Active g.dag g.event (g.dag.past i) x

private theorem grant_issued (ok : Roster.Permit g creator r (.grant a x)) :
    a ≠ x ∧ Active g.dag g.event (g.inbox a) a ∧ ¬ Active g.dag g.event (g.inbox a) x := by
  cases r with
  | add u y =>
    obtain ⟨yes,no,ne,eq⟩ := Policy.grant_iff.mp ok
    cases eq
    exact ⟨ne,yes,no⟩
  | remove u y => cases (Policy.remove_iff.mp ok).2.2.2
  | update u => cases Policy.update_row ok
  | _ => cases ok

theorem Good.publish (well : Good g) (ok : Roster.Permit g creator r e) :
    Good (g.publish e) := by
  intro i hi a x ev
  have ext := g.publish_extends e
  rcases Finset.mem_insert.mp hi with rfl | old
  · rw [History.publish_event] at ev
    subst e
    rw [History.publish_past, Event.author, ext.active (g.sub a), ext.active (g.sub a)]
    exact grant_issued ok
  rw [ext.event i old] at ev
  rw [ext.past i old, ext.active (g.closed i old), ext.active (g.closed i old)]
  exact well i old a x ev

theorem Good.live_iff (well : Good g) (hi : i ∈ g.seen) (ev : g.event i = .grant a x)
    (mem : i ∈ t) (past : g.dag.past i ⊆ t) :
    Policy.live g.dag g.event t x i = true ↔
      Policy.active g.dag g.event t a = true ∧ Policy.active g.dag g.event t x = false ∧
      saved g.event t a x = saved g.event (g.dag.past i) a x := by
  obtain ⟨ne, yes, no⟩ := well i hi a x ev
  have f := fresh_iff (x := x) past
  rw [ev, Event.author] at f
  simp only [Policy.live, Bool.and_eq_true, Bool.not_eq_true', f, ev, mem,
    Event.author, Policy.invited, decide_eq_true_eq, and_iff_right ne, Policy.active_iff.mpr yes,
    Policy.inactive_iff.mpr no, true_and, and_assoc]

def Last (g : History U) (a x : U) : Option Stamp → Prop
  | none => ∀ i ∈ g.seen, g.event i ≠ .grant a x
  | some label => ∃ i ∈ g.seen, g.event i = .grant a x ∧
      label = saved g.event (g.dag.past i) a x ∧
      ∀ j ∈ g.seen, g.event j = .grant a x → j = i ∨ j ∈ g.dag.past i

def save (c : Tally U) (ls : U → Option Stamp) : Event U → U → Option Stamp
  | .grant a x => Function.update ls x (some (stamp (c.get a) (c.get x)))
  | _ => ls

variable {slot : Option Stamp}

theorem Last.other (old : Last g a x slot) (ne : e ≠ .grant a x) :
    Last (g.publish e) a x slot := by
  have ext := g.publish_extends e
  have before (j) (hi : j ∈ (g.publish e).seen) (ev : (g.publish e).event j = .grant a x) :
      j ∈ g.seen ∧ g.event j = .grant a x := by
    rcases Finset.mem_insert.mp hi with rfl | hj
    · rw [History.publish_event] at ev
      exact (ne ev).elim
    exact ⟨hj,(ext.event j hj).symm.trans ev⟩
  cases slot with
  | none =>
    intro j hj ev
    have b := before j hj ev
    exact old j b.1 b.2
  | some label =>
    obtain ⟨i,hi,ev,eq,final⟩ := old
    refine ⟨i,ext.seen hi,(ext.event i hi).trans ev,?_,?_⟩
    · rw [ext.past i hi, saved_stable ext (g.closed i hi), eq]
    intro j hj hit
    have b := before j hj hit
    rw [ext.past i hi]
    exact final j b.1 b.2

theorem Last.write (g : History U) (a x : U) :
    Last (g.publish (.grant a x)) a x (some (saved g.event (g.inbox a) a x)) := by
  have ext := g.publish_extends (.grant a x)
  refine ⟨g.rank,Finset.mem_insert_self ..,History.publish_event ..,?_,?_⟩
  · rw [History.publish_past, Event.author, saved_stable ext (g.sub _)]
  intro j hj ev
  rcases Finset.mem_insert.mp hj with rfl | mem
  · exact .inl rfl
  rw [ext.event j mem] at ev
  have seen := g.mine j mem
  rw [ev, Event.author] at seen
  exact .inr (by rw [History.publish_past]; exact seen)

theorem Last.publish {ls : U → Option Stamp} (old : ∀ x, Last g e.author x (ls x)) (x : U) :
    Last (g.publish e) e.author x
      (save (totals g.event (g.inbox e.author)) ls e x) := by
  cases e with
  | grant a y =>
    by_cases eq : x = y
    · subst x
      rw [save, Function.update_self]
      exact Last.write g a y
    rw [save, Function.update_of_ne eq]
    exact (old x).other (by intro he; cases he; exact eq rfl)
  | _ => exact (old x).other (by intro h; cases h)

def revokes (yes no : Bool) (now : Stamp) (old : Option Stamp) : Bool :=
  yes && !no && decide (old = some now)

omit [DecidableEq U] in
private theorem author_mem (hi : i ∈ g.seen) (hit : g.event i = .grant a x) :
    i ∈ g.inbox a := by
  have mem := g.mine i hi
  rw [hit, Event.author] at mem
  exact mem

theorem Last.revoke (well : Good g) (ok : Last g a x slot) :
    revokes (Policy.active g.dag g.event (g.inbox a) a)
      (Policy.active g.dag g.event (g.inbox a) x)
      (saved g.event (g.inbox a) a x) slot =
      Policy.revocable g.dag g.event (g.inbox a) a x := by
  rw [Bool.eq_iff_iff, Policy.revocable_iff]
  simp only [revokes, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ha,hx⟩, rfl⟩
    obtain ⟨i,hi,ev,eq,_⟩ := ok
    have mem := author_mem hi ev
    exact ⟨i,Policy.live_iff.mp ((well.live_iff hi ev mem ((g.localClosed a) i mem)).mpr
      ⟨ha,hx,eq⟩), by rw [ev]; rfl⟩

  rintro ⟨j, auth, who⟩
  have hj := g.sub a auth.known
  have gj : g.event j = .grant a x := auth.grant.trans (by rw [who])
  have yes := auth.sponsor
  rw [who] at yes
  refine ⟨⟨Policy.active_iff.mpr yes,Policy.inactive_iff.mpr auth.waiting⟩,?_⟩
  cases slot with
  | none => exact (ok j hj gj).elim
  | some label =>
    obtain ⟨i,hi,ev,eq,final⟩ := ok
    have later : g.dag.past j ⊆ g.dag.past i := by
      rcases final j hj gj with rfl | prev
      · exact Finset.Subset.refl _
      exact g.dag.trans prev
    have fresh : Policy.fresh g.dag g.event (g.inbox a) x i = true := by
      rw [Policy.fresh, decide_eq_true_eq]
      intro k mem hit
      rw [ev, Event.author, Policy.joined_iff, Policy.removed_iff, Policy.removed_iff] at hit
      exact later (auth.newer k mem (by rw [who]; exact hit))
    have now := (fresh_iff ((g.localClosed a) i (author_mem hi ev))).mp fresh
    rw [ev, Event.author] at now
    exact congrArg some (eq.trans now.symm)

end Proofs.BeeKEM.Variants.C1.Permit
