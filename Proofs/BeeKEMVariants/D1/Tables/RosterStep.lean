module

public import Proofs.BeeKEMVariants.D1.Tables.RosterEdit

@[expose] public section

namespace BeeKEMVariants.Dynamic.HotRoster
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Threshold

variable {M i j : Nat} {g h : Variants.C1.History (Fin M)} {s : View}
    {x : Fin M} {idx : Range.Index}

def drops (g : Variants.C1.History (Fin M)) (s : View) (x : Fin M) :=
  (removals g.event s x).card

structure Item (M : Nat) where
  event : Variants.C1.Event (Fin M)
  slot : Nat
  past : Nat
  count : Nat
  tag : Nat

def item (g : Variants.C1.History (Fin M)) (s : View) (i : Nat) (e : Variants.C1.Event (Fin M)) :
    Item M :=
  ⟨e,i,size g.event s,drops g s e.author,tau g.dag g.event s e.author⟩

def incoming (g : Variants.C1.History (Fin M)) (i : Nat) :=
  item g (g.dag.past i) i (g.event i)

def localItem (g : Variants.C1.History (Fin M)) (e : Variants.C1.Event (Fin M)) :=
  item g (g.inbox e.author) g.rank e

def accept (idx : Range.Index) (ds : Fin M → Nat) (a : Item M) : Bool :=
  decide (ds a.event.author = a.count) && idx.ask a.tag

def plan (idx : Range.Index) (old : Fin M → Option Nat) (ds : Fin M → Nat) (a : Item M) :
    Edit M :=
  match a.event with
  | .join x => Edit.activate old x a.tag (accept idx ds a)
  | .remove _ x => Edit.remove old x
  | _ => .keep

def kept (idx : Range.Index) (xs : List (Key M)) (a : Item M) :=
  cut a.event.structural idx.n a.past xs

def step (idx : Range.Index) (old : Fin M → Option Nat) (ds : Fin M → Nat)
    (xs : List (Key M)) (a : Item M) : List (Key M) :=
  (plan idx old ds a).apply (kept idx xs a).1

def rekey (prev : Fin M → Nat) (a : Item M) (x : Fin M) :=
  if a.event.row = some x then a.slot else prev x

def recount (ds : Fin M → Nat) (a : Item M) (x : Fin M) :=
  if Boundary.target a.event = some x then ds x + 1 else ds x

theorem rekey_value (sub : s ⊆ g.seen) (hc : g.dag.Closed s) (known : i ∈ g.seen)
    (hi : i ∉ s) : rekey (last g s) (incoming g i) = last g (insert i s) := by
  funext y
  simp only [rekey,incoming,item,last,Roster.latest_insert sub hc known hi]
  by_cases h : (g.event i).row = some y <;> simp [h]

theorem recount_value (hi : i ∉ s) :
    recount (drops g s) (incoming g i) = drops g (insert i s) := by
  funext y
  exact (removal_count hi).symm

theorem plan_valid (rep : Range.Index.Represents g.dag g.event s idx) (a : Item M) :
    Edit.Valid (kept idx (rows g s) a).1 (plan idx (binding g s) (drops g s) a) := by
  have ok : Edit.Aligned (binding g s) (kept idx (rows g s) a).1 := by
    rw [kept,rep.count]
    exact aligned _ _
  unfold plan
  cases a.event with
  | join x => exact Edit.activate_valid ok _ _ _
  | remove y x => exact Edit.remove_valid _
  | _ => trivial

theorem accept_iff (rep : Range.Index.Represents g.dag g.event s idx)
    (hc : g.dag.Closed s) (hi : i ∉ s) (ready : g.dag.past i ⊆ s) (act : g.event i = .join x) :
    accept idx (drops g s) (incoming g i) = true ↔ Active g.dag g.event (insert i s) x := by
  rw [rep.join hc hi ready act]
  simp only [accept,drops,incoming,item,act,Event.author,Bool.and_eq_true,decide_eq_true_eq]

theorem kept_mem (rep : Range.Index.Represents g.dag g.event s idx) (k : Key M) :
    k ∈ (kept idx (rows g s) (incoming g i)).1 ↔
      (Active g.dag g.event s (user k) ∧ tau g.dag g.event s (user k) = stamp k) ∧
      ((g.event i).structural → stamp k ≤ size g.event (g.dag.past i)) := by
  rw [kept,rep.count,cut_mem,rows_mem]
  rfl

theorem after_mem (hc : g.dag.Closed s) (hi : i ∉ s) (ready : g.dag.past i ⊆ s) (k : Key M) :
    k ∈ rows g (insert i s) ↔
      Active g.dag g.event (insert i s) (user k) ∧ tau g.dag g.event s (user k) = stamp k := by
  rw [rows_mem]
  exact and_congr_right fun act ↦ by rw [stable_tau hc hi ready act]

theorem join_mem (rep : Range.Index.Represents g.dag g.event s idx) (hc : g.dag.Closed s)
    (hi : i ∉ s) (ready : g.dag.past i ⊆ s) (act : g.event i = .join x) (k : Key M) :
    k ∈ (Edit.activate (binding g s) x (incoming g i).tag
      (accept idx (drops g s) (incoming g i))).apply (kept idx (rows g s) (incoming g i)).1 ↔
    k ∈ rows g (insert i s) := by
  rw [Edit.activate_mem,kept_mem rep, accept_iff rep hc hi ready act,binding_none,
    key_eq_iff,after_mem hc hi ready]
  have visit (y : Fin M) : Active g.dag g.event (insert i s) y ↔
      (Active g.dag g.event s y ∨ x = y) ∧
      tau g.dag g.event s y ≤ size g.event (g.dag.past i) := by
    rw [active_next hc hi ready]
    simp [act,Event.structural,Boundary.target]
  have tag (now : Active g.dag g.event (insert i s) x) :
      (incoming g i).tag = tau g.dag g.event s x := by
    have eq := (joined_tau hc hi ready act now).symm.trans (stable_tau hc hi ready now)
    simpa only [incoming,item,act,Event.author] using eq
  have real : (g.event i).structural = true := by rw [act]; rfl
  simp only [real,true_implies]
  constructor
  · rintro (⟨⟨old,same⟩,le⟩ | ⟨now,_,eq,e⟩)
    · exact ⟨(visit _).mpr ⟨.inl old,same.trans_le le⟩,same⟩
    · rw [e]
      exact ⟨now,(eq.trans (tag now)).symm⟩
  rintro ⟨now,same⟩
  obtain ⟨ok,le⟩ := (visit _).mp now
  by_cases old : Active g.dag g.event s (user k)
  · exact .inl ⟨⟨old,same⟩,same.symm.trans_le le⟩
  obtain rfl := ok.resolve_left old
  exact .inr ⟨now,old,same.symm.trans (tag now).symm,rfl⟩

theorem step_value (rep : Range.Index.Represents g.dag g.event s idx) (hc : g.dag.Closed s)
    (hi : i ∉ s) (ready : g.dag.past i ⊆ s) :
    step idx (binding g s) (drops g s) (rows g s) (incoming g i) = rows g (insert i s) := by
  have ord := cut_sorted (g.event i).structural idx.n (size g.event (g.dag.past i)) (sorted g s)
  apply List.Pairwise.eq_of_mem_iff (Edit.sorted ord (plan_valid rep (incoming g i))) (sorted _ _)
  intro k
  have e : (incoming g i).event = g.event i := rfl
  change k ∈ (plan idx (binding g s) (drops g s) (incoming g i)).apply
      (kept idx (rows g s) (incoming g i)).1 ↔ _
  rw [plan,e]
  cases act : g.event i with
  | join x => exact join_mem rep hc hi ready act k
  | grant y x =>
    change k ∈ (kept idx (rows g s) (incoming g i)).1 ↔ _
    rw [kept_mem rep,after_mem hc hi ready,(Threshold.grant_iff act).1]
    simp [act,Event.structural]
  | update x =>
    change k ∈ (kept idx (rows g s) (incoming g i)).1 ↔ _
    rw [kept_mem rep,after_mem hc hi ready,Threshold.update_iff hc hi ready act]
    simp only [act,Event.structural,true_implies]
    exact ⟨fun ⟨⟨on,eq⟩,le⟩ ↦ ⟨⟨on,eq.trans_le le⟩,eq⟩,
      fun ⟨⟨on,le⟩,eq⟩ ↦ ⟨⟨on,eq⟩,eq.symm.trans_le le⟩⟩
  | remove y x =>
    change k ∈ (Edit.remove (binding g s) x).apply (kept idx (rows g s) (incoming g i)).1 ↔ _
    have alg : Edit.Aligned (binding g s) (kept idx (rows g s) (incoming g i)).1 := by
      rw [kept,rep.count]
      exact aligned _ _
    rw [Edit.remove_mem alg ord.nodup,kept_mem rep,after_mem hc hi ready,
      Threshold.remove_iff hc hi ready act]
    simp only [act,Event.structural,true_implies]
    exact ⟨fun ⟨⟨⟨on,eq⟩,le⟩,ne⟩ ↦ ⟨⟨on,eq.trans_le le,ne⟩,eq⟩,
      fun ⟨⟨on,le,ne⟩,eq⟩ ↦ ⟨⟨⟨on,eq⟩,eq.symm.trans_le le⟩,ne⟩⟩

theorem step_charge (idx : Range.Index) (old : Fin M → Option Nat)
    (ds : Fin M → Nat) (xs : List (Key M)) (a : Item M) :
    let n := (step idx old ds xs a).length
    (kept idx xs a).1.length ≤ n+1 ∧ (kept idx xs a).2 ≤ n+2 := by
  have len := ((plan idx old ds a).length (kept idx xs a).1).1
  exact ⟨len,(cut_reads _ _ _ _).trans (Nat.succ_le_succ len)⟩

theorem step_reads (rep : Range.Index.Represents g.dag g.event s idx) (hc : g.dag.Closed s)
    (hi : i ∉ s) (ready : g.dag.past i ⊆ s) :
    let xs := kept idx (rows g s) (incoming g i)
    let n := (Roster.roster g (insert i s)).card
    xs.1.length ≤ n+1 ∧ xs.2 ≤ n+2 := by
  simpa only [step_value rep hc hi ready, length_rows] using
    step_charge idx (binding g s) (drops g s) (rows g s) (incoming g i)

theorem listAt_value (rep : Range.Index.Represents g.dag g.event s idx) (sub : s ⊆ g.seen)
    (hc : g.dag.Closed s) (known : i ∈ g.seen) (hi : i ∉ s) (ready : g.dag.past i ⊆ s) :
    read (rekey (last g s) (incoming g i))
      (step idx (binding g s) (drops g s) (rows g s) (incoming g i)) =
        Stage.listAt g (insert i s) := by
  rw [rekey_value sub hc known hi,step_value rep hc hi ready,read_rows]

end BeeKEMVariants.Dynamic.HotRoster
