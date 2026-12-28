module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckFamily
public import Proofs.BeeKEM.Security.CommonPackSyntaxList

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Check

namespace Eval

open Pack.Syntax

variable {U : Type} {P : Suite} {m q : Nat}

def ids (s : View) : List Nat :=
  (List.range (nextId s)).filter fun j ↦ decide (j ∈ s)

theorem listed (s : View) : (ids s).toFinset = s := by
  ext j
  simp only [ids,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact and_iff_right_of_imp lt_nextId

theorem ordered (s : View) : (ids s).SortedLT :=
  List.sortedLT_iff_pairwise.mpr (List.pairwise_lt_range.filter _)

theorem ids_eq (s : View) : ids s = s.sort := by
  simpa only [listed] using (ordered s).sort_toFinset.symm

theorem reverse_eq (s : View) : (ids s).reverse = s.sort (· ≥ ·) := by
  simpa only [List.toFinset_reverse,listed] using (ordered s).reverse.sort_toFinset.symm

variable [DecidableEq U]

def view (N : Network U P) : Nat → View → Tree U P
  | 0, _ => .createGroup N.creator N.initial
  | d+1, s =>
    if hs : s.Nonempty then
      let t := view N d (N.dag.prior s)
      let i := s.max' hs
      if s = N.dag.atEvent i then (N.msg i).apply t
      else Batch.merge t ((ids (N.dag.batch s)).map N.msg)
    else .createGroup N.creator N.initial

theorem view_eq (N : Network U P) {d : Nat} (s : View) (le : s.card ≤ d) :
    view N d s = N.materialize s := by
  induction d generalizing s with
  | zero =>
    rw [Finset.card_eq_zero.mp (show s.card = 0 by omega),Network.start]
    rfl
  | succ d ih =>
    rw [view,Network.materialize]
    by_cases hs : s.Nonempty
    · have lt := Finset.card_lt_card (N.dag.prior_lt hs)
      rw [dite_eq_left hs,dite_eq_left hs,ih _ (by omega),ids_eq]
      rfl
    rw [dite_eq_right hs,dite_eq_right hs]

def materialize (N : Network U P) (s : View) := view N s.card s

theorem materialize_eq (N : Network U P) (s : View) :
    materialize N s = N.materialize s := view_eq N s le_rfl

def replay (g : DAG) (qs : List (Query U)) (c : Nat) : Nat → View → Roster.Tags U
  | 0, _ => Roster.start g qs c
  | d+1, s =>
    if s.Nonempty then Roster.batch qs (replay g qs c d (g.prior s)) (ids (g.batch s))
    else Roster.start g qs c

theorem replay_eq (g : DAG) (qs : List (Query U)) (c : Nat) {d : Nat} (s : View)
    (le : s.card ≤ d) : replay g qs c d s = Roster.replay g qs c s := by
  induction d generalizing s with
  | zero =>
    rw [Finset.card_eq_zero.mp (show s.card = 0 by omega),Roster.replay,
      dite_eq_right (Finset.not_nonempty_empty)]
    rfl
  | succ d ih =>
    rw [replay,Roster.replay]
    by_cases hs : s.Nonempty
    · have lt := Finset.card_lt_card (g.prior_lt hs)
      rw [ite_eq_left hs,dite_eq_left hs,ih _ (by omega),ids_eq]
    rw [ite_eq_right hs,dite_eq_right hs]

def root (g : DAG) (qs : List (Query U)) (c : Nat) (x : U) : Option (Option Nat) :=
  (replay g qs c (g.past c).card (g.past c) x).map (Roster.entry qs)

theorem root_eq (g : DAG) (qs : List (Query U)) (c : Nat) (x : U) :
    root g qs c x = Roster.source g qs c x := by
  rw [root,replay_eq _ _ _ _ le_rfl]
  rfl

variable (g : Public.Group U P) (u : U) (c : Nat)

def index : Option Nat :=
  if g.base u < c then (ids (g.seen.filter fun i ↦ g.author i = u))[c - g.base u - 1]?
  else none

theorem index_eq : index g u c = g.index u c := by
  unfold index Public.Group.index Public.Group.sent
  rw [← reverse_eq,List.reverse_reverse]

def invited (i : Nat) : Bool :=
  match g.net.msg i with
  | .add y _ => decide (u = y) && decide (∀ j ∈ g.net.dag.past i,
      ((materialize g.net (g.net.dag.atEvent j)).key u).isSome = true → j ∈ g.inbox u)
  | _ => false

theorem invited_eq (i : Nat) : invited g u i = g.invited u i := by
  simp only [invited,Public.Group.invited,materialize_eq]
  cases g.net.msg i <;> rfl

def ready (i : Nat) : Bool :=
  decide (i ∉ g.inbox u) &&
  ((materialize g.net (g.merge u i u)).key u).isSome &&
  (decide (g.net.dag.past i ⊆ g.inbox u) || invited g u i)

theorem ready_eq (i : Nat) : ready g u i = g.ready u i := by
  rw [ready,materialize_eq,invited_eq]
  rfl

def delivery (x : U) : Public.Change U P :=
  match index g u c with
  | none => Public.denied (some g)
  | some i =>
    if hi : i ∈ g.seen then
      if ready g x i then
        let next := g.receive x i hi
        ⟨some next, .delivered i, i, next.inbox x, false⟩
      else Public.denied (some g)
    else Public.denied (some g)

theorem delivery_eq (x : U) : delivery g u c x = g.deliver u c x := by
  simp only [delivery,Public.Group.deliver,index_eq,ready_eq]
  cases g.index u c <;> rfl

def step (s : Pack.Syntax.State U) : Request U → Pack.Syntax.Answer U
  | .challenge a k | .reveal a k =>
    ⟨s,(),(s.bind fun b ↦ index b a k).getD 0,s.elim ∅ Public.Group.seen,false⟩
  | .deliver a k x => match s with
    | some b => result (delivery b a k x)
    | none => Pack.Syntax.denied none
  | .add a x => match s with
    | some b =>
      let t := materialize b.net (b.inbox a)
      if (t.key a).isSome && (t.key x).isNone then result (b.issue a (.add x ()))
      else Pack.Syntax.denied s
    | none => Pack.Syntax.denied none
  | .remove a x => match s with
    | some b =>
      let t := materialize b.net (b.inbox a)
      if (t.key a).isSome && (t.key x).isSome && decide (a ≠ x) then
        result (b.issue a (.remove x []))
      else Pack.Syntax.denied s
    | none => Pack.Syntax.denied none
  | .update a => match s with
    | some b =>
      if ((materialize b.net (b.inbox a)).key a).isSome then
        result (b.issue a (.update a ⟨(),[]⟩ []))
      else Pack.Syntax.denied s
    | none => Pack.Syntax.denied none
  | r => Pack.Syntax.ordinary s r

theorem step_eq (s : Pack.Syntax.State U) (r : Request U) : step s r = Pack.Syntax.step s r := by
  cases s <;> cases r <;>
    simp only [step,Pack.Syntax.step,index_eq,materialize_eq,delivery_eq] <;> rfl

end Eval

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
