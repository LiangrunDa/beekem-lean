module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryCheck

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

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Recovery

namespace Quick

open Pack.Syntax
open Check.Eval (ids ids_eq index index_eq)
variable {U : Type} {P : Suite} [DecidableEq U]

def eligible (g : DAG) (s : View) (k : Nat) : Bool :=
  decide (∀ j ∈ s, k ≤ j → ∀ i ∈ s, i < k → i ∈ g.past j)

def cut (g : DAG) (s : View) : Nat :=
  ((ids s).reverse.find? (eligible g s)).getD 0

theorem eligible_iff {g : DAG} {s : View} {k : Nat} :
    k ∈ g.cuts s ↔ k ∈ (ids s).reverse ∧ eligible g s k = true := by
  simp only [DAG.cuts,Finset.mem_filter,eligible,decide_eq_true_eq,List.mem_reverse,
    ids_eq,Finset.mem_sort]
  exact and_congr Iff.rfl ⟨fun h j hj le i hi lt ↦ h i hi j hj lt le,
    fun h i hi j hj lt le ↦ h j hj le i hi lt⟩

theorem cut_eq (g : DAG) (s : View) : cut g s = g.cut s := by
  by_cases hs : s.Nonempty
  · obtain ⟨here,good⟩ := eligible_iff.mp (g.cut_mem hs)
    rw [cut]
    cases he : (ids s).reverse.find? (eligible g s) with
    | none => exact (List.find?_eq_none.mp he _ here good).elim
    | some j =>
      obtain ⟨ok,pre,post,eq,no⟩ := List.find?_eq_some_iff_append.mp he
      change j = g.cut s
      apply le_antisymm
      · rw [DAG.cut,dite_eq_left hs]
        exact Finset.le_max' _ _ (eligible_iff.mpr ⟨List.mem_of_find?_eq_some he,ok⟩)
      have sort := List.sortedGT_iff_pairwise.mp (Check.Eval.ordered s).reverse
      rw [eq] at here sort
      rcases List.mem_append.mp here with hit | hit
      · simpa only [good,Bool.not_true,Bool.false_eq_true] using no _ hit
      rcases List.mem_cons.mp hit with eq | mem
      · exact eq.le
      exact (List.pairwise_cons.mp (List.pairwise_append.mp sort).2.1).1 _ mem |>.le
  rw [Finset.not_nonempty_iff_eq_empty.mp hs]
  simp [cut,ids_eq,DAG.cut]

def prior (g : DAG) (s : View) : View := s.filter (· < cut g s)
def batch (g : DAG) (s : View) : View := s.filter (cut g s ≤ ·)

theorem prior_eq (g : DAG) (s : View) : prior g s = g.prior s := by
  rw [prior,cut_eq]
  rfl

theorem batch_eq (g : DAG) (s : View) : batch g s = g.batch s := by
  rw [batch,cut_eq]
  rfl

def view (N : Network U P) : Nat → View → Tree U P
  | 0, _ => .createGroup N.creator N.initial
  | d+1, s =>
    if hs : s.Nonempty then
      let i := s.max' hs
      if s = N.dag.atEvent i then (N.msg i).apply (view N d (N.dag.past i))
      else Batch.merge (view N d (prior N.dag s)) ((ids (batch N.dag s)).map N.msg)
    else .createGroup N.creator N.initial

theorem view_eq (N : Network U P) {d : Nat} (s : View) (le : s.card ≤ d) :
    view N d s = N.materialize s := by
  induction d generalizing s with
  | zero =>
    rw [Finset.card_eq_zero.mp (show s.card = 0 by omega),Network.start]
    rfl
  | succ d ih =>
    rw [view]
    by_cases hs : s.Nonempty
    · have lt := Finset.card_lt_card (N.dag.prior_lt hs)
      rw [dite_eq_left hs]
      dsimp only
      split
      · rename_i eq
        have small := N.dag.prior_event (s.max' hs)
        have same : N.dag.prior s = N.dag.past (s.max' hs) :=
          (congrArg N.dag.prior eq).trans small
        rw [← same,ih _ (by omega),same]
        exact ((congrArg N.materialize eq).trans (N.at_event _)).symm
      rename_i neq
      rw [prior_eq,batch_eq,Network.materialize,dite_eq_left hs,ih _ (by omega),ids_eq]
      exact (ite_eq_right neq).symm
    rw [dite_eq_right hs,Network.materialize,dite_eq_right hs]

def materialize (N : Network U P) (s : View) := view N s.card s

theorem materialize_eq (N : Network U P) (s : View) :
    materialize N s = N.materialize s := view_eq N s le_rfl

variable (g : Public.Group U P) (u : U) (c : Nat)

def invited (i : Nat) : Bool :=
  match g.net.msg i with
  | .add y _ => decide (u = y) && decide (∀ j ∈ g.net.dag.past i,
      j ∉ g.inbox u → ((materialize g.net (g.net.dag.atEvent j)).key u).isSome ≠ true)
  | _ => false

theorem invited_eq (i : Nat) : invited g u i = g.invited u i := by
  simp only [invited,Public.Group.invited,materialize_eq]
  cases g.net.msg i <;> try rfl
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr Iff.rfl ⟨fun h j mem here ↦ Classical.byContradiction fun miss ↦ h j mem miss here,
    fun h j mem miss here ↦ miss (h j mem here)⟩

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

def run (s : Pack.Syntax.State U) : List (Request U) → Transcript U
  | [] => ⟨dag s,[],true,false⟩
  | r :: rs => (run (step s r).state rs).record r (step s r)

theorem run_eq (s : Pack.Syntax.State U) (rs : List (Request U)) :
    run s rs = Check.Eval.run s rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => rw [run,Check.Eval.run,ih,step_eq,Check.Eval.step_eq]

def replay (g : DAG) (qs : List (Query U)) (c : Nat) : Nat → View → Roster.Tags U
  | 0, _ => Roster.start g qs c
  | d+1, s =>
    if hs : s.Nonempty then
      let i := s.max' hs
      if s = g.atEvent i then Roster.push qs (replay g qs c d (g.past i)) i
      else Roster.batch qs (replay g qs c d (g.prior s)) (ids (g.batch s))
    else Roster.start g qs c

theorem replay_eq (g : DAG) (qs : List (Query U)) (c : Nat) {d : Nat} (s : View)
    (le : s.card ≤ d) : replay g qs c d s = Roster.replay g qs c s := by
  induction d generalizing s with
  | zero =>
    rw [Finset.card_eq_zero.mp (show s.card = 0 by omega),Roster.replay,
      dite_eq_right (Finset.not_nonempty_empty)]
    rfl
  | succ d ih =>
    rw [replay]
    by_cases hs : s.Nonempty
    · have lt := Finset.card_lt_card (g.prior_lt hs)
      rw [dite_eq_left hs]
      dsimp only
      split
      · rename_i eq
        have same : g.prior s = g.past (s.max' hs) :=
          (congrArg g.prior eq).trans (g.prior_event _)
        rw [← same,ih _ (by omega),same]
        exact ((congrArg (Roster.replay g qs c) eq).trans (Roster.replay_event ..)).symm
      rw [Roster.replay,dite_eq_left hs,ih _ (by omega),ids_eq]
    rw [dite_eq_right hs,Roster.replay,dite_eq_right hs]

def root (g : DAG) (qs : List (Query U)) (c : Nat) (x : U) : Option (Option Nat) :=
  (replay g qs c (g.past c).card (g.past c) x).map (Roster.entry qs)

theorem root_eq (g : DAG) (qs : List (Query U)) (c : Nat) (x : U) :
    root g qs c x = Check.Eval.root g qs c x := by
  rw [root,replay_eq _ _ _ _ le_rfl,Check.Eval.root_eq]
  rfl

variable {m q : Nat}
variable (read : DAG → List (Query (User m)) → Nat → User m → Option (Option Nat))

def live (t : Trace m) (d : Nat) (x : User m) : Bool :=
  (read t.dag t.log d x).isSome

def fresh (lo : Wide.Slot q) (early : User m → Bool) (t : Trace m) (d : Nat) (x : User m) : Bool :=
  ((!early x) && decide (read t.dag t.log d x = some none)) ||
  (Scan.updates t.log).any (fun p ↦ decide (p.1 = x ∧ p.2 ∈ t.dag.past d ∧ lo.val+1 ≤ p.2) &&
    ((!early x) || Audit.behind t.log (t.dag.past d) x p.2))

def sends (lo : Wide.Slot q) (early : User m → Bool) (t : Trace m) (i : Wide.Slot q) : Bool :=
  decide (lo ≤ i ∧ ∀ p ∈ Scan.updates t.log,
    p.2 ∈ t.dag.atEvent (i.val+1) → lo.val+1 ≤ p.2 →
      ∀ x, x ≠ p.1 → live read t p.2 x = true → fresh read lo early t p.2 x = true)

def test (lo : Wide.Slot q) (early : User m → Bool) (t : Trace m) : Bool :=
  decide (∀ i, Common.target (Common.all m) t.log i = true →
    sends read lo early t i = true ∧
    ∀ p ∈ Scan.leaks t.log, Audit.wallet lo early t i p.1 p.2 = true)

theorem test_eq (lo : Wide.Slot q) (early : User m → Bool) (t : Trace m) :
    test root lo early t = Audit.test lo early t := by
  have same : root (U := User m) = Check.Eval.root :=
    funext fun g ↦ funext fun qs ↦ funext fun c ↦ funext fun x ↦ root_eq g qs c x
  rw [same]
  rfl

end Quick

end Recovery

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
