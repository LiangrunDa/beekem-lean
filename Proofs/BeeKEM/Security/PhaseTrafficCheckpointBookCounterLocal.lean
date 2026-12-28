module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterFamily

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

namespace Counter

namespace Local

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

structure State where
  asked : View
  eligible : View

def initial (q : Nat) : State := ⟨∅,Finset.Icc 1 (q+1)⟩

def State.Sound (s : State) := s.asked ⊆ s.eligible

inductive Notice
  | check (pass : Bool)
  | read (op : Nat) (active : Bool)
  | limit (seen : View) (ordered : Bool)

namespace Notice

def accepts (s : State) : Notice → Bool
  | .check pass => pass
  | .read e active => active && decide (e ∈ s.eligible)
  | .limit seen ordered => ordered && decide (s.asked ⊆ seen)

def step (s : State) : Notice → State
  | .check _ => s
  | .read e _ => ⟨insert e s.asked,s.eligible⟩
  | .limit seen _ => ⟨s.asked,s.eligible ∩ seen⟩

variable {a : Notice} {s : State}

theorem grows : s.asked ⊆ (a.step s).asked ∧ (a.step s).eligible ⊆ s.eligible := by
  cases a with
  | check => exact ⟨le_rfl,le_rfl⟩
  | read => exact ⟨Finset.subset_insert ..,le_rfl⟩
  | limit => exact ⟨le_rfl,Finset.inter_subset_left⟩

theorem sound (h : s.Sound) (ok : a.accepts s = true) : (a.step s).Sound := by
  cases a with
  | check => exact h
  | read =>
    simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact Finset.insert_subset ok.2 h
  | limit =>
    simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact fun e he ↦ Finset.mem_inter.mpr ⟨h he,ok.2 he⟩

end Notice

def free (F : Feature m q 2) (early : User m → Bool) (pre : List (Query (User m)))
    (x : User m) (l : View) : Bool :=
  early x && decide (∀ j : Wide.Slot q, j.val+1 ∈ l → (x,j.val+1) ∈ Scan.updates pre →
    F.get j (throughRow j pre) ≠ 1)

theorem free_iff {l : View} :
    free F early qs x l = true ↔ early x = true ∧ ∀ j : Wide.Slot q, j.val+1 ∈ l →
      Query.update x (j.val+1) ∈ qs → F.get j (throughRow j qs) ≠ 1 := by
  simp only [free,Bool.and_eq_true,decide_eq_true_eq,Scan.mem_updates]

def notice (F : Feature m q 2) (early : User m → Bool)
    (pre : List (Query (User m))) (r : Query (User m)) : Notice :=
  let xs := pre ++ [r]
  match r with
  | .update x e => .check (decide (∀ i : Wide.Slot q, e = i.val+1 → F.get i xs = 1 →
      Check.Eval.pending F early xs i x = true))
  | .challenge _ _ e =>
    if e ∈ Scan.points xs then
      .read e (decide (∀ i : Wide.Slot q, e = i.val+1 → F.get i (throughRow i xs) = 1))
    else .check true
  | .compromise x l =>
    if free F early pre x l then .check true
    else .limit l (decide (early x ≠ true → Traffic.inOrder pre l x = true))
  | _ => .check true

variable {p a : State} {r₁ : Query (User m)}

structure Valid (F : Feature m q 2) (early : User m → Bool)
    (xs : List (Query (User m))) (s : State) : Prop where
  sound : s.Sound
  localStep : ∀ pre r post, xs = pre ++ r :: post →
    let cmd := notice F early pre r
    ∃ a : State, cmd.accepts a = true ∧ (cmd.step a).asked ⊆ s.asked ∧
      s.eligible ⊆ (cmd.step a).eligible

theorem start : Valid F early [] (initial q) := by
  refine ⟨Finset.empty_subset _,?_⟩
  intro pre r post eq
  simp at eq

theorem Valid.extend (old : Valid F early qs p)
    (ok : (notice F early qs r₁).accepts p = true) :
    Valid F early (qs ++ [r₁]) ((notice F early qs r₁).step p) := by
  refine ⟨Notice.sound old.sound ok,?_⟩
  intro pre r post eq
  induction post using List.reverseRecOn with
  | nil =>
    obtain ⟨rfl,same⟩ := List.append_inj eq (by
      have h := congrArg List.length eq
      simp at h ⊢
      omega)
    obtain rfl := (List.cons.inj same).1
    exact ⟨p,ok,le_rfl,le_rfl⟩
  | append_singleton rest b _ =>
    rw [← List.cons_append,← List.append_assoc] at eq
    obtain ⟨prior,_⟩ := List.append_inj eq (by
      have h := congrArg List.length eq
      simp at h ⊢
      omega)
    obtain ⟨a,passed,lower,upper⟩ := old.localStep pre r rest prior
    have side := Notice.grows (s := p) (a := notice F early qs r₁)
    exact ⟨a,passed,lower.trans side.1,side.2.trans upper⟩

end Local

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
