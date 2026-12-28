module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingLocalPrograms
public import Proofs.BeeKEM.Security.PhaseRenewBranchPaths

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home

open IdealSecret Wide Wide.Select Wide.Select.Common Batch.Path
open SingleChallenge
open Pack (Feature Online throughRow)
open HeldOut (Trace)
open Phase.Auto (Cuts)
open Cost (Tick)
open Pack.Feature.Recovery (feature)
open Wide.Select.Meter (Actor)
open Pack.Syntax (Form)

variable {m n k B : Nat} {s : Pack.Syntax.State (User m)} {R : Menu m B}
    {P : Suite} {Ω T : Type} {F : Form (User m)}
    {a : Strategy (User m) T} {t : Trace m}
    {b : Bool} {rs : List (Request (User m))}

def replay (s : Pack.Syntax.State (User m)) (b : Bool) : List (Request (User m)) → Trace m
  | [] => ⟨Pack.Syntax.dag s,[],b,false⟩
  | r :: tail =>
    let a := Pack.Syntax.step s r
    (replay a.state b tail).record r a

theorem fixed (I : Public.Inputs (User m) P) (out : Public.Root (User m) P → Bits n)
    (p : ReadTree.Policy (Bits n)) (k : Nat) (z : Public.State (User m) P)
    (j : Nat) (save : Trace m → Trace m) (b : Bool) (rs : List (Request (User m))) :
    ((I.script k z j save (Pack.Syntax.linear b rs)).fill out).eval p =
      save (replay (Pack.Syntax.state z) b rs) := by
  induction rs generalizing z j save with
  | nil =>
    rw [replay,Pack.Syntax.dag_project]
    rfl
  | cons r rs ih =>
    rw [Pack.Syntax.linear,Public.Inputs.script,replay]
    dsimp only
    obtain ⟨_,eq⟩ := Pack.Syntax.reading_branch out p r j (I.plain k z r)
      (fun _ ↦ I.script k (I.plain k z r).state (j+r.cost)
        (fun t ↦ save (t.record r (I.plain k z r))) (Pack.Syntax.linear b rs))
    rw [Pack.Syntax.next I k r z,Pack.Syntax.actual_record I k]
    exact eq.trans (ih _ _ _)

theorem actual (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (w : Nat → Bool) (ω : Coins Ω (Bits n)) (A : Wide.Player P n m) :
    ∃ init rs b, Renew.BranchRule.Route (A init) rs b ∧
      Public.visible ((D.derived f).game.run A k w ω) = replay none b rs := by
  obtain ⟨rs,b,path,same⟩ := Renew.BranchRule.run_route (D.derived f).game A k ω w
  refine ⟨_,rs,b,path,?_⟩
  rw [same,D.derived_tree]
  exact fixed _ _ _ _ (none,∅) 0 id b rs

def pass (R : Menu m B) (k : Nat) (t : Trace m) : Bool :=
  !(Cost.check t.dag k t.log).value ||
    (List.finRange B).any fun i ↦ Renew.verify (R (grade t) i) t.dag t.log

theorem pass_iff : pass R k t = true ↔
    (BeePred t.dag k t.log → ∃ i, Renew.Trace (R (grade t) i) t.dag t.log) := by
  simp only [pass,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Cost.check_iff,
    List.any_eq_true,List.mem_finRange,true_and,Renew.verify_iff]
  tauto

def Allows (R : Menu m B) (k : Nat) (A : Game.Player (User m) T) : Prop :=
  ∀ init rs b, Renew.BranchRule.Route (A init) rs b → pass R k (replay none b rs) = true

theorem Allows.trace {A : Wide.Player P n m} (ok : Allows R k A)
    (D : Data (User m) Ω P n) (f : Transform Ω n) (w : Nat → Bool) (ω : Coins Ω (Bits n)) :
    let t := Public.visible ((D.derived f).game.run A k w ω)
    BeePred t.dag k t.log → ∃ i, Renew.Trace (R (grade t) i) t.dag t.log := by
  obtain ⟨init,rs,b,path,eq⟩ := actual D f k w ω A
  rw [eq]
  exact pass_iff.mp (ok init rs b path)

def verify (R : Menu m B) (k : Nat) (F : Form (User m)) :=
  F.records.all (pass R k)

theorem recorded {bch : Pack.Syntax.Branch (User m)} (hit : bch.Allows a) (path : Renew.BranchRule.Route a rs b) :
    replay s b rs ∈ bch.records s := by
  induction path generalizing s bch with
  | done =>
    cases bch with
    | stop =>
      rw [Pack.Syntax.Branch.Allows] at hit
      subst_vars
      exact List.mem_singleton_self _
    | ask => contradiction
  | ask y rest ih =>
    cases bch with
    | stop => contradiction
    | ask r n bs =>
      obtain ⟨rfl,cont⟩ := hit
      obtain ⟨i,hi⟩ := cont y
      rw [Pack.Syntax.Branch.records]
      exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨_,ih hi,rfl⟩⟩

theorem approve {A : Game.Player (User m) T} (ok : verify R k F = true) (shape : F.Allows A) :
    Allows R k A := by
  intro init rs b path
  obtain ⟨i,hit⟩ := shape init
  exact List.all_eq_true.mp ok _ (List.mem_flatMap.mpr
    ⟨i,List.mem_finRange i,recorded hit path⟩)

theorem retrieve {bch : Pack.Syntax.Branch (User m)}
    (hit : t ∈ bch.records s) :
    ∃ rs, bch.Allows (Pack.Syntax.linear (R := T) t.guess rs) ∧ replay s t.guess rs = t := by
  induction bch generalizing t s with
  | stop =>
    rw [Pack.Syntax.Branch.records,List.mem_singleton] at hit
    subst t
    exact ⟨[],rfl,rfl⟩
  | ask r _ _ ih =>
    rw [Pack.Syntax.Branch.records] at hit
    obtain ⟨i,_,here⟩ := List.mem_flatMap.mp hit
    obtain ⟨w,mem,rfl⟩ := List.mem_map.mp here
    obtain ⟨rs,allowed,eq⟩ := ih i mem
    refine ⟨r :: rs,⟨rfl,fun _ ↦ ⟨i,allowed⟩⟩,?_⟩
    rw [replay]
    exact congrArg (fun a : Trace m ↦ a.record r (Pack.Syntax.step s r)) eq

theorem linear_route (x : T) (rs : List (Request (User m))) (b : Bool) :
    Renew.BranchRule.Route (Pack.Syntax.linear (R := T) b rs) rs b := by
  induction rs with
  | nil => exact .done b
  | cons r rs ih => exact .ask x ih

theorem verify_iff (T : Type) [Nonempty T] : verify R k F = true ↔
    ∀ A : Game.Player (User m) T, F.Allows A → Allows R k A := by
  refine ⟨fun h _ ↦ approve h,?_⟩
  intro ok
  obtain ⟨y⟩ := ‹Nonempty T›
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp ht
  obtain ⟨rs,allowed,eq⟩ := retrieve (T := T) hit
  have permit := ok (fun _ ↦ Pack.Syntax.linear t.guess rs)
    (fun _ ↦ ⟨i,allowed⟩) y rs t.guess (linear_route y rs t.guess)
  rw [eq] at permit
  exact permit

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home
