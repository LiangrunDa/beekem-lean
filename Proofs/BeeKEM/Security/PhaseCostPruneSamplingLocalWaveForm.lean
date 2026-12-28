module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingLocalWaveSend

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
open Timing (Checkpoint Suffix Through EntryLog)
open Pack.Feature.Recovery (since)
open Pack (beforeRow Serial)

namespace Wave

open Pack.Syntax (Form)

variable {m q B k : Nat} {G : Guide m B} {t : Trace m}
    {T : Type} {F : Form (User m)} {A : Game.Player (User m) T}

def test (G : Guide m B) (q k : Nat) (t : Trace m) : Bool :=
  !(Cost.check t.dag k t.log).value ||
    (List.finRange B).any fun i ↦ (G (grade t) i).check q k t

theorem test_iff (len : t.log.length ≤ q+1) (serial : Serial 1 t.log) :
    test G q k t = true ↔ (BeePred t.dag k t.log → ∃ i, (G (grade t) i).Fits q k t) := by
  simp only [test,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Cost.check_iff,
    List.any_eq_true,List.mem_finRange,true_and,check_iff _ len serial]
  tauto

def verify (G : Guide m B) (q k : Nat) (F : Form (User m)) : Bool :=
  F.records.all (test G q k)

def Allows (G : Guide m B) (q k : Nat) (A : Game.Player (User m) T) : Prop :=
  ∀ init rs b, Renew.BranchRule.Route (A init) rs b → test G q k (replay none b rs) = true

theorem approve (ok : verify G q k F = true) (shape : F.Allows A) : Allows G q k A := by
  intro init rs b path
  obtain ⟨i,hit⟩ := shape init
  exact List.all_eq_true.mp ok _ (List.mem_flatMap.mpr
    ⟨i,List.mem_finRange i,recorded hit path⟩)

theorem verify_iff (T : Type) [Nonempty T] : verify G q k F = true ↔
    ∀ A : Game.Player (User m) T, F.Allows A → Allows G q k A := by
  refine ⟨fun h _ ↦ approve h,?_⟩
  intro ok
  obtain ⟨y⟩ := ‹Nonempty T›
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp ht
  obtain ⟨rs,allowed,eq⟩ := retrieve (T := T) hit
  have permit := ok (fun _ ↦ Pack.Syntax.linear t.guess rs)
    (fun _ ↦ ⟨i,allowed⟩) y rs t.guess (linear_route y _ _)
  rwa [eq] at permit

end Wave

variable {P : Nat → Suite} {bits m q h N : Nat → Nat}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Derived.Actors P bits m q}

variable (lim : ∀ z tags, Game.QueryBound (X z tags) (q z+1))
include lim

theorem Waves.of_paths {r : Nat}
    (ok : ∀ z k : Nat, 1 ≤ k → ∃ G : Guide (m z) (r+2), ∀ tags,
      Wave.Allows G (q z) k (X z tags)) :
    Waves hh K e f X := by
  refine ⟨r,fun z k hk ↦ ?_⟩
  obtain ⟨G,good⟩ := ok z k hk
  refine ⟨G,?_⟩
  rintro _ ⟨win,ω,b,rfl⟩
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let A := X z (Derived.tags ω.1)
  let w := fun _ : Nat ↦ b
  obtain ⟨init,rs,bit,path,eq⟩ := actual D (f z) k w ω A
  have verified := good (Derived.tags ω.1) init rs bit path
  rw [← eq] at verified
  exact (Wave.test_iff ((lim z _).length (D.derived (f z)).game k w ω)
    (Pack.serial_derived D (f z) A k w ω)).mp verified win.1

theorem Waves.of_forms {r : Nat}
    (ok : ∀ z k : Nat, 1 ≤ k → ∃ G : Guide (m z) (r+2), ∀ tags,
      ∃ F : Pack.Syntax.Form (User (m z)), F.Allows (X z tags) ∧ Wave.verify G (q z) k F = true) :
    Waves hh K e f X := by
  apply Waves.of_paths lim (r := r)
  intro z k hk
  obtain ⟨G,good⟩ := ok z k hk
  refine ⟨G,fun tags ↦ ?_⟩
  obtain ⟨_,shape,done⟩ := good tags
  exact Wave.approve done shape

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home
