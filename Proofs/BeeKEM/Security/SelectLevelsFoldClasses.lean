module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShapeResult

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

structure Classes (u : Many.Test m q) where
  groups : Grouping m q
  part : Pinned.Choice groups → Many.Test m q
  sound : ∀ (j : Pinned.Choice groups) z k, 1 ≤ k → k ≤ q z+2 →
    ∀ (i : Slot (q z)) (t : Transcript (User (m z))), Timing.Actual t.dag t.log →
      Screen.Accept k i.val t → u z k i t → groups.part z k i t = j z → part j z k i t

namespace Classes

def free (m q : Nat → Nat) : Condition m q where
  rule _ _ := ⟨fun _ ↦ True,fun _ _ ↦ trivial⟩
  test := Spot.always m q
  eval _ _ _ := iff_of_true rfl trivial

variable (W : Classes u) (j : Pinned.Choice W.groups)

def division : Division (free m q) :=
  ⟨W.groups,fun _ ↦ free m q,fun _ _ _ _ _ _ _ _ yes _ ↦ yes⟩

theorem endpoint {U : Suite} {n : Nat} {Ω : Type} (w : Schedule q)
    (G : Data (User (m z)) Ω U n) (f : Transform Ω n) (B : Ω → Player U n (m z))
    (d : Target.Selectors m q) (bit : Bool) (ω : Coins Ω (Bits n))
    (before : Target.Before (d z) (B ω.1))
    (ok : let t := Endpoint.run G f B (w.win z) bit ω
          t.guess = true → Many.someSlot u z (w.win z) t) :
    let t := Endpoint.run G f
      (fun x ↦ EndFilter.wrap ((W.division.cell j d).run z (w.win z)) (B x)) (w.win z) bit ω
    t.guess = true → Many.someSlot (W.part j) z (w.win z) t := by
  rw [EndFilter.run_filter]
  dsimp only
  intro yes
  obtain ⟨eq,keep⟩ := EndFilter.kept _ _ yes
  rw [eq] at yes ⊢
  obtain ⟨i,hit,found⟩ := ok yes
  have one := before.run G f (w.win z) ω (fun _ ↦ bit)
  obtain ⟨_,_,ask⟩ := hit.2.1
  have slot : i = (d z).2.2.1 := Fin.ext (Nat.succ.inj (one.index ask).2.2)
  simp only [Division.cell,Pinned.cell,Spot.byLabel,Spot.testGroup_iff,decide_eq_true_eq] at keep
  refine ⟨i,hit,W.sound j z _ (w.pos z) (w.cap z) i _ ?_ hit found ?_⟩
  · exact Timing.actual_derived G _ ω (fun _ ↦ bit) _ f
  rw [slot]
  exact keep.2

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} (pq : PolyBound q)

theorem flex_yes {w : Schedule q} {C : FlexCase P bits m q}
    (ok : Many.Isolated.FlexYes hh S w u C.player) :
    Many.Isolated.FlexYes hh S w (W.part j)
      (Pinned.selectFlex pq w (W.division.cell j C.d) C).player := by
  intro z b bit ω
  simp only [Pinned.selectFlex,FinalTests.flex_player]
  exact W.endpoint j w (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer C.player b.val z (Derived.tags x)) C.d bit ω (C.before z b.val (Derived.tags ω.1)) (ok z b bit ω)

theorem raw_yes {w : Schedule q} {C : RawCase P bits m q}
    (ok : Many.Isolated.RawYes hh S w u C.player) :
    Many.Isolated.RawYes hh S w (W.part j)
      (Pinned.selectRaw pq w (W.division.cell j C.d) C).player := by
  intro z b bit ω
  simp only [Pinned.selectRaw,FinalTests.raw_player]
  exact W.endpoint j w (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
    (fun _ ↦ rawPlayer q C.player b.val z) C.d bit ω (C.before z b.val) (ok z b bit ω)

end Classes

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
