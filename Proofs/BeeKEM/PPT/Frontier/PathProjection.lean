module

public import Proofs.BeeKEM.PPT.Frontier.PathRetain
public import Proofs.BeeKEM.PPT.Frontier.PathVisible
public import Proofs.BeeKEM.PPT.Frontier.PathFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Levels.Family
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open VisibleRoute
open Select.Meter (Actor)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped clipped_pos)
open HistoryClient

namespace Paths

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {T : Tagged P bits m q σ r}
    {D : Phase.Private.Original P bits m σ r} {z : Nat}

open Training

local notation "hz" => Varying.positive q z

variable {flex : Bool} {X Y : Players P bits m q r}

def idealLog (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) (z k : Nat)
    (a : Fin (Phase.Private.count r z))
    (ω : Coins (Draw (P z) (m z) (q z) (Varying.height q z)) (Bits (bits z))) :
    Transcript (User (m z)) :=
  Endpoint.run (generate (m z) (q z) (Varying.height q z) (Varying.positive q z)
    (S.K z) (S.e z)) (mode S flex m q z) (fun x ↦ X z k a (Derived.tags x)) k false ω

def Origin (S : Setup P bits) (flex : Bool) (X Y : Players P bits m q r)
    (f : ∀ z, Transcript (User (m z)) → Transcript (User (m z))) : Prop :=
  ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ a i bit j,
    ∃ l ω, actual S flex Y z k a i bit j = f z (idealLog S flex X z k l ω)

theorem direct (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) :
    Origin S flex X X (fun _ ↦ id) := by
  refine Filter.Eventually.of_forall fun z k _ _ a i bit j ↦ ?_
  let s := side S m q z j
  let x := Levels.adjust (blank (m z) (q z)) s.1.1.1
  let u := ReadTree.cut (FlexEnd.At.cut i bit) (Position.extend s.1.1.2 (S.pad z))
  obtain ⟨y,eq,_⟩ := Screen.simulate (fun _ ↦ true)
    (generate (m z) (q z) (Varying.height q z) (Varying.positive q z) (S.K z) (S.e z))
    (mode S flex m q z) k (X z k a (Derived.tags x)) x u
  exact ⟨a,(x,y),eq⟩

def Keeps (fill : ∀ z, (P z).SK) (X : Players P bits m q r) (z : Nat) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ ids y, Retains (fill z) (fun i ↦ X z k i ids y)

theorem route (ok : ∀ᶠ z in Filter.atTop, Keeps S.fill X z)
    (play : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ a ids,
      Y z k a ids = VisibleRoute.run (Redact.overlay (S.fill z) k (X z k a ids))) :
    Origin S flex X Y (fun _ ↦ VisibleRoute.project) := by
  filter_upwards [ok] with z keep
  intro k lo hi a i bit j
  let s := side S m q z j
  let x := Levels.adjust (blank (m z) (q z)) s.1.1.1
  let u := ReadTree.cut (FlexEnd.At.cut i bit) (Position.extend s.1.1.2 (S.pad z))
  obtain ⟨l,y,eq⟩ := Retains.project
    (generate (m z) (q z) (Varying.height q z) (Varying.positive q z) (S.K z) (S.e z))
    (mode S flex m q z) lo (fun i w ↦ X z k i (Derived.tags w))
    (fun w ↦ keep k lo hi (Derived.tags w)) a x u
  refine ⟨l,(x,y),?_⟩
  simp only [Training.actual, observed, play z k lo hi]
  exact eq

theorem flex_origin (ok : ∀ᶠ z in Filter.atTop, Keeps S.fill (flexActors (fun _ ↦ T)) z) :
    Origin S true (flexActors (fun _ ↦ T)) (flexActors (HistoryClient.flex S (zero r) T))
      (fun _ ↦ VisibleRoute.project) := by
  refine route ok fun z k lo hi a ids ↦ ?_
  simp only [flexActors,HistoryClient.flex_play,zero,VisibleRoute.Prefix.zero,
    show clipped q z k = k from min_eq_left hi,ScreenLog.current lo hi]

theorem raw_origin (ok : ∀ᶠ z in Filter.atTop, Keeps S.fill (rawActors q (fun _ ↦ D)) z) :
    Origin S false (rawActors q (fun _ ↦ D)) (rawActors q (HistoryClient.raw S q (zero r) D))
      (fun _ ↦ VisibleRoute.project) := by
  refine route ok fun z k lo hi a ids ↦ ?_
  simp only [rawActors,HistoryClient.raw_play,zero,VisibleRoute.Prefix.zero,
    show clipped q z k = k from min_eq_left hi,ScreenLog.current lo hi]

theorem flex_keeps (ok : TaggedBalance S.fill T z) :
    Keeps S.fill (flexActors (fun _ ↦ T)) z := fun _ _ _ ids y ↦ (ok ids y).retains

theorem raw_keeps (ok : PlainBalance S.fill D q z) :
    Keeps S.fill (rawActors q (fun _ ↦ D)) z := fun _ _ _ _ y ↦ (ok y).retains

end Paths

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
