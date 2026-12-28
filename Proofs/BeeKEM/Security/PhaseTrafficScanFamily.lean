module

public import Proofs.BeeKEM.Security.PhaseTrafficScanClip

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Online Serial throughRow)
open Pack.Labeling (Site Limits Palette permitted_initial permitted_row)
open Learning.BatchFit.Prune
open Learning.Joint.Meter.Color (Lookup Program)
open Pack.Meter (Routine)
open Cost (Tick ViewBound)

open Phase.Auto (Cuts)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (originals DerivedCode)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {B : Derived.Actors P bits m q}

variable {L W : Nat → Nat}

structure Family (m q L W : Nat → Nat) where
  positive : ∀ z, 0 < L z
  rows : ∀ z, Nat → Online (m z) (q z) (L z)
  field : ∀ z, Nat → Feature (m z) (q z) (W z)
  routine : ∀ z k, Tick (Routine (rows z k))
  read : ∀ z k, Tick (Feature.Program (field z k))
  stable : ∀ z k, Preserves (field z k)

namespace Family

variable (T : Family m q L W)

def rules (bits N : Nat → Nat) : Shard.Rules bits m q N L W :=
  fun z k _ ↦ choose (T.rows z k) (T.positive z) (T.field z k) k

def programs (bits N : Nat → Nat) : Shard.Meter.Programs (T.rules bits N) :=
  fun z k _ ↦
    let V := T.routine z k
    let A := T.read z k
    ⟨code (T.positive z) V.value A.value k,V.steps+A.steps+5⟩

def Fast : Prop :=
  ∃ p u, PolyBound p ∧ PolyBound u ∧ ∀ z k, 1 ≤ k →
    (T.routine z k).steps ≤ u z ∧ (T.read z k).steps ≤ p z ∧
    (T.routine z k).value.Within (u z) ∧ (T.read z k).value.Within (p z)

theorem ready (bits N : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q)
    (pL : PolyBound L) (ok : T.Fast) :
    Shard.Meter.Ready (T.programs bits N) := by
  obtain ⟨p,u,pp,pu,timed⟩ := ok
  refine ⟨_,((pu.add pp).add (PolyBound.const 5)).add (price_poly pm pq pL pp pu),?_⟩
  intro z k pos _
  obtain ⟨a,b,c,d⟩ := timed z k pos
  have fast := cheap (T.positive z) c d k
  exact ⟨(Nat.add_le_add_right (Nat.add_le_add a b) 5).trans (Nat.le_add_right _ _),
    fun i xs len views ↦ (fast.field i xs len views).trans (Nat.le_add_left _ _),
    fun v len views ↦ (fast.group v len views).trans (Nat.le_add_left _ _)⟩

def Runs (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (B : Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → ∀ d x y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := (D.derived (f z)).game.run (B z (Derived.tags x)) k (switch d) (x,y)
    Game.Accept k true t → ∃ j, Between (T.field z k) k (T.rows z k) j t

variable {T}

theorem full (run : T.Runs hh K e f B) :
    Shard.Full J hh K e f B (T.rules bits N) 0 := by
  intro z k pos u
  apply buckets
  rintro _ ⟨win,⟨x,y⟩,bit,rfl⟩
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let A := B z (Derived.tags x)
  let a := Phase.stage (J z) k u A
  let ticket0 := ticket (bits z) (N z) (q z+1) u
  let j := ticket0.1
  let p := truncate (((J z).ord j).trans ((J z).le j)) ticket0.2
  have cap := game_capture D (f z) A k p bit ((J z).ord j) (x,y)
  obtain ⟨i,yes⟩ := run z k pos _ x _ (cap.score.mp win)
  exact ⟨i,captured yes (T.stable z k) cap (Pack.serial_derived D (f z) A k _ _)
    (Pack.serial_derived D (f z) a k (fun _ ↦ bit) (x,y))⟩

end Family

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows
