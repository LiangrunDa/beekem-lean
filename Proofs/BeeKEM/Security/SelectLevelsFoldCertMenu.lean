module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCertBound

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

namespace Supported

open Storage.Many (Follows follows)

namespace UniformTests

namespace Certificates

structure Menu (m q c : Nat) where
  size : Nat
  bound : size ≤ c
  entry : Fin size → Adaptive.Policy m q
  read : ∀ a, Adaptive.Reader (entry a)
  fee : ∀ a, (read a).Within c

def Menu.empty (m q c : Nat) : Menu m q c where
  size := 0
  bound := Nat.zero_le _
  entry := Fin.elim0
  read := fun a ↦ Fin.elim0 a
  fee := fun a ↦ Fin.elim0 a

def Menu.serves {M Q c H : Nat} (B : Menu M Q c) (pos : 0 < H) (k : Nat) (t : Transcript (User M)) :=
  ∀ p i : Slot Q, Screen.Marked i.val (record p.val t) →
    ∃ a, Covers ((B.entry a).atLog (record p.val t)) pos k i t

def supported (m q : Nat → Nat) : Criterion m := fun z k c F ↦
  ∃ B : Menu (m z) (q z) c, ∀ ⦃t⦄, Replay.RealLog (q z) (Varying.positive q z) k t →
    Game.Accept k true t → (F t).value = true → B.serves (Varying.positive q z) k t

theorem available (m q : Nat → Nat) : EmptyOK (supported m q) :=
  fun _ _ _ ↦ ⟨Menu.empty ..,fun _ _ _ eq ↦ (Bool.false_ne_true eq).elim⟩

def directory (pL : PolyBound L) (M : ∀ z, Menu (m z) (q z) (L z)) : Policies.Rules m q where
  size z := (M z).size
  poly := by
    obtain ⟨d,N,le⟩ := pL
    exact ⟨d,N,fun z hz ↦ (M z).bound.trans (le z hz)⟩
  entry z _ := (M z).entry
  read z _ := (M z).read
  fee := ⟨_,pL,fun z _ _ ↦ (M z).fee⟩

variable (pm : PolyBound m) (pq : PolyBound q)

theorem compile (pL : PolyBound L) (s : Schedule q) (F : Spot.Test m q)
    (good : ∀ z, supported m q z (s.win z) (L z) (F.run z (s.win z))) :
    ∃ B : Policies.Rules m q, Along (ByRequest.condition pq (ByRequest.rules pm pq B)) s F := by
  unfold supported at good
  choose M ok using good
  let B := directory pL M
  refine ⟨B,fun z t run hit keep ↦ ?_⟩
  change ByRequest.whole (ByRequest.absent B) z (s.win z) t
  intro p i yes bad
  have no : ByRequest.uncovered B z (s.win z) i t := ⟨p,yes,bad⟩
  obtain ⟨r,mark,_,miss⟩ := (ByRequest.uncovered_iff B i t).mp no
  exact miss (ok z run hit keep r i mark)

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
