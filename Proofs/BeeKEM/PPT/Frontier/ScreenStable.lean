module

public import Proofs.BeeKEM.PPT.Frontier.ScreenLog
public import Proofs.BeeKEM.PPT.Frontier.ScreenKeeps
public import Proofs.BeeKEM.PPT.Frontier.ScreenFew
public import Proofs.BeeKEM.PPT.Frontier.ScreenCode

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning
open Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open scoped ENNReal
open Levels Levels.Family Agreement
open Oracle.RandomBits (clipped clipped_le clipped_pos)

namespace ScreenLog

open Common
open Pieces (Each Printed)
open BatchFit.Prune.Filtered.VCD.Input

variable {P : Nat → Suite} {bits m q r h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {u : Plan m r} {z k e j : Nat}
    {D : Phase.Private.Original P bits m σ r} {T : Tagged P bits m q σ r}
    {hh : ∀ z, 0 < h z}

def RawKeeps (S : Setup P bits) (q : Nat → Nat) (u : Plan m r)
    (D : Phase.Private.Original P bits m σ r) :=
  ∀ (z k : Nat), 1 ≤ k → k ≤ q z+2 → ∀ t : Fin (Phase.Private.count r z),
    Keeps (fix D t.val z) (S.fill z) (u z k t) k (q z+1)

def FlexKeeps (S : Setup P bits) (u : Plan m r) (T : Tagged P bits m q σ r) :=
  ∀ (z k : Nat), 1 ≤ k → k ≤ q z+2 → ∀ (t : Fin (Phase.Private.count r z)) ids,
    Keeps ((fix T t.val z) ids).value (S.fill z) (u z k t) k (q z+1)

abbrev Setting (P : Nat → Suite) (bits m q h : Nat → Nat) :=
  ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)

abbrev Side (P : Nat → Suite) (bits m q : Nat → Nat) :=
  Nat → ∀ z, Derived.Tagged (P z) (bits z) (m z) (q z)

def Stable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : Setting P bits m q h) (u : Plan m r) (A : Side P bits m q) : Prop :=
  ∀ (z k : Nat), 1 ≤ k → k ≤ q z+2 → ∀ (a : Fin (Phase.Private.count r z)) ids ω b,
    let G := ((Phase.Private.protocol S hh m q z).derived (f z)).game
    let B := A a.val z ids
    G.run (Redact.player (S.fill z) (u z k a) B) k (fun _ ↦ b) ω =
      G.run B k (fun _ ↦ b) ω

theorem RawKeeps.stable (ok : RawKeeps S q u D) :
    Stable (q := q) hh S (fun _ ↦ Data.unchanged) u (fun j z _ ↦ rawPlayer q D j z) := by
  intro z k lo hi a ids ω b
  exact (ok z k lo hi a).actual _ _ _ _

theorem FlexKeeps.stable (ok : FlexKeeps S u T) :
    Stable hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) u (flexPlayer T) := by
  intro z k lo hi a ids ω b
  exact (ok z k lo hi a ids).actual _ _ _ _

variable {f : Setting P bits m q h} {A : Side P bits m q}

def outer (hh : ∀ z, 0 < h z) (S : Setup P bits) (f : Setting P bits m q h)
    (u : Plan m r) (A : Side P bits m q) (z k : Nat)
    (a : Fin (Phase.Private.count r z))
    (ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) (b : Bool) :=
  Joint.run k (Phase.Private.protocol S hh m q z) (f z)
    (fun ids ↦ Veil.guard (u z k a) k (Redact.overlay (S.fill z) k (A a.val z ids))) ω b

theorem Stable.accept (ok : Stable hh S f u A) (lo : 1 ≤ k) (hi : k ≤ q z+2)
    (a : Fin (Phase.Private.count r z)) ω b :
    Game.Accept k true (outer hh S f u A z k a ω b) ↔
      Game.Accept k true (Joint.run k (Phase.Private.protocol S hh m q z) (f z) (A a.val z) ω b) := by
  have eq := projected_accept (u z k a) (S.fill z) (Phase.Private.protocol S hh m q z)
    (f z) k ω (fun _ ↦ b) (A a.val z (Derived.tags ω.1))
  rw [ok z k lo hi a _ ω b] at eq
  exact eq

theorem Stable.aligned (ok : Stable hh S f u A) (lo : 1 ≤ k) (hi : k ≤ q z+2)
    (a : Fin (Phase.Private.count r z)) ω b (yes : Game.Accept k true (outer hh S f u A z k a ω b)) :
    outer hh S f u A z k a ω b = masked (u z k a)
      (Joint.run k (Phase.Private.protocol S hh m q z) (f z) (A a.val z) ω b) := by
  have eq := projected_of_accept (u z k a) (S.fill z) (Phase.Private.protocol S hh m q z)
    (f z) k ω (fun _ ↦ b) (A a.val z (Derived.tags ω.1)) yes
  rw [ok z k lo hi a _ ω b] at eq
  exact congrArg Public.visible eq

end ScreenLog

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
