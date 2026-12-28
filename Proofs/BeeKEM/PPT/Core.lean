module

public import Proofs.BeeKEM.Security.VisibleRouteExtensionPlans
public import Proofs.BeeKEM.Security.PhasePrivateBinaryBook

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open Live Live.Wide Live.Wide.Select Levels Levels.Family Levels.Family.Disclosure
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

def singleRow (m q : Nat → Nat) : Book m q (fun _ ↦ 1) (fun _ ↦ 1) where
  positive _ := Nat.zero_lt_one
  rows _ _ _ := ⟨fun _ _ ↦ true, fun _ _ _ ↦ true⟩
  field _ _ _ := ⟨fun _ _ ↦ 0⟩
  routine _ _ _ := ⟨⟨fun _ _ ↦ ⟨true, 1⟩, fun _ _ _ ↦ ⟨true, 1⟩,
    fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, 1⟩
  read _ _ _ := ⟨⟨fun _ _ ↦ ⟨0, 1⟩, fun _ _ ↦ rfl⟩, 1⟩

theorem singleRow_fast (m q : Nat → Nat) : (singleRow m q).Fast :=
  ⟨_, _, PolyBound.const 1, PolyBound.const 1, fun _ _ _ _ ↦
    ⟨le_rfl, le_rfl, ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl⟩, fun _ _ _ _ ↦ le_rfl⟩⟩

def window (q : Nat → Nat) (a : Nat) : Pinned.Schedule q :=
  Pinned.Schedule.of q (fun _ ↦ max 1 a) fun _ ↦ le_max_left _ _

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

def flexView (S : Setup P bits) (T : Tagged P bits m q σ r) (a : Nat) :=
  Disclosure.tagged (quiet m) (window q a).win (PublicKeys.tagged S.fill (window q a) T)

def rawView (S : Setup P bits) (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r)
    (a : Nat) :=
  Disclosure.original (quiet m) (window q a).win (PublicKeys.original S.fill (window q a) A)

end Proofs.BeeKEM.Security.PPT
