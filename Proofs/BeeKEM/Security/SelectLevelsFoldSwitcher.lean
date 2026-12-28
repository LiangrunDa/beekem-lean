module

public import Proofs.BeeKEM.Security.SelectLevelsFoldClashResult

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

namespace Output

open Attention (Law)
open Cutoff (vote)
open Many.Trees.Signed.Leaf.Pack.Column (flex_weight raw_weight)
open Pinned (selectFlex selectRaw)

def switch (m q : Nat → Nat) (p : Nat → Bool) : Spot.Test m q :=
  ⟨fun z _ _ ↦ ⟨p z,1⟩,_,PolyBound.const 1,fun _ _ _ _ _ _ ↦ le_rfl⟩

def active (u : Many.Test m q) (p : Nat → Prop) : Many.Test m q :=
  fun z k i t ↦ u z k i t ∧ p z

def early (m q : Nat → Nat) (N : Nat) : Many.Test m q := fun z _ _ _ ↦ z < N

section
variable {hh : ∀ z, 0 < h z} {S : Setup P bits} (pq : PolyBound q)

theorem flex_select {C : FlexCase P bits m q} (w : Schedule q)
    (yes : Many.Isolated.FlexYes hh S w u C.player)
    (g : Spot.Test m q) {p : Nat → Prop}
    (imp : ∀ z t, (g.run z (w.win z) t).value = true → p z) :
    Many.Isolated.FlexYes hh S w (active u p) (selectFlex pq w g C).player := by
  intro z j bit ω
  simp only [selectFlex,FinalTests.flex_player,EndFilter.run_filter]
  intro hit
  obtain ⟨eq,pass⟩ := EndFilter.kept _ _ hit
  rw [eq] at hit ⊢
  obtain ⟨i,ok,good⟩ := yes z j bit ω hit
  exact ⟨i,ok,good,imp z _ pass⟩

theorem flex_keep {C : FlexCase P bits m q} (w : Schedule q)
    (yes : Many.Isolated.FlexYes hh S w u C.player) (g : Spot.Test m q) :
    Many.Isolated.FlexYes hh S w u (selectFlex pq w g C).player := by
  intro z j bit ω t ht
  obtain ⟨i,hit,ok,_⟩ := flex_select (C := C) (p := fun _ ↦ True) pq w yes g
    (fun _ _ _ ↦ trivial) z j bit ω ht
  exact ⟨i,hit,ok⟩

theorem raw_select {C : RawCase P bits m q} (w : Schedule q)
    (yes : Many.Isolated.RawYes hh S w u C.player)
    (g : Spot.Test m q) {p : Nat → Prop}
    (imp : ∀ z t, (g.run z (w.win z) t).value = true → p z) :
    Many.Isolated.RawYes hh S w (active u p) (selectRaw pq w g C).player := by
  intro z j bit ω
  simp only [selectRaw,FinalTests.raw_player,EndFilter.run_filter]
  intro hit
  obtain ⟨eq,pass⟩ := EndFilter.kept _ _ hit
  rw [eq] at hit ⊢
  obtain ⟨i,ok,good⟩ := yes z j bit ω hit
  exact ⟨i,ok,good,imp z _ pass⟩

theorem raw_keep {C : RawCase P bits m q} (w : Schedule q)
    (yes : Many.Isolated.RawYes hh S w u C.player) (g : Spot.Test m q) :
    Many.Isolated.RawYes hh S w u (selectRaw pq w g C).player := by
  intro z j bit ω t ht
  obtain ⟨i,hit,ok,_⟩ := raw_select (C := C) (p := fun _ ↦ True) pq w yes g
    (fun _ _ _ ↦ trivial) z j bit ω ht
  exact ⟨i,hit,ok⟩

end

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

theorem flex_on (C : FlexCase P bits m q) (w : Schedule q) {p : Nat → Bool} (on : p z = true) :
    flexKI S hh (selectFlex pq w (switch m q p) C).player z (w.win z) =
      flexKI S hh C.player z (w.win z) := by
  rw [Pinned.flex_rate,Division.flex_identity]
  have ev : FinalTests.event (switch m q p) z (w.win z) = Game.Accept (w.win z) true := by
    funext t
    simp only [FinalTests.event,switch,EndFilter.scored,on,and_true]
  rw [magnitude,flexEvent,ev]
  rfl

theorem flex_stop {C : FlexCase P bits m q} {w : Schedule q} {N : Nat}
    (stop : Many.Isolated.FlexYes hh S w (early m q N) C.player) (hz : N ≤ z) :
    flexKI S hh C.player z (w.win z) = 0 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have zero : (Many.flexWeights hh S C.player z (w.win z)).value (vote m z (w.win z)) = 0 := by
    apply Many.flex_zero
    intro j bit ω t hit
    obtain ⟨_,_,lt⟩ := stop z j bit ω hit
    exact hz.not_gt lt
  rw [Phase.Private.flex_eq,magnitude,stop.rate]
  exact nonpos_iff_eq_zero.mp ((Many.flex_le hh S C.player (vote m) z _).trans_eq zero)

theorem raw_on (C : RawCase P bits m q) (w : Schedule q) {p : Nat → Bool} (on : p z = true) :
    rawKI S hh (selectRaw pq w (switch m q p) C).player q z (w.win z) =
      rawKI S hh C.player q z (w.win z) := by
  rw [Pinned.raw_rate,Division.raw_identity]
  have ev : FinalTests.event (switch m q p) z (w.win z) = Game.Accept (w.win z) true := by
    funext t
    simp only [FinalTests.event,switch,EndFilter.scored,on,and_true]
  rw [magnitude,rawEvent,ev]
  rfl

theorem raw_stop {C : RawCase P bits m q} {w : Schedule q} {N : Nat}
    (stop : Many.Isolated.RawYes hh S w (early m q N) C.player) (hz : N ≤ z) :
    rawKI S hh C.player q z (w.win z) = 0 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have zero : (Many.rawWeights hh S C.player q z (w.win z)).value (vote m z (w.win z)) = 0 := by
    apply Many.raw_zero
    intro j bit ω t hit
    obtain ⟨_,_,lt⟩ := stop z j bit ω hit
    exact hz.not_gt lt
  rw [Phase.Private.raw_eq,magnitude,stop.rate]
  exact nonpos_iff_eq_zero.mp ((Many.raw_le hh S C.player q (vote m) z _).trans_eq zero)

end Output

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
