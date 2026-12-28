module

public import Proofs.BeeKEM.Security.CommonIntervalClipPriced
public import Proofs.BeeKEM.Security.CommonIntervalClipRoster
public import Proofs.BeeKEM.Security.CommonIntervalClipPlayers
public import Proofs.BeeKEM.Security.CommonIntervalClipReveal
public import Proofs.BeeKEM.Security.LiveBroadcastRevealKit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared

open Cost (Tick)
open Growing.RepeatedRecovery.Broadcast.CommonRound.Roster

section Finite

variable {P : Suite} {m q v u L J n : Nat} {X I : Type}

def relabel (B : Meter.Kit P n m q J X I) (g : X → Grouping.Labels q) (price : Nat) :
    Router P n m q X I where
  mark := B.mark
  load := B.load
  label x i := ⟨g x i,price⟩

theorem relabel_within {B : Meter.Kit P n m q J X I} (g : X → Grouping.Labels q)
    (price : Nat) (ok : B.Within v) : (relabel B g price).Within (v+price) := by
  have le := Nat.le_add_right v price
  refine ⟨fun t a ↦ (ok.mark t a).trans le,fun t ↦ (ok.load t).trans le,
    fun t ↦ ?_,fun _ _ ↦ Nat.le_add_left _ _⟩
  exact ⟨fun a ↦ ((ok.watch t).start a).trans le,
    fun _ _ h lt r ↦ ((ok.watch t).stop _ _ h lt r).trans le,
    fun _ _ h lt r go y ↦ ((ok.watch t).step _ _ h lt r go y).trans le⟩

def counter (P : Suite) (n q L : Nat) (founder : I → Tick (User m)) : Router P n m q Nat I :=
  relabel (Span.Charge.kit P n q founder) (rank L) 12

theorem counter_within {founder : I → Tick (User m)} (ok : ∀ t, (founder t).steps ≤ v) :
    (counter P n q L founder).Within (Span.Charge.steps m q v + 12) :=
  relabel_within _ _ (Span.Charge.within ok)

def reveal (q : Nat) (config : I → Tick (OpeningReads.Program P n m)) :
    Router P (n+1) m q (OpeningReads.Trace P n m) I :=
  relabel (OpeningReads.Program.kit config q) (labels P m n q) 24

theorem reveal_within {config : I → Tick (OpeningReads.Program P n m)}
    (ok : OpeningReads.Program.Fits config q u) :
    (reveal q config).Within (OpeningReads.Program.price m q u + 24) :=
  relabel_within _ _ (OpeningReads.Program.within config ok)

end Finite

variable {P : Nat → Suite} {I : Nat → Type} {n m q L v : Nat → Nat}

def windows (m q : Nat → Nat) := fun z ↦ size (m z) (q z)

def widths (m q : Nat → Nat) : Sheets q (windows m q) :=
  fun z ↦ thresholds (q z) _ (size_pos _ _)

theorem windows_poly (pq : PolyBound q) : PolyBound (windows m q) :=
  size_poly pq

theorem windows_memory (pq : PolyBound q) : PolyBound (storage q (windows m q)) :=
  storage_poly pq (windows_poly pq)

def counting (P : Nat → Suite) (n q L : Nat → Nat)
    (founder : ∀ z, I z → Tick (User (m z))) : Routers P (fun _ ↦ Nat) I n m q :=
  fun z _ ↦ counter (P z) (n z) (q z) (L z) (founder z)

theorem counting_ready (pm : PolyBound m) (pq : PolyBound q) (pv : PolyBound v)
    {founder : ∀ z, I z → Tick (User (m z))} (ok : ∀ z t, (founder z t).steps ≤ v z) :
    Ready (counting P n q L founder) :=
  ⟨_, (((Compile.Source.cache_poly pm pq (PolyBound.const 6)).add pv).add
      (PolyBound.const 3)).add (PolyBound.const 12),
    fun z _ _ ↦ counter_within (ok z)⟩

def usingReveal (q : Nat → Nat) (config : ∀ z, I z → Tick (OpeningReads.Program (P z) (n z) (m z))) :
    Routers P (fun z ↦ OpeningReads.Trace (P z) (n z) (m z)) I (fun z ↦ n z + 1) m q :=
  fun z _ ↦ reveal (q z) (config z)

theorem reveal_ready (pm : PolyBound m) (pq : PolyBound q) (pv : PolyBound v)
    {config : ∀ z, I z → Tick (OpeningReads.Program (P z) (n z) (m z))}
    (ok : ∀ z, OpeningReads.Program.Fits (config z) (q z) (v z)) :
    Ready (usingReveal q config) :=
  ⟨_,(OpeningReads.Program.poly pm pq pv).add (PolyBound.const 24),
    fun z _ _ ↦ reveal_within (ok z)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared
