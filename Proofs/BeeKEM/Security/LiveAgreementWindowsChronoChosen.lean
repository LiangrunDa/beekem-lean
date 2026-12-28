module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsChronoFixed
public import Proofs.BeeKEM.Security.PhasePrivateSingleTargetFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Chrono

open IdealSecret SingleChallenge Wide Wide.Select Wide.Select.Timing
open Wide.Select.Common.Pack
open Neighborhood (Coord value)
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune

variable {m q k d W n L : Nat} {i j a b : Wide.Slot q} {x : User m}
    {s : View} {t v : Trace m} {c : Coord m q}

open Phase Phase.Private
open Cross.Projection (histories history_log)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

section Series

variable {P : Nat → Suite} {bits m q h r : Nat → Nat}
    {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q} {op : ∀ z, Wide.Slot (q z)}

def Chosen (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (X : Nat → Derived.Actors P bits m q) (op : ∀ z, Wide.Slot (q z)) : Prop :=
  ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
    ∀ t ∈ histories hh S f X j.val z a, Only t (op z)

theorem Chosen.all (only : Chosen hh S f r X op)
    (ok : ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
      ∀ t ∈ histories hh S f X j.val z a,
      Common.Targets (Common.all (m z)) t.log (op z) → Separated a t (op z)) :
    (book m q 3).All hh S f r X := by
  apply (all_iff hh S f X 3).mpr
  intro z a lo hi j t ht
  obtain ⟨log,safe⟩ := history_log hh S f X j.val z a t ht
  exact fixed log.toActual safe (only z a lo hi j t ht) (ok z a lo hi j t ht)

theorem Chosen.of_local (only : Chosen hh S f r X op)
    (ok : ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
      ∀ t ∈ histories hh S f X j.val z a,
      Common.Targets (Common.all (m z)) t.log (op z) → Local a t (op z)) :
    (book m q 3).All hh S f r X :=
  only.all fun z a lo hi j t ht hit ↦ (ok z a lo hi j t ht hit).separated

theorem all_of_once (one : ∀ j z tags, Single.Once (X j z tags))
    (ok : ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
      ∀ t ∈ histories hh S f X j.val z a, ∀ i : Wide.Slot (q z),
      Common.Targets (Common.all (m z)) t.log i → Local a t i) :
    (book m q 3).All hh S f r X := by
  apply (all_iff hh S f X 3).mpr
  intro z a lo hi j t ht
  obtain ⟨log,safe⟩ := history_log hh S f X j.val z a t ht
  apply local_once log.toActual safe _ (ok z a lo hi j t ht)
  obtain ⟨ω,rfl⟩ := ht
  exact (one j.val z (Derived.tags ω.1)).front
    ((Private.protocol S hh m q z).derived (f z)).game a (fun _ ↦ false) ω a

variable {σ : Nat → Type} {A : Original P bits m σ r} {T : Tagged P bits m q σ r}
    {d : Single.Target.Selectors m q}

theorem raw_chosen (ok : Single.Target.RawBefore d A) :
    Chosen hh S f r (fun j z _ ↦ rawPlayer q A j z) (fun z ↦ (d z).2.2.1) :=
  fun _ _ _ _ _ _ ht _ hit ↦ (ok.history ht).target hit

theorem flex_chosen (ok : Single.Target.FlexBefore d T) :
    Chosen hh S f r (flexPlayer T) (fun z ↦ (d z).2.2.1) :=
  fun _ _ _ _ _ _ ht _ hit ↦ (ok.history ht).target hit

end Series

end Observe.Windows.Chrono

end Proofs.BeeKEM.Security.Live.Agreement
