module

public import Proofs.BeeKEM.Security.SelectLevelsRules

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Height

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (x : Draw P m q (h+1))

local notation "D" => generate m q h hh K e
local notation "J" => generate m q (h+1) (Nat.succ_pos h) K e

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit) (k : Nat) (A : Derived.Tagged P n m q)
    (F : Transform (Slot q → P.PK) n)
    (p : (Slot q → P.PK) → (Bool → Transcript (User m)) → Prop)

def pairEvent : Set (Coins (Draw P m q h) (Bits n)) :=
  {w | p (Derived.tags w.1) (fun b ↦
    Endpoint.run (D) (F ∘ Derived.tags) (fun y ↦ A (Derived.tags y)) k b w)}

noncomputable def pairLaw :=
  law (draws S m q h) (uniform n) (pairEvent hh K e k A F p)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem pair_measurable : MeasurableSet (pairEvent hh K e k A F p) := by
  let f := (F ∘ Derived.tags : Transform (Draw P m q h) n)
  let B := fun y : Draw P m q h ↦ A (Derived.tags y)
  let test := fun y t ↦ p (Derived.tags y) (fun b ↦ if b then Endpoint.realAt (D) f B k y else t)
  have eq : pairEvent hh K e k A F p = Endpoint.actual (D) f B k test false := by
    ext w
    apply iff_of_eq
    apply congrArg (p (Derived.tags w.1))
    funext b
    cases b
    · rfl
    exact Endpoint.real_eq (D) f B k w
  rw [eq]
  exact Endpoint.measurable _ _ _ _ _ _

variable (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) ≤ h)
include independent limit room

theorem pair_step :
    pairLaw hh K e S k A F p = pairLaw (Nat.succ_pos h) K e S k A F p := by
  let mp := (preserving S independent m q h).prod
    (MeasurePreserving.id (Measure.infinitePi fun _ : Nat ↦ uniform n))
  refine (mp.measure_preimage (pair_measurable hh K e k A F p).nullMeasurableSet).symm.trans ?_
  unfold pairLaw
  congr 1
  ext ⟨x,t⟩
  apply iff_of_eq
  apply congrArg (p (Derived.tags x))
  funext b
  exact visible hh K e x k (A (Derived.tags x)) (limit _) room (F ∘ Derived.tags)
    (F ∘ Derived.tags) rfl (fun _ ↦ b) t

variable {H : Nat} (hH : 0 < H)

theorem pair_extend (large : h ≤ H) :
    pairLaw hh K e S k A F p = pairLaw hH K e S k A F p := by
  induction H,large using Nat.le_induction with
  | base => rfl
  | succ a le ih =>
    exact (ih (hh.trans_le le)).trans
      (pair_step (hh.trans_le le) K e S k A F p independent limit (room.trans le))

theorem pair_eq (upper : Nat.clog 2 (q+2) ≤ H) :
    pairLaw hh K e S k A F p = pairLaw hH K e S k A F p := by
  have pos := hh.trans_le (Nat.le_max_left h H)
  exact (pair_extend hh K e S k A F p independent limit room pos (Nat.le_max_left h H)).trans
    (pair_extend hH K e S k A F p independent limit upper pos (Nat.le_max_right h H)).symm

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Height
