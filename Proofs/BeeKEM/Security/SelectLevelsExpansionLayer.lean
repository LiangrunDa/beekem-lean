module

public import Proofs.BeeKEM.Security.SelectLevelsExpansion

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

open Replay.Nearby (Near pending)
open Replay.Mixed (Seed)

namespace Expansion

variable {R : Nat → Nat} (C : Expansion m q R) (d : Target.Selectors m q)

theorem earlier {a b : Nat} (le : a ≤ b) (z k : Nat) (t : Transcript (User (m z))) :
    C.tail d b z k t → C.tail d a z k t := by
  induction le with
  | refl => exact id
  | step h ih => exact fun lost ↦ ih (C.sub d _ z k t lost)

theorem unique {a b z k : Nat} {t : Transcript (User (m z))}
    (ha : C.layer d a z k t) (hb : C.layer d b z k t) : a = b := by
  rcases lt_trichotomy a b with lt|eq|gt
  · exact (ha.2 (C.earlier d lt _ _ _ hb.1)).elim
  · exact eq
  exact (hb.2 (C.earlier d gt _ _ _ ha.1)).elim

theorem between (a b z k : Nat) (t : Transcript (User (m z))) :
    C.tail d a z k t ∧ ¬ C.tail d b z k t ↔ ∃ n, a ≤ n ∧ n < b ∧ C.layer d n z k t := by
  constructor
  · rintro ⟨ha,hb⟩
    classical
    let p := fun n ↦ ¬ C.tail d n z k t
    have some : ∃ n, p n := ⟨b,hb⟩
    have last := Nat.find_min' some hb
    have no := Nat.find_spec some
    have before : a < Nat.find some := lt_of_not_ge fun h ↦ no (C.earlier d h _ _ _ ha)
    refine ⟨Nat.find some-1,by omega,by omega,?_,?_⟩
    · exact not_not.mp (Nat.find_min some (by omega))
    rw [Nat.sub_add_cancel (by omega)]
    exact no
  rintro ⟨n,le,lt,both⟩
  exact ⟨C.earlier d le _ _ _ both.1,fun hit ↦ both.2 (C.earlier d lt _ _ _ hit)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

theorem flex_step (n z k : Nat) :
    flexEvent hh S T (C.layer T.d n) z k = flexEvent hh S T (C.tail T.d n) z k -
      flexEvent hh S T (C.tail T.d (n+1)) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have step (b : Bool) := Groups.public_sdiff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (S.S z) (C.sub T.d n z k)
    (u := C.layer T.d n z k) (fun _ ↦ Iff.rfl) b
  unfold Groups.publicRate at step
  rw [flexEvent,flexEvent,flexEvent,diff,diff,diff,step,step]
  ring

theorem raw_step (n z k : Nat) :
    rawEvent hh S A (C.layer A.d n) z k = rawEvent hh S A (C.tail A.d n) z k -
      rawEvent hh S A (C.tail A.d (n+1)) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have step (b : Bool) := Groups.public_sdiff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (C.sub A.d n z k)
    (u := C.layer A.d n z k) (fun _ ↦ Iff.rfl) b
  unfold Groups.publicRate at step
  rw [rawEvent,rawEvent,rawEvent,diff,diff,diff,step,step]
  ring

end Expansion

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
