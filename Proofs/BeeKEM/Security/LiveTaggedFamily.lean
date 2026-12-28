module

public import Proofs.BeeKEM.Security.LiveTagged
public import Proofs.BeeKEM.Security.WideExportFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Derived

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

abbrev Replies (P : Nat → Suite) (bits : Nat → Nat) (m : Nat) (q : Nat → Nat) (z : Nat) :=
  Tag.Reply (Slot (q z) → (P z).PK) (Controller.Reply (bits z) (Reply (User m) (P z)))

abbrev Static (P : Nat → Suite) (bits : Nat → Nat) (m : Nat) (q : Nat → Nat) :=
  Family.Players (User m) (Replies P bits m q)

abbrev Selected (P : Nat → Suite) (bits : Nat → Nat) (m : Nat) (q : Nat → Nat) :=
  Actors P bits (fun _ ↦ m) q

variable {P : Nat → Suite} {bits : Nat → Nat} {m : Nat} {q h : Nat → Nat}

def plays (A : Selected P bits m q) : Static P bits m q := fun z ↦ Tag.compile (A z)

def actors (B : Static P bits m q) : Selected P bits m q := fun z ↦ Tag.specialize (B z)

theorem actors_plays (A : Selected P bits m q) : actors (plays A) = A :=
  funext fun z ↦ Tag.specialize_compile (A z)

theorem plays_bound {A : Selected P bits m q} {r : Nat → Nat} :
    (∀ z, Game.QueryBound (plays A z) (r z)) ↔ ∀ z t, Game.QueryBound (A z t) (r z) :=
  forall_congr' fun _ ↦ Tag.compile_queries

theorem actors_bound {B : Static P bits m q} {r : Nat → Nat}
    (budget : ∀ z, Game.QueryBound (B z) (r z)) :
    ∀ z t, Game.QueryBound (actors B z t) (r z) := fun z ↦ Tag.specialize_queries (budget z)

variable (m q h) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))

section Operators

variable (enc : ∀ z, (P z).DK → Bits (bits z)) (decode : ∀ z, Bits (bits z) → (P z).SK)

def machine (z : Nat) :=
  ((generate m (q z) (h z) (hh z) (K z) (e z)).derived
    (transform (enc z) (decode z))).tagged tags

abbrev Tapes (P : Nat → Suite) (bits : Nat → Nat) (m : Nat) (q h : Nat → Nat) (z : Nat) :=
  Coins (Draw (P z) m (q z) (h z)) (Bits (bits z))

def executions (B : Static P bits m q) : Executions (User m) (Tapes P bits m q h) P :=
  fun z k b ω ↦
    let D := generate m (q z) (h z) (hh z) (K z) (e z)
    let G := (machine m q h hh K e enc decode z).game
    D.controller.sample (G.finalState (B z) k (fun _ ↦ b) ω).1.1

theorem run_eq (B : Static P bits m q) (z k : Nat) (w : Nat → Bool) (ω : Tapes P bits m q h z) :
    let D := generate m (q z) (h z) (hh z) (K z) (e z)
    (machine m q h hh K e enc decode z).game.run (B z) k w ω =
      (D.derived (transform (enc z) (decode z))).game.run (actors B z (tags ω.1)) k w ω :=
  Source.tagged_run _ _ _ _ _ _

theorem execution_eq (B : Static P bits m q) (z k : Nat) (b : Bool)
    (ω : Tapes P bits m q h z) :
    let D := generate m (q z) (h z) (hh z) (K z) (e z)
    executions m q h hh K e enc decode B z k b ω =
      D.derivedFinal (transform (enc z) (decode z)) (actors B z (tags ω.1)) k (fun _ ↦ b) ω := by
  simp only [executions, machine, Source.tagged_state, actors, Data.derivedFinal]

end Operators

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit)

noncomputable def family (enc : ∀ z, (P z).DK → Bits (bits z))
    (decode : ∀ z, Bits (bits z) → (P z).SK) :=
  Family.ofSource (machine m q h hh K e enc decode)
    (fun z ↦ draws (S z) m (q z) (h z)) (fun z ↦ uniform (bits z))

variable (enc : ∀ z, (P z).DK → Bits (bits z)) (decode : ∀ z, Bits (bits z) → (P z).SK)
    (B : Static P bits m q)

theorem family_rate (z k : Nat) (b : Bool) :
    let F := family m q h hh K e S enc decode
    (F.game z).outputProb (F.law z) (B z) k true (fun _ ↦ b) =
      rate (hh z) (K z) (e z) (enc z) (decode z) (S z) (actors B z) k b := by
  simp only [family, Family.ofSource, Game.outputProb, run_eq, rate, Data.derivedEvent]

theorem family_ki (z k : Nat) :
    let F := family m q h hh K e S enc decode
    (F.game z).ki (F.law z) (B z) k =
      ki (hh z) (K z) (e z) (enc z) (decode z) (S z) (actors B z) k := by
  dsimp only [Game.ki]
  rw [family_rate, family_rate]
  rfl

theorem gap_eq :
    (family m q h hh K e S enc decode).gap B =
      advantage (fun _ ↦ m) q h hh K e S (actors B) enc decode := by
  funext z k
  exact congrArg ENNReal.ofReal (family_ki m q h hh K e S enc decode B z k)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem observable : (family m q h hh K e S enc decode).Observable B :=
  Family.observable_ofSource _ _ _ B

theorem measurable_failure (z k : Nat) (b : Bool) :
    MeasurableSet {ω | ¬ (executions m q h hh K e enc decode B z k b ω).Correct} :=
  (machine m q h hh K e enc decode z).measurable_finalState (B z) k (fun _ ↦ b)
    (fun s ↦ ¬ ((generate m (q z) (h z) (hh z) (K z) (e z)).controller.sample s.1.1).Correct)

theorem indistinguishable_iff :
    (family m q h hh K e S enc decode).Indistinguishable B ↔
      UniformSmall (advantage (fun _ ↦ m) q h hh K e S (actors B) enc decode) := by
  rw [Family.Indistinguishable, gap_eq]
  exact and_iff_right (observable m q h hh K e S enc decode B)

end Proofs.BeeKEM.Security.Live.Wide.Derived
