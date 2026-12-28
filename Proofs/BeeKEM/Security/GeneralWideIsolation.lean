module

public import Proofs.BeeKEM.Security.GeneralWideOrigins

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Origin

open IdealSecret SingleChallenge

variable {P : Suite} {n m q h c ctr : Nat} {x u a : User m} {τ : Tape P} {p : P.PK}
  {z : Snapshot (User m) P}
  (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat)
  (ω : Coins (Draw P m q h) (Bits n)) (w : Nat → Bool)
  (A : Game.Player (User m) (Archive.Response (User m) P n))

local notation "D" => generate m q h hh K e
local notation "y" => Controller.final (Data.controller D) A k w ω
local notation "t" => Game.run (SingleChallenge.Source.game (Controller.source (Data.controller D))) A k w ω

theorem held_off_reserved
    (queries : Game.QueryBound A (q+1))
    (safe : BeePred (t).dag k (t).log)
    (hi : c ∈ (y).seen) (up : (y).ops c = .update u τ)
    (challenge : Query.challenge a ctr c ∈ (t).log)
    (ready : PathReady (y).net (t).log k c u)
    (answer : (x, z) ∈ Archive.snapshots D k ω w A)
    (enrolled : Archive.EnrolledFirst (y).net (y).seen x)
    (current : Ancestor.Current (y).net (y).ops (y).seen c x)
    (distinct : Archive.UniqueEntry (y).net ((y).net.dag.atEvent c) x)
    (hp : p ∈ z.held.map Prod.fst) :
    ∃ dst : Address m q h, table ω.1 dst = p ∧ ¬ Reserved hh (y) c dst := by
  obtain ⟨r, used, key, free⟩ := Archive.held_off_ancestors D k ω w A safe hi up challenge
    ready answer enrolled current distinct hp
  refine ⟨personal q hh x r, ?_, fun occupied ↦ free
    ((reserved_personal hh (bounded D k ω w queries) hi up used).mp occupied)⟩
  exact (key.trans (personal_value hh K e ω.1 x r)).symm

theorem held_checked
    (queries : Game.QueryBound A (q+1))
    (safe : BeePred (t).dag k (t).log)
    (hi : c ∈ (y).seen) (up : (y).ops c = .update u τ)
    (challenge : Query.challenge a ctr c ∈ (t).log)
    (ready : PathReady (y).net (t).log k c u)
    (answer : (x, z) ∈ Archive.snapshots D k ω w A)
    (enrolled : Archive.EnrolledFirst (y).net (y).seen x)
    (checked : Checked (y).net (y).seen ((y).net.materialize ((y).net.dag.atEvent c)))
    (fresh : Fresh (y).net (y).ops (y).seen)
    (hp : p ∈ z.held.map Prod.fst) :
    ∃ dst : Address m q h, table ω.1 dst = p ∧ ¬ Reserved hh (y) c dst :=
  held_off_reserved hh K e k ω w A queries safe hi up challenge ready answer enrolled
    (checked.current (y).closed (y).honest fresh hi up)
    (.of_fresh fresh ((y).net.dag.event_subset (y).closed hi)) hp

theorem held_selection
    (queries : Game.QueryBound A (q+1))
    (safe : BeePred (t).dag k (t).log)
    (hi : c ∈ (y).seen) (up : (y).ops c = .update u τ)
    (challenge : Query.challenge a ctr c ∈ (t).log)
    (ready : PathReady (y).net (t).log k c u)
    (answer : (x, z) ∈ Archive.snapshots D k ω w A)
    (enrolled : Archive.EnrolledFirst (y).net (y).seen x)
    (current : Ancestor.Current (y).net (y).ops (y).seen c x)
    (selected : Address m q h → Prop)
    (roots : ∀ dst, selected dst → Reserved hh (y) c dst)
    (one : ∀ r s, Archive.Used (y) x r → Archive.Used (y) x s →
      selected (personal q hh x r) → selected (personal q hh x s) →
      table ω.1 (personal q hh x r) = table ω.1 (personal q hh x s) → r = s)
    (hp : p ∈ z.held.map Prod.fst) :
    ∃ dst : Address m q h, table ω.1 dst = p ∧ ¬ selected dst := by
  let chosen (r : Option Nat) := Archive.Used (y) x r ∧ selected (personal q hh x r)
  have sub (r) (hr : chosen r) : Archive.AncestorEntry (y) c x r :=
    (reserved_personal hh (bounded D k ω w queries) hi up hr.1).mp (roots _ hr.2)
  have single (r s) (hr : chosen r) (hs : chosen s)
      (eq : Archive.value D ω.1 x r = Archive.value D ω.1 x s) : r = s :=
    one r s hr.1 hs.1 hr.2 hs.2 (by rwa [personal_value, personal_value] at eq)
  obtain ⟨r, used, key, free⟩ := Archive.held_selection D k ω w A safe hi up challenge ready
    answer enrolled current chosen sub single hp
  exact ⟨personal q hh x r, (key.trans (personal_value hh K e ω.1 x r)).symm,
    fun hit ↦ free ⟨used, hit⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Origin
