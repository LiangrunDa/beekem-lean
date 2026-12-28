module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedSource

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable {D : Data U Ω P n} {f : Transform Ω n} {k c : Nat}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Veil.Player U P n}
    {v u : Frame U Ω P n} {pre tail : List (Frame U Ω P n)}
    {x : U} {p : P.PK}

theorem after_frame {j : Nat} {st : Backend U Ω P} {a : Strategy U (Response U P n)}
    (seen : v ∈ frames (D.derived f).game k ω w j st a) :
    D.Progress v.before.1.1 ((D.derived f).game.finish k ω w j st a).1.1 := by
  induction a generalizing j st with
  | stop => contradiction
  | ask r next ih =>
    rw [frames] at seen
    rcases List.mem_cons.mp seen with rfl|later
    · exact LateKeys.progress D f k ω w j st (.ask r next)
    exact ih _ later

theorem capture
    (part : journal (D.derived f).game k ω w A = pre ++ v :: tail) (x : U) :
    Archive.Captured D ω.1 (D.derivedFinal f A k w ω) k x (D.snapshot v.before.1.1 k x) := by
  have present : v ∈ journal (D.derived f).game k ω w A :=
    part.symm ▸ List.mem_append_right _ List.mem_cons_self
  unfold journal at present
  dsimp only at present
  have start : D.Progress ⟨ω.1,none⟩ v.before.1.1 := (prefix_state part).progress
  have captured := Archive.captured (start.sourced (D.empty_sourced _)) (after_frame present) x k
  have seed : v.before.1.1.seed = ω.1 := start.seed
  rw [seed] at captured
  exact captured

theorem issued_value {s : View} (sub : s ⊆ (D.derivedFinal f A k w ω).seen)
    (issued : j ∈ (D.derivedFinal f A k w ω).net.issued s x)
    (key : (D.derivedFinal f A k w ω).net.personal x j = some p) :
    p = Archive.value D ω.1 x (Archive.entry (D.derivedFinal f A k w ω).net j) := by
  rw [Data.adapt_final] at sub issued key ⊢
  exact (Archive.issued_value D k ω w _ (issued_subset _ _ sub issued) key).2

theorem held_iff {z : Snapshot U P}
    (cap : Archive.Captured D ω.1 (D.derivedFinal f A k w ω) k x z) :
    p ∈ z.held.map Prod.fst ↔
      ∃ a, Archive.Retained (D.derivedFinal f A k w ω).net z.seen x k a ∧
        p = Archive.value D ω.1 x a := by
  let N := (D.derivedFinal f A k w ω).net
  rw [cap.held,Archive.heldAt]
  split
  next empty =>
    cases k <;> simp [Archive.Retained,empty,Retention.keep,Data.pending,Archive.value]
  next ne =>
    rw [Network.wallet,List.map_map]
    constructor
    · intro mem
      obtain ⟨r,archived,rfl⟩ := List.mem_map.mp mem
      obtain ⟨i,kept,key⟩ := List.mem_filterMap.mp archived
      exact ⟨_,.inr ⟨i,kept,rfl⟩,issued_value cap.subset (issued_of_kept kept) key⟩
    rintro ⟨a,⟨_,empty,_⟩|⟨i,kept,rfl⟩,eq⟩
    · exact (ne empty).elim
    have used := issued_of_kept kept
    have has : (N.personal x i).isSome = true := (Finset.mem_filter.mp used).2
    obtain ⟨r,key⟩ := Option.isSome_iff_exists.mp has
    have e : r = p := (issued_value cap.subset used key).trans eq.symm
    exact List.mem_map.mpr ⟨r,List.mem_filterMap.mpr ⟨i,kept,key⟩,e⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
