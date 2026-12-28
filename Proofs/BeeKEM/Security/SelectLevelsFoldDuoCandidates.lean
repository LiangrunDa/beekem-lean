module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoLocal
public import Proofs.BeeKEM.Security.SelectLevelsReentryWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open Origin

namespace TracePlan

variable {i : Slot q} {t : Transcript (User m)} {v : BeeKEM.Sample (User m) P}
    {hh : 0 < h} {a : Coord m q} {x : Draw P m q h} {u : User m} {τ : Tape P}

def Candidate (i : Slot q) (t : Transcript (User m)) (a : Coord m q) : Prop :=
  a ∉ roster i t ∧ ∃ b, ¬ SeesMember i t b ∧
    (a = .inl b ∨ ∃ j : Slot q, a = .inr j ∧ j.val+1 ∈ t.dag.atEvent (i.val+1) ∧
      Query.update b (j.val+1) ∈ t.log)

noncomputable def candidates (i : Slot q) (t : Transcript (User m)) : Finset (Coord m q) := by
  classical
  exact univ.filter (Candidate i t)

theorem mem_candidates : a ∈ candidates i t ↔ Candidate i t a := by
  classical
  rw [candidates,mem_filter,and_iff_right (mem_univ _)]

theorem LocalPeers.empty (h : LocalPeers i t) : candidates i t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨_,b,no,_⟩ := mem_candidates.mp ha
  exact no (h b)

theorem possible (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)
    (alloc : Allocated hh x v) (sent : v.ops (i.val+1) = .update u τ)
    (inj : Function.Injective (table x)) (on : a ∈ chosen (Lineage.plan q hh v (i.val+1)))
    (miss : a ∉ roster i t) : Candidate i t a := by
  obtain ⟨s,path,addr⟩ := Lineage.leaf_reserved alloc mem sent (mem_chosen.mp on)
  obtain ⟨p,issued,_⟩ := path.to_root v.closed v.honest mem sent
  cases s with
  | person b idx =>
    have eq : personal q hh b (Archive.entry v.net idx) = Lineage.leafAddress hh a :=
      Option.some.inj addr
    refine ⟨miss,b,?_,?_⟩
    · intro ok
      have now := ((sees_member_iff log mem).mp ok).current v.honest (separated_keys alloc inj)
        v.closed mem sent
      have leaf := now idx p path issued.2
      refine miss (mem_image.mpr ⟨b,(member_iff log mem).mpr ⟨p,leaf⟩,
        Lineage.leaf_injective (hh := hh) (inj ?_)⟩)
      rw [member_key log mem alloc leaf,← eq]
      exact alloc.leaf _ _ _ issued.1 issued.2
    have who : a = coordinate q b (Archive.entry v.net idx) :=
      Lineage.leaf_injective (hh := hh) (eq.symm.trans (address_personal q hh b _).symm)
    have used := used_of_issued issued.1
    cases src : Archive.entry v.net idx with
    | none => rw [src] at who; exact .inl who
    | some j =>
      rw [src] at who used
      refine .inr ⟨Repeated.slot q j,who,?_⟩
      rw [alloc.bound.number used.1,← log.graph]
      exact ⟨Lineage.earlier mem sent ⟨idx,src,path⟩,(log.rotate_iff used.1).mpr used.2⟩
  | spare =>
    rw [place] at addr
    split at addr <;> cases a <;> simp [Lineage.leafAddress,spare,init,focus] at addr
  | layer =>
    obtain ⟨_,_,_,lt,_⟩ := issued.2.issuer v.honest issued.1
    have zero := Lineage.altitude_of_place addr
    have lo : Lineage.altitude (Lineage.leafAddress hh a) = 0 := by cases a <;> rfl
    rw [lo,Security.Slot.height] at zero
    omega

end TracePlan

namespace Replay.RealLog

open TracePlan

variable {hh : 0 < h} {i : Slot q} {k : Nat} {t : Transcript (User m)}
    (run : RealLog q hh k t) (up : IsUpdate t.log (i.val+1))

include run up

theorem extra_subset_candidates : extra hh i t ⊆ candidates i t := by
  intro a ha
  obtain ⟨on,miss⟩ := mem_sdiff.mp ha
  cases run with
  | mk K e f x y w B limit room inj =>
    let D := generate m q h hh K e
    obtain ⟨mem,_,_,sent⟩ := Lineage.update hh K e f k x y w B i up
    have alloc := allocated_derived hh K e f k x y w B limit room
    rw [required_eq hh K e f k i x y w B limit room inj up] at on
    exact mem_candidates.mpr (possible (Roster.aligned_derived D k (x,y) w B f) mem
      alloc sent inj on miss)

theorem count_candidates :
    TracePlan.count hh i t + 1 ≤ (members i t).card + (candidates i t).card := by
  rw [run.count_extra up]
  exact Nat.add_le_add_left (card_le_card (run.extra_subset_candidates up)) _

end Replay.RealLog

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
