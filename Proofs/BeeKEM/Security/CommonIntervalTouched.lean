module

public import Proofs.BeeKEM.Security.CommonIntervalLayout

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins

open Neighborhood (Coord value)
open CoveringArray (Agrees)

variable {m q k d : Nat} {qs : List (Query (User m))} {t : Transcript (User m)}
  {use : Access m} {x : User m} {i : Slot q} {M : Mask m q}

def entry (q : Nat) : Query (User m) → Option (Coord m q)
  | .create b 0 | .add _ b _ | .compromise b _ => some (.inl b)
  | .update _ (e+1) => if h : e < q+1 then some (.inr ⟨e,h⟩) else none
  | _ => none

def touched (q : Nat) (qs : List (Query (User m))) : Finset (Coord m q) :=
  (qs.filterMap (entry q)).toFinset

theorem mem_touched {a : Coord m q} :
    a ∈ touched q qs ↔ ∃ r ∈ qs, entry q r = some a := by
  simp only [touched, List.mem_toFinset, List.mem_filterMap]

theorem row_mem (up : Query.update x (i.val+1) ∈ qs) : Sum.inr i ∈ touched q qs :=
  mem_touched.mpr ⟨_, up, by simp only [entry, dite_eq_left i.isLt]⟩

theorem entered_mem {s : View} (entered : Entered qs s x) : Sum.inl x ∈ touched q qs := by
  rcases entered with create | ⟨e, _, b, added⟩
  · exact mem_touched.mpr ⟨_, create, rfl⟩
  · exact mem_touched.mpr ⟨_, added, rfl⟩

theorem compromise_mem {s : View} (leak : Query.compromise x s ∈ qs) :
    Sum.inl x ∈ touched q qs :=
  mem_touched.mpr ⟨_, leak, rfl⟩

theorem touched_enough (ok : ValidMask use k t M) :
    Enough use k t (touched q t.log) (value M) := by
  intro R eq
  have rows (i : Slot q) (up : IsUpdate t.log (i.val+1)) : R.row i = M.row i := by
    obtain ⟨a, issued⟩ := up
    exact eq _ (row_mem issued)
  constructor
  · intro a hit
    exact (rows a hit.2).trans (ok.1 _ hit)
  constructor
  · intro a marked
    constructor
    · intro b need
      obtain ⟨sender, up, _, registered, _⟩ := need.1
      have active := (rows a ⟨sender, up⟩).symm.trans marked
      exact (eq _ (entered_mem registered)).trans ((ok.2.1 a active).1 b need)
    · intro l edge
      obtain ⟨sender, b, up, _, _, old, _⟩ := edge.required
      have active := (rows a ⟨sender, up⟩).symm.trans marked
      exact (rows l ⟨b, old⟩).trans ((ok.2.1 a active).2 _ edge)
  · intro b v leak
    have init : R.initial b = M.initial b := eq _ (compromise_mem leak)
    exact ⟨fun mark ↦ (ok.2.2 b v leak).1 (init.symm.trans mark),
      fun l mark seen up ↦ (ok.2.2 b v leak).2 l ((rows _ ⟨b, up⟩).symm.trans mark) seen up⟩

theorem positions_subset (pass : clear q use k t = true) :
    positions q use k t ⊆ touched q t.log :=
  (least_iff.mp (touched_enough (exists_valid_iff_least.mp (clear_iff.mp pass)))).2

theorem touched_length (q : Nat) (qs : List (Query (User m))) :
    (touched q qs).card + challengeCount qs ≤ qs.length := by
  refine (Nat.add_le_add_right (List.toFinset_card_le _) _).trans ?_
  unfold challengeCount
  induction qs with
  | nil => exact le_rfl
  | cons r tail ih =>
    rw [List.filterMap_cons, List.countP_cons, List.length_cons]
    by_cases asked : r.isChallenge = true
    · have skip : entry q r = none := by cases r <;> first | rfl | contradiction
      rw [skip, ite_eq_left asked]
      change (tail.filterMap (entry q)).length + (tail.countP Query.isChallenge + 1) ≤ _
      omega
    · rw [ite_eq_right asked]
      cases h : entry q r <;> simp <;> omega

theorem touched_issuers (q : Nat) (qs : List (Query (User m))) :
    (touched q qs).card ≤ (m+1) + ((Scan.updateIds qs).erase 0).card := by
  let rows : Finset (Coord m q) :=
    ((Scan.updateIds qs).erase 0).image fun e ↦ Sum.inr (Repeated.slot q e)
  let users : Finset (Coord m q) := Finset.univ.image Sum.inl
  have sub : touched q qs ⊆ users ∪ rows := by
    rintro (b | j) mem
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
    · obtain ⟨r, seen, fromEntry⟩ := mem_touched.mp mem
      have update : IsUpdate qs (j.val+1) := by
        cases r with
        | create a e => cases e <;> simp [entry] at fromEntry
        | update a e =>
          cases e with
          | zero => contradiction
          | succ e =>
            rw [entry] at fromEntry
            split at fromEntry
            · obtain rfl := Sum.inr.inj (Option.some.inj fromEntry)
              exact ⟨a, seen⟩
            · contradiction
        | _ => simp [entry] at fromEntry
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨j.val+1, Finset.mem_erase.mpr ⟨Nat.succ_ne_zero _, Scan.mem_updateIds.mpr update⟩,
          congrArg Sum.inr (slot_number j)⟩)
  have users_le : users.card ≤ m+1 :=
    Finset.card_image_le.trans (by simp [User])
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add users_le Finset.card_image_le))

theorem positions_length (pass : clear q use k t = true) :
    (positions q use k t).card + challengeCount t.log ≤ t.log.length :=
  (Nat.add_le_add_right (Finset.card_le_card (positions_subset pass)) _).trans
    (touched_length _ _)

theorem positions_issuers (pass : clear q use k t = true) :
    (positions q use k t).card ≤ m+1 + ((Scan.updateIds t.log).erase 0).card :=
  (Finset.card_le_card (positions_subset pass)).trans (touched_issuers _ _)

theorem not_scarce_of_length (pass : clear q use k t = true)
    (few : t.log.length ≤ d + challengeCount t.log) :
    ¬ Sample.scarce (Template.unrestricted m q).menu k use t (2^d) :=
  Template.not_scarce_of_least pass (Nat.le_of_add_le_add_right ((positions_length pass).trans few))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins
