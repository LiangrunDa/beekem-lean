module

public import Proofs.BeeKEMVariants.D1.Paths.PathLocation

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Path
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster

variable {Q M n i j : ℕ} {q : Fin Q} {v : Version Q M} {c : Change}
  {g : Variants.C1.History (Fin M)} {a : Variants.C1.Event (Fin M)} {s : View}
  {creator x : Fin M} {r : Request (Fin M)} {db : Book Q M}

def rebind (a : Variants.C1.Event (Fin M)) (x : Fin M) (prev fresh : Option ℕ) : Option ℕ :=
  match a with
  | .join u | .update u => if x = u then fresh else prev
  | .grant .. => prev
  | .remove _ u => if x = u then none else prev

def localStep (n : ℕ) (c : Change) (a : Variants.C1.Event (Fin M)) (x : Fin M)
    (old : Option ℕ) : Option ℕ :=
  rebind a x (old.bind (fun i ↦ move n i c)) (created n c)

theorem rebind_address (permit : Permit g creator r a) (x : Fin M) :
    address (g.publish a) (post g a) x =
      rebind a x (address g (g.inbox a.author) x) (some g.rank) := by
  cases r with
  | add y u =>
    obtain rfl := (Policy.grant_iff.mp permit).2.2.2
    exact address_grant g y u x
  | remove y u =>
    obtain rfl := (Policy.remove_iff.mp permit).2.2.2
    exact address_remove g y u x
  | update u =>
    have row := Policy.update_row permit
    cases a with
    | join u' => exact address_join _ _ _
    | update u' =>
      obtain rfl : u' = u := Option.some.inj row
      exact address_update permit x
    | _ => cases row
  | _ => cases permit

theorem rebind_advance (a : Variants.C1.Event (Fin M)) (x : Fin M) (c : Change) (n j : ℕ)
    (pos : ℕ → Option ℕ) {old : Option ℕ} (fresh : old ≠ some j) :
    (rebind a x old (some j)).bind (fun k ↦ advance n j c k (pos k)) =
      localStep n c a x (old.bind pos) := by
  have keep : old.bind (fun k ↦ advance n j c k (pos k)) =
      (old.bind pos).bind (fun i ↦ move n i c) := by
    cases old with
    | none => rfl
    | some k =>
      have ne : k ≠ j := by simpa using fresh
      simp [advance,ne]
  cases a with
  | grant => exact keep
  | join u | update u =>
    by_cases h : x = u
    · simp [localStep,rebind,h,advance]
    simpa only [localStep,rebind,h,ite_false] using keep
  | remove y u =>
    by_cases h : x = u
    · simp [localStep,rebind,h]
    simpa only [localStep,rebind,h,ite_false] using keep

def loc (g : Variants.C1.History (Fin M)) (s : View) (v : Version Q M) (x : Fin M) :=
  (address g s x).bind (D1Recovery.scan (tag Q M) v.n v.nodes)

theorem loc_eq {pos : ℕ → Option ℕ} (ok : v.ok s)
    (idx : D1Recovery.Index (tag Q M) v.n v.nodes pos)
    (g : Variants.C1.History (Fin M)) (t : View) (x : Fin M) :
    loc g t v x = (address g t x).bind pos := by
  have eq : D1Recovery.scan (tag Q M) v.n v.nodes = pos := by
    funext j
    exact Option.ext (fun i ↦ (D1Recovery.scan_correct ok j i).trans (idx j i).symm)
  rw [loc,eq]

theorem loc_spec (ok : v.ok (roster g s)) :
    loc g s v x = some i ↔ i ∈ leaves v.n ∧
      ∃ j, address g s x = some j ∧ v.nodes i = .leaf (tag Q M j) := by
  rw [loc,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨j,h,hit⟩
    obtain ⟨hi,he⟩ := (D1Recovery.scan_correct ok j i).mp hit
    exact ⟨hi,j,h,he⟩
  rintro ⟨hi,j,h,he⟩
  exact ⟨j,h,(D1Recovery.scan_correct ok j i).mpr ⟨hi,he⟩⟩

theorem loc_active (ok : v.ok (roster g s)) :
    (∃ i, loc g s v x = some i) ↔ Active g.dag g.event s x := by
  rw [← address_exists]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨_,j,hit,_⟩ := (loc_spec ok).mp h
    exact ⟨j,hit⟩
  rintro ⟨j,hit⟩
  obtain ⟨i,hi,h⟩ := ok.locate (mem_roster.mpr ⟨x,hit⟩)
  exact ⟨i,(loc_spec ok).mpr ⟨hi,j,hit,h⟩⟩

theorem localStep_spec (q : Fin Q) (cat : Catalog g db) (permit : Permit g creator r a)
    (source : sourceVersion db g a.author = some v) (known : c = action g v a) (x : Fin M) :
    localStep v.n c a x (loc g (g.inbox a.author) v x) =
      loc (g.publish a) (post g a) (publish db q g a) x := by
  have old := cat.get source
  have idx := D1Recovery.scan_correct old
  have legal : Legal v.n c := known.symm ▸ (edit_ok q permit old).2
  have next := advance_index q legal idx (rank_unused old idx)
  have eq : edit q g.rank v c = publish db q g a := by rw [publish,source,known]
  dsimp only at next
  rw [eq] at next
  rw [loc_eq (publish_ok q cat permit) next,rebind_address permit]
  apply (rebind_advance a x c v.n g.rank _ _).symm
  exact fun hit ↦ rank_fresh g a.author (mem_roster.mpr ⟨x,hit⟩)

end BeeKEMVariants.Dynamic.D1Path
