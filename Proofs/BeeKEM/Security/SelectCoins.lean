module

public import Proofs.BeeKEM.Security.WideLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

variable {P : Suite} {m q h : Nat} (j : Slot q) (ok : Address m q h → Bool)
    (tab : Table P m q h) {p : P.PK}

def usable (p : P.PK) (i : Index m q h) : Bool :=
  let a := (code m q h).symm i
  decide (limit j a = a) && ok a && decide (tab a = p)

theorem usable_iff (p : P.PK) (i : Index m q h) :
    usable j ok tab p i = true ↔
      let a := (code m q h).symm i
      old j a ∧ ok a = true ∧ tab a = p := by
  simp only [usable, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  have l (a : Address m q h) : limit j a = a ↔ old j a := by
    refine ⟨fun e ↦ ?_, limit_of_old j⟩
    exact e ▸ limit_old j a
  rw [l]

def search (p : P.PK) : Option (Index m q h) :=
  (List.ofFn id).find? (usable j ok tab p)

def address (p : P.PK) : Index m q h :=
  match search j ok tab p with
  | some i => i
  | none => recipient j tab p

theorem search_none :
    search j ok tab p = none ↔ ¬∃ a, old j a ∧ ok a = true ∧ tab a = p := by
  rw [search, List.find?_eq_none]
  simp only [usable_iff]
  constructor
  · rintro empty ⟨a, hit⟩
    apply empty (code m q h a) (List.mem_ofFn.mpr ⟨_,rfl⟩)
    simpa only [Equiv.symm_apply_apply] using hit
  · exact fun no i _ hit ↦ no ⟨_,hit⟩

theorem address_fallback (miss : ¬∃ a, old j a ∧ ok a = true ∧ tab a = p) :
    address j ok tab p = recipient j tab p := by
  rw [address, (search_none j ok tab).mpr miss]

theorem address_old (p : P.PK) :
    old j ((code m q h).symm (address j ok tab p)) := by
  unfold address
  cases eq : search j ok tab p with
  | none => exact recipient_old j tab p
  | some i => exact ((usable_iff j ok tab p i).mp (List.find?_some eq)).1

theorem address_good (hit : ∃ a, old j a ∧ ok a = true ∧ tab a = p) :
    ok ((code m q h).symm (address j ok tab p)) = true ∧
      allKeys tab (address j ok tab p) = p := by
  unfold address
  cases eq : search j ok tab p with
  | none => exact ((search_none j ok tab).mp eq hit).elim
  | some i => exact ((usable_iff j ok tab p i).mp (List.find?_some eq)).2

theorem address_eq (mem : p ∈ List.ofFn (prior j tab)) :
    allKeys tab (address j ok tab p) = p := by
  by_cases hit : ∃ a, old j a ∧ ok a = true ∧ tab a = p
  · exact (address_good j ok tab hit).2
  · rw [address_fallback j ok tab hit]
    exact recipient_eq j tab mem

def exchange (p : P.PK) : Equiv.Perm (Index m q h) :=
  if p ∈ List.ofFn (prior j tab) then
    Equiv.swap (recipient j tab p) (address j ok tab p)
  else Equiv.refl _

def reindex (i : Index m q h) : Index m q h :=
  exchange j ok tab (allKeys tab i) i

theorem reindex_key (i : Index m q h) : allKeys tab (reindex j ok tab i) = allKeys tab i := by
  unfold reindex exchange
  split
  · rename_i mem
    rw [Equiv.swap_apply_def]
    split
    · exact address_eq j ok tab mem
    · split
      · exact recipient_eq j tab mem
      · rfl
  · rfl

theorem reindex_twice : Function.Involutive (reindex j ok tab) := by
  intro i
  change exchange j ok tab (allKeys tab (reindex j ok tab i)) (reindex j ok tab i) = i
  rw [reindex_key]
  unfold reindex exchange
  split
  · exact Equiv.swap_apply_self _ _ _
  · rfl

def shuffle : Equiv.Perm (Index m q h) :=
  Function.Involutive.toPerm _ (reindex_twice j ok tab)

theorem shuffle_recipient (mem : p ∈ List.ofFn (prior j tab)) :
    shuffle j ok tab (recipient j tab p) = address j ok tab p := by
  change reindex j ok tab _ = _
  rw [reindex, recipient_eq j tab mem, exchange, ite_eq_left mem, Equiv.swap_apply_left]

theorem shuffle_key (i : Index m q h) : allKeys tab (shuffle j ok tab i) = allKeys tab i :=
  reindex_key j ok tab i

end Proofs.BeeKEM.Security.Live.Wide.Select
