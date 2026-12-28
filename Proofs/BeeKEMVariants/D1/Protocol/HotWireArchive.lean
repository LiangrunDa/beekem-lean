module

public import Proofs.BeeKEMVariants.D1.Protocol.HotWireReal

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.HotWire

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

open D1Wire

def archive (n : ℕ) (y : Fin M) :=
  (Meta.papers tr n y).map (note (address (tr.base n).state))

def through (ps : List (Note (Fin M) Unit)) (k : ℕ) :=
  ps.drop (ps.length - (k+1))

def balance (ps : Fin M → List (Note (Fin M) Unit)) (seen : Finset (Name (Fin M)))
    (y : Fin M) (k : ℕ) :=
  decide ((entries (through (ps y) k) \ seen).card = 0)

theorem kept (le : j ≤ n) (bound : n ≤ Q) (y : Fin M) :
    ∃ newer, Meta.papers tr n y = newer ++ Meta.papers tr j y := by
  induction le with
  | refl => exact ⟨[],rfl⟩
  | @step u _ ih =>
    obtain ⟨ps,eq⟩ := ih (by omega)
    let q : Fin Q := ⟨u,bound⟩
    change (Meta.station tr q y).files = _ at eq
    change ∃ newer, (Meta.afterStation tr q y).files = newer ++ Meta.papers tr j y
    by_cases h : ∀ i, (tr.idx q).plan (tr.cmd q) ≠ .receive y i
    · exact ⟨ps,(Meta.quiet tr q y h).trans eq⟩
    obtain ⟨k,got⟩ := not_forall_not.mp h
    rcases Meta.received tr got with same | ⟨rs,_,_,emit⟩
    · exact ⟨ps,same.trans eq⟩
    exact ⟨Meta.issued tr q y rs :: ps,by rw [emit,eq]; rfl⟩

theorem final_index (b : Fin Q) (e : Event (Fin M))
    (mem : Sum.inr j ∈ refs tr b e) : (station tr b e).files.length = j+1 := by
  have h : Head.Fan.Aligned (station tr b e) := Head.Fan.history _ _ _ _
  have hit : j ∈ (refs tr b e).filterMap Sum.getRight? :=
    List.mem_filterMap.mpr ⟨_,mem,rfl⟩
  rw [refs,Meta.prior_links,(links_eq _ _).2] at hit
  change j ∈ (station tr b e).top.wire.filterMap Head.Fan.aux at hit
  rcases h.wire with bare | ⟨k,len,eq⟩
  · simp [bare] at hit
  rw [eq,List.mem_singleton] at hit
  exact hit.symm ▸ len

theorem through_eq (le : b.val ≤ n) (bound : n ≤ Q)
    (mem : Sum.inr j ∈ refs tr b e) :
    through (archive tr n e.author) j = notes tr n b e := by
  obtain ⟨ps,eq⟩ := kept tr le bound e.author
  have len : (Meta.papers tr b.val e.author).length = j+1 := final_index tr b e mem
  rw [through,archive,eq,List.length_map,List.length_append,len,Nat.add_sub_cancel,
    List.map_append,← List.length_map (f := note (address (tr.base n).state)) (as := ps),
    List.drop_left]
  rfl
def indexed (h : Header (Fin M)) (seen : Name (Fin M) → Bool)
    (debt : Fin M → ℕ → Bool) (cached : Ptr (Fin M) → Option Bool) : List Cell :=
  h.refs.map fun r ↦ (r.elim seen (debt h.name.1),cached (ptr h.name.1 r))

theorem indexed_eq (pub : tr.Posted b e) (le : b.val ≤ n) (bound : n ≤ Q) (x : Fin M)
    (seen : Name (Fin M) → Bool) (cached : Ptr (Fin M) → Option Bool) :
    indexed (Meta.causal tr b e) seen
      (balance (archive tr n) (D1Paid.received (tr.base n).state x)) cached =
    collect (Meta.causal tr b e) seen
      (decide ((remaining tr n b e x).card = 0)) cached := by
  apply List.map_congr_left
  intro r mem
  cases r with
  | inl j => rfl
  | inr j =>
    simp only [Sum.elim_inr,Meta.author_count tr pub,balance,remaining,through_eq tr le bound
      (show Sum.inr j ∈ refs tr b e from mem)]
    rfl
end Proofs.BeeKEM.Variants.C1.HotWire
