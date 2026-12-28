module

public import Proofs.BeeKEMVariants.D1.Stream.Audience
public import Proofs.BeeKEMVariants.D1.Stream.Stable

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open PPT Stage

variable {Q M i n : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {α β γ A : Type} (tr : Trace Q M α β γ A)

open Head.Fan

def isJoin {U : Type} : Event U → Bool
  | .join _ => true
  | _ => false

def extraUsers (g : Variants.C1.History (Fin M)) (i : ℕ) :=
  (g.seen.filter fun j ↦ j ∉ g.dag.atEvent i ∧ i ∉ g.dag.atEvent j ∧
    isJoin (g.event j)).image fun j ↦ (g.event j).author

theorem outside_subset (le : n ≤ Q) (i : ℕ) :
    outside tr n i ⊆ extraUsers (tr.base n).state.hist i := by
  intro y mem
  obtain ⟨j,hj,eq,left,right⟩ := concurrent tr le mem
  refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,left,right,?_⟩,?_⟩ <;> rw [eq] <;> rfl

theorem ordered_free (le : n ≤ Q) (group : Word) (tags : Tags M)
    (ord : OrderedAt (tr.base n).state.hist i) :
    incident tr n group tags i = 0 :=
  ordered_total _ _ _ (by rw [requests_run tr n le];exact ord)

theorem kept_free (le : n ≤ Q) (group : Word) (tags : Tags M) {x : Fin M}
    (live : Stays (tr.base n).state.hist i x) (row : ((tr.base n).state.hist.event i).row = some x) :
    incident tr n group tags i = 0 :=
  stable_total _ _ _ (x := x) (by rw [requests_run tr n le];exact live)
    (by rw [requests_run tr n le];exact row)

theorem excess (le : n ≤ Q) (prior : q.val < n) (pub : tr.Posted q a)
    {x : Fin M} (row : a.row = some x) (group : Word) (tags : Tags M)
    (high : ((tr.frame q).n-1)*ceiling tr n group tags <
      incident tr n group tags (tr.idx q).state.hist.rank) :
    let h := (tr.base n).state.hist
    let i := (tr.idx q).state.hist.rank
    (∃ j ∈ h.seen, Boundary.target (h.event j) = some x ∧ i ∉ h.dag.past j) ∧
    ∃ y ∈ outside tr n i, ∃ j ∈ h.seen, h.event j = .join y ∧
      j ∉ h.dag.atEvent i ∧ i ∉ h.dag.atEvent j := by
  let i := (tr.idx q).state.hist.rank
  let h := (tr.base n).state.hist
  constructor
  · have no : ¬ Stays h i x := by
      intro live
      have ev : h.event i = a := (audience tr le prior pub).2.1
      have free := kept_free tr le group tags live ((congrArg Event.row ev).trans row)
      exact (Nat.not_lt_zero _ (high.trans_eq free))
    unfold Stays at no
    push Not at no
    exact no
  by_cases any : (outside tr n i).Nonempty
  · obtain ⟨y,mem⟩ := any
    exact ⟨y,mem,concurrent tr le mem⟩
  have count : (outside tr n i).card = 0 := Finset.card_eq_zero.mpr
    (Finset.not_nonempty_iff_eq_empty.mp any)
  have limit := key_incident tr le prior pub row group tags
  dsimp only at limit
  rw [show (outside tr n (tr.idx q).state.hist.rank).card = 0 from count,Nat.add_zero] at limit
  exact (high.not_ge limit).elim

end BeeKEMVariants.Dynamic.D1Wire.Meta
end
