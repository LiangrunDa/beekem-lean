module

public import Proofs.BeeKEMVariants.D1.Stream.Rollup

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open PPT Stage

open IdealSecret
variable {Q M i n z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits : ℕ → ℕ} {A : Type}
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)

def due (n : ℕ) (key : Code Word) (group : Word) (tags aux : Tags M)
    (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  fullPrice tr q a key group (tagAt tr tags q a) +
    incident tr n group aux (tr.idx q).state.hist.rank

variable {key : Code Word} (group : Word) (tags aux : Tags M)

theorem due_sequential (le : n ≤ Q) (seq : Sequential (tr.base n).state.hist)
    (prior : q.val < n) (pub : tr.Posted q a) (live : a.row.isSome) :
    due tr n key group tags aux q a ≤ capacity M q.val key.width (bits z)
      22 (Nat.clog 2 (tr.frame q).n) a.row.isSome group (tagAt tr tags q a) := by
  have ord := seq _ (audience tr le prior pub).1
  rw [due,ordered_free tr le group aux ord,Nat.add_zero]
  exact capacity_live tr pub (single tr le seq prior.le a) live key group _

theorem due_concurrent (le : n ≤ Q) (prior : q.val < n)
    (pub : tr.Posted q a) {x : Fin M} (row : a.row = some x) :
    let m := (tr.frame q).n
    let i := (tr.idx q).state.hist.rank
    due tr n key group tags aux q a ≤ capacity M q.val key.width (bits z)
      (25+5*peak tr q a) (m-1) a.row.isSome group (tagAt tr tags q a) +
      (m-1+(outside tr n i).card)*ceiling tr n group aux :=
  Nat.add_le_add (capacity_concurrent tr pub _ _ _) (key_incident tr le prior pub row group aux)

theorem due_high (le : n ≤ Q) (prior : q.val < n) (pub : tr.Posted q a)
    {x : Fin M} (row : a.row = some x)
    (high : capacity M q.val key.width (bits z) (25+5*peak tr q a) ((tr.frame q).n-1)
      a.row.isSome group (tagAt tr tags q a) + ((tr.frame q).n-1)*ceiling tr n group aux <
        due tr n key group tags aux q a) :
    let h := (tr.base n).state.hist
    let i := (tr.idx q).state.hist.rank
    (∃ j ∈ h.seen, Boundary.target (h.event j) = some x ∧ i ∉ h.dag.past j) ∧
    ∃ y ∈ outside tr n i, ∃ j ∈ h.seen, h.event j = .join y ∧
      j ∉ h.dag.atEvent i ∧ i ∉ h.dag.atEvent j := by
  refine excess tr le prior pub row group aux ?_
  have limit := capacity_concurrent tr pub key group (tagAt tr tags q a)
  exact lt_of_not_ge fun below ↦ high.not_ge (Nat.add_le_add limit below)

theorem peak_live (pub : tr.Posted q a) (row : a.row.isSome) :
    peak tr q a = (tr.frame q).n := by
  unfold peak
  apply max_eq_right
  rw [active_count tr pub]
  apply Finset.card_le_card
  intro y old
  rw [Roster.mem_members,Roster.post,History.publish_active]
  refine ⟨Or.inl (Roster.mem_members.mp old),?_⟩
  rintro ⟨who,rfl⟩
  contradiction

theorem peak_all (pub : tr.Posted q a) : peak tr q a ≤ (tr.frame q).n+1 := by
  unfold peak
  refine max_le ?_ (Nat.le_succ _)
  rw [active_count tr pub]
  let g := (tr.idx q).state.hist
  let h := Roster.members (g.publish a) (Roster.post g a)
  let j := (Boundary.target a).getD a.author
  have sub : Roster.members g (g.inbox a.author) ⊆ insert j h := by
    intro y old
    by_cases drop : ∃ who, a = .remove who y
    · obtain ⟨who,rfl⟩ := drop
      exact Finset.mem_insert_self ..
    apply Finset.mem_insert_of_mem
    rw [Roster.mem_members,Roster.post,History.publish_active]
    exact ⟨Or.inl (Roster.mem_members.mp old),drop⟩
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le ..)

end BeeKEMVariants.Dynamic.D1Wire.Meta
end
