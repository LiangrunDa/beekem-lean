module

public import Proofs.BeeKEMVariants.D1.Stream.Dues

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open PPT Stage

open IdealSecret
variable {Q M i n z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits : ℕ → ℕ} {A : Type}
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)

variable {key : Code Word} {x : Fin M} (group : Word) (tags aux : Tags M)

structure UpdateBill (n : ℕ) (q : Fin Q) (a : Event (Fin M)) (x : Fin M)
    (key : Code Word) (group : Word) (tags aux : Tags M) : Prop where
  ordinary : Sequential (tr.base n).state.hist →
    due tr n key group tags aux q a ≤ capacity M q.val key.width (bits z) 22
      (Nat.clog 2 (tr.frame q).n) true group (tagAt tr tags q a)
  any : let N := (tr.frame q).n
    let i := (tr.idx q).state.hist.rank
    due tr n key group tags aux q a ≤ capacity M q.val key.width (bits z)
      (25+5*N) (N-1) true group (tagAt tr tags q a) +
      (N-1+(outside tr n i).card)*ceiling tr n group aux
  chain : Head.Fan.OrderedAt (tr.base n).state.hist (tr.idx q).state.hist.rank →
    incident tr n group aux (tr.idx q).state.hist.rank = 0
  kept : Head.Fan.Stays (tr.base n).state.hist (tr.idx q).state.hist.rank x →
    incident tr n group aux (tr.idx q).state.hist.rank = 0
  extra : let h := (tr.base n).state.hist
    let N := (tr.frame q).n
    let i := (tr.idx q).state.hist.rank
    capacity M q.val key.width (bits z) (25+5*N) (N-1) true group (tagAt tr tags q a) +
      (N-1)*ceiling tr n group aux < due tr n key group tags aux q a →
    (∃ j ∈ h.seen, Boundary.target (h.event j) = some x ∧ i ∉ h.dag.past j) ∧
      ∃ y ∈ outside tr n i, ∃ j ∈ h.seen, h.event j = .join y ∧
        j ∉ h.dag.atEvent i ∧ i ∉ h.dag.atEvent j

theorem update_bill (le : n ≤ Q) (prior : q.val < n) (pub : tr.Posted q a)
    (row : a.row = some x) :
    UpdateBill tr n q a x key group tags aux := by
  have yes : a.row.isSome := by rw [row];rfl
  have eq := peak_live tr pub yes
  have seen := (audience tr le prior pub).2.1
  constructor
  · intro seq
    simpa only [yes] using due_sequential tr (key := key) group tags aux le seq prior pub yes
  · simpa only [yes,eq] using due_concurrent tr (key := key) group tags aux le prior pub row
  · exact ordered_free tr le group aux
  · exact fun stay ↦ kept_free tr le group aux stay ((congrArg Event.row seen).trans row)
  · intro h N i high
    apply due_high tr (key := key) group tags aux le prior pub row
    rw [eq,yes]
    exact high

end BeeKEMVariants.Dynamic.D1Wire.Meta
end
