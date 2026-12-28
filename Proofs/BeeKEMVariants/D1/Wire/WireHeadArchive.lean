module

public import Proofs.BeeKEMVariants.D1.Wire.WireHeadTotal
public import Proofs.BeeKEMVariants.D1.Transport.NameHot

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open PPT Stage

variable {Q M i n m : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)} {y : Fin M}
    {α β γ A : Type} (tr : Trace Q M α β γ A)

def archiveHeaders (n : ℕ) :=
  Head.LocalName.publicHeaders (token M) tr.anchor (requests tr n)

def pool (n : ℕ) := Head.LocalName.Pool (tr.base n).state (archiveHeaders tr n) (papers tr n)

theorem attach_stable {s f : Ledger.State (Fin M)} (valid : Ledger.Valid s)
    (le : Ledger.Progress s f) (p : Head.Note (Fin M) Unit)
    (safe : ∀ j, Head.Link.real j ∈ p.body → j ∈ s.hist.seen) (group auth : Word) :
    attach f p group auth = attach s p group auth := by
  have same := Head.LocalName.Hot.links_congr (fun j mem ↦
    Head.LocalName.address_stable valid le (safe j mem))
  dsimp only [attach]
  rw [same]

theorem stored_stable (le : n ≤ m) (last : m ≤ Q) {p : Head.Note (Fin M) Unit}
    (mem : p ∈ papers tr n y) (group auth : Word) :
    attach (tr.base m).state p group auth = attach (tr.base n).state p group auth := by
  have ok := paper_scope tr (le.trans last) y
  obtain ⟨_,_,_,_,scope,_⟩ := ok.readback (tr.base n).state.hist.dag p mem
  exact attach_stable (tr.sound n (le.trans last)).valid (tr.later le last) p
    (fun _ h ↦ (tr.base n).state.hist.sub y (scope _ h)) group auth

theorem billed_stable (le : n ≤ m) (last : m ≤ Q) (y : Fin M) (group : Word) (tags : Tags M) :
    billed (tr.base m).state tr.anchor group tags (papers tr n y) =
      billed (tr.base n).state tr.anchor group tags (papers tr n y) := by
  unfold billed
  apply congrArg List.sum
  apply List.map_congr_left
  intro p mem
  dsimp only [letter]
  rw [stored_stable tr le last mem]

theorem received_seen (got : (tr.idx q).plan (tr.cmd q) = .receive y i) :
    (afterState tr q).hist.seen = (tr.idx q).state.hist.seen := by
  rw [afterState,tr.ending,Trace.after]
  cases cmd : tr.cmd q with
  | inl _ => simp [cmd,Stage.Index.plan] at got
  | inr r =>
    rw [cmd] at got
    change Ledger.plan (tr.idx q).state r = .receive y i at got
    change (Ledger.step (tr.idx q).state r).hist.seen = _
    rw [Head.Trace.history,got]
    rfl

theorem received_stable (got : (tr.idx q).plan (tr.cmd q) = .receive y i)
    {p : Head.Note (Fin M) Unit} (mem : p ∈ (afterStation tr q y).files) (group auth : Word) :
    attach (afterState tr q) p group auth = attach (tr.idx q).state p group auth := by
  have signed := paper_scope tr (show q.val+1 ≤ Q from q.isLt) y
  obtain ⟨_,_,_,_,scope,_⟩ := signed.readback (afterState tr q).hist.dag p mem
  apply attach_stable (tr.certified q).valid (tr.log_inc q) p _ group auth
  intro j hj
  rw [← received_seen tr got]
  exact (afterState tr q).hist.sub y (scope _ hj)

def statement (n : ℕ) (y : Fin M) (group : Word) (tags : Tags M) :=
  billed (tr.base n).state tr.anchor group tags (papers tr n y)

theorem billed_quiet (q : Fin Q) (y : Fin M)
    (other : ∀ i, (tr.idx q).plan (tr.cmd q) ≠ .receive y i) (group : Word) (tags : Tags M) :
    statement tr (q.val+1) y group tags = statement tr q.val y group tags := by
  have same : papers tr (q.val+1) y = papers tr q.val y := quiet tr q y other
  rw [statement,statement,same,billed_stable tr (Nat.le_succ _) q.isLt]

theorem billed_step (got : (tr.idx q).plan (tr.cmd q) = .receive y i)
    (group : Word) (tags : Tags M) :
    let a := statement tr (q.val+1) y group tags
    let b := statement tr q.val y group tags
    a = b ∨ ∃ rs : List Head.Link,
      (afterStation tr q y).files = issued tr q y rs :: (station tr q y).files ∧
      a = (encode tr.anchor (letter (tr.idx q).state group tags (issued tr q y rs))).length + b := by
  have stable := billed_stable tr (Nat.le_succ q.val) q.isLt y group tags
  rcases received tr got with same | ⟨rs,_,_,eq⟩
  · left
    change papers tr (q.val+1) y = papers tr q.val y at same
    rw [statement,statement,same,stable]
  refine .inr ⟨rs,eq,?_⟩
  have mem : issued tr q y rs ∈ (afterStation tr q y).files := by rw [eq]; exact .head _
  have first := received_stable tr got mem group (tags y (station tr q y).files.length)
  change papers tr (q.val+1) y = issued tr q y rs :: papers tr q.val y at eq
  rw [statement,statement,eq]
  change (encode tr.anchor (attach (afterState tr q) (issued tr q y rs) group
    (tags y (station tr q y).files.length))).length +
    billed (tr.base (q.val+1)).state tr.anchor group tags (papers tr q.val y) = _
  rw [first,stable]
  rfl

theorem archive_aux {p : Head.Note (Fin M) Unit} (mem : p ∈ papers tr n y)
    (group auth : Word) :
    pool tr n (cachePacket (attach (tr.base n).state p group auth)) := by
  rw [cache_attach]
  exact .aux mem

theorem archive_received (got : (tr.idx q).plan (tr.cmd q) = .receive y i)
    {p : Head.Note (Fin M) Unit} (mem : p ∈ (afterStation tr q y).files) (group auth : Word) :
    pool tr (q.val+1) (cachePacket (attach (tr.idx q).state p group auth)) := by
  rw [← received_stable tr got mem]
  exact archive_aux tr (y := y) mem group auth

end BeeKEMVariants.Dynamic.D1Wire.Meta
