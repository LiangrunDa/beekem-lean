module

public import Proofs.BeeKEMVariants.D1.Machine.TransitBillProduced

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Bill
open Stage Feedback D1Wire

variable {z M Q : ℕ} {A : Type} {p : ℕ → ℕ}
    {i : Fin (q z+1)} {req : Request (Fin (m z+1))}
    {I : Inputs S W m q r} {g : Labels} {a : Program}
    {x : Bits (s z)} {y : Bits (t z)}
    {v : Live.Wide.Select.Meter.Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A}
    {X : Side.Supply S q m z}
    {tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A)}

variable {d : Fin (m z+1)} {j : ℕ}

variable {n l : ℕ} {rs : List Head.Link}

def primary (I : Inputs S W m q r)
    (tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))
    (X : Side.Supply S q m z) (cap : ℕ) (group : Word) (main : Meta.Tags (m z+1))
    (i : Fin (q z+1)) :=
  ((tr.idx i).event (tr.cmd i)).elim 0 fun e ↦
    (Meta.submit I tr X i e (padded id cap) group (Meta.tagAt tr main i e)).value.length

def extra (tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))
    (n : ℕ) (group : Word) (tags : Meta.Tags (m z+1)) :=
  ∑ d, Meta.statement tr n d group tags

theorem flatten (group : Word) (tags : Meta.Tags (m z+1)) :
    Meta.billed (tr.base n).state tr.anchor group tags (Meta.allPapers tr n) =
      extra tr n group tags := by
  have flat (ys : List (Fin (m z+1))) :
      Meta.billed (tr.base n).state tr.anchor group tags (ys.flatMap (Meta.papers tr n)) =
      (ys.map (fun d ↦ Meta.statement tr n d group tags)).sum := by
    induction ys with
    | nil => rfl
    | cons u ys ih =>
      simp only [Meta.statement,Meta.billed,List.flatMap_cons,List.map_append,List.sum_append,
        List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
  rw [Meta.allPapers,flat,← List.sum_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset]
  rfl

theorem station_delta (h : Routing.Aligned I g a x y v X tr p)
    (got : Send.received tr i d j) (lt : i.val < l) :
    let tags := auxTags g (List.ofFn x) tr l
    Meta.statement tr (i.val+1) d (g.group z) tags =
      (raw tr i).length + Meta.statement tr i.val d (g.group z) tags := by
  intro tags
  obtain ⟨req,cmd⟩ : ∃ req, tr.cmd i = .inr req := by
    cases c : tr.cmd i with
    | inl _ => simp [Send.received,c,Stage.Index.plan] at got
    | inr r => exact ⟨r,rfl⟩
  have stable := Meta.billed_stable tr (Nat.le_succ i.val) i.isLt d (g.group z) tags
  rw [raw,cmd]
  rcases (h.steps i req cmd).delivery d j got with ⟨same,silent⟩ | ⟨rs,_,_,issued,_⟩
  · change Meta.papers tr (i.val+1) d = Meta.papers tr i.val d at same
    rw [silent,Meta.statement,Meta.statement,same,stable,List.length_nil,Nat.zero_add]
  have mem : Meta.issued tr i d rs ∈ (Meta.afterStation tr i d).files := by
    unfold Send.Issued at issued
    rw [issued]
    exact List.mem_cons_self
  have first := Meta.received_stable tr got mem (g.group z)
    (tags d (Meta.station tr i d).files.length)
  rw [from_issue h issued lt]
  change Meta.papers tr (i.val+1) d = Meta.issued tr i d rs :: Meta.papers tr i.val d at issued
  rw [Meta.statement,Meta.statement,issued]
  change (Meta.encode tr.anchor (Meta.attach (Meta.afterState tr i) (Meta.issued tr i d rs)
    (g.group z) (tags d (Meta.station tr i d).files.length))).length +
    Meta.billed (tr.base (i.val+1)).state tr.anchor (g.group z) tags (Meta.papers tr i.val d) = _
  rw [first,stable]
  rfl

theorem extra_delta (h : Routing.Aligned I g a x y v X tr p)
    (got : Send.received tr i d j) (lt : i.val < l) :
    let tags := auxTags g (List.ofFn x) tr l
    extra tr (i.val+1) (g.group z) tags = (raw tr i).length + extra tr i.val (g.group z) tags := by
  intro tags
  have one (u : Fin (m z+1)) :
      Meta.statement tr (i.val+1) u (g.group z) tags =
        (if d = u then (raw tr i).length else 0) + Meta.statement tr i.val u (g.group z) tags := by
    by_cases same : d = u
    · subst u
      rw [ite_eq_left rfl]
      exact station_delta h got lt
    rw [ite_eq_right same,Nat.zero_add]
    apply Meta.billed_quiet
    intro k bad
    exact same (Ledger.Decision.receive.inj (Eq.trans (Eq.symm got) bad)).1
  rw [extra,extra,Finset.sum_congr rfl (fun u _ ↦ one u),Finset.sum_add_distrib]
  simp

theorem delta (h : Routing.Aligned I g a x y v X tr p)
    (lt : i.val < l) :
    let tags := auxTags g (List.ofFn x) tr l
    primary I tr X (p z) (g.group z) (mainTags g (p z) (List.ofFn x) W tr l) i +
        extra tr (i.val+1) (g.group z) tags =
      (raw tr i).length + extra tr i.val (g.group z) tags := by
  intro tags
  by_cases got : ∃ d j, Send.received tr i d j
  · obtain ⟨d,j,got⟩ := got
    unfold Send.received at got
    have no : (tr.idx i).event (tr.cmd i) = none := by rw [Stage.Index.event,got]
    rw [primary,no]
    simp only [Option.elim_none,Nat.zero_add]
    exact extra_delta h got lt
  have no : ∀ d j, ¬ Send.received tr i d j := fun d ↦ not_exists.mp (not_exists.mp got d)
  have quiet : extra tr (i.val+1) (g.group z) tags = extra tr i.val (g.group z) tags :=
    Finset.sum_congr rfl fun d _ ↦ Meta.billed_quiet tr i d (no d) _ _
  rw [quiet]
  congr 1
  cases pub : (tr.idx i).event (tr.cmd i) with
  | some e =>
    obtain ⟨req,_,cmd,_⟩ := Stage.Index.origin pub
    rw [primary,pub,raw,cmd]
    change _ = (Routing.frame tr i).length
    rw [from_post h pub lt]
    rfl
  | none =>
    have silent : ∀ e, ¬tr.Posted i e := by
      intro e
      rw [Trace.Posted,pub]
      simp
    rw [primary,pub,raw]
    cases cmd : tr.cmd i with
    | inl _ => rfl
    | inr req =>
      rw [(h.steps i req cmd).silent silent no]
      rfl

end Bill
end BeeKEMVariants.Dynamic.D1Transit
