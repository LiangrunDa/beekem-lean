module

public import Proofs.BeeKEMVariants.D1.Protocol.StampOnline
public import Proofs.BeeKEMVariants.D1.Transport.FanReady
public import Proofs.BeeKEMVariants.D1.History.Paid

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.HotWire

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

def station (b : Fin Q) (e : Event (Fin M)) :=
  D1Wire.Meta.station tr b e.author

def Covered (n : ℕ) (b : Fin Q) (e : Event (Fin M)) (x : Fin M) :=
  let u := station tr b e
  let s := (tr.base n).state.hist.inbox x
  Head.Fan.raw u.top.wire ⊆ s ∧
    (u.top.wire.filterMap Head.Fan.aux ≠ [] → Head.Fan.owing u.files s = 0)

theorem covered (pub : tr.Posted b e) (prior : b.val < n) (bound : n ≤ Q) (x : Fin M) :
    (tr.base n).state.hist.dag.past (tr.idx b).state.hist.rank ⊆
      (tr.base n).state.hist.inbox x ↔ Covered tr n b e x := by
  obtain ⟨u,hit,after⟩ := D1Wire.Meta.posted_request tr pub
  have eq : Ledger.run (Ledger.init tr.anchor) (D1Wire.Meta.requests tr b.val) =
      (tr.idx b).state := by rw [D1Wire.Meta.requests_run tr _ b.isLt.le,tr.old]
  have later := Home.progress tr (show b.val+1 ≤ n from prior) bound
  change Ledger.Progress (D1Wire.Meta.afterState tr b) _ at later
  rw [after,← eq] at later
  rw [← eq] at hit
  have result := Head.Fan.published (D1Wire.Meta.token M) tr.anchor
    (D1Wire.Meta.requests tr b.val) hit later x
  dsimp only at result
  rw [eq] at result
  exact result

def refs (b : Fin Q) (e : Event (Fin M)) :=
  (D1Wire.Meta.causal tr b e).refs

theorem one_aux (b : Fin Q) (e : Event (Fin M)) :
    ((refs tr b e).filterMap Sum.getRight?).length ≤ 1 := by
  have h : Head.Fan.Aligned (station tr b e) :=
    Head.Fan.history _ _ _ _
  have eq (f : ℕ → Name (Fin M)) (rs : List Head.Link) :
      (links f rs).filterMap Sum.getRight? = rs.filterMap Head.Fan.aux := by
    induction rs with
    | nil => rfl
    | cons y ys ih =>
      cases y with
      | real _ => exact ih
      | note k => exact congrArg (List.cons k) ih
  rw [refs,D1Wire.Meta.prior_links,eq]
  change ((station tr b e).top.wire.filterMap Head.Fan.aux).length ≤ 1
  rcases h.wire with bare | ⟨_,_,last⟩
  · simp [bare]
  simp [last]

def scan (seen : Name (Fin M) → Bool) (clear : Bool) (rs : List (Ref (Fin M))) : Bool :=
  rs.all fun r ↦ r.elim seen (fun _ ↦ clear)

theorem scan_links {st : Ledger.State (Fin M)} (ok : Ledger.Valid st)
    (x : Fin M) (debt : ℕ) (rs : List Head.Link)
    (valid : ∀ j, .real j ∈ rs → j ∈ st.hist.seen) :
    scan (D1Paid.done (D1Paid.received st x)) (decide (debt = 0)) (links (address st) rs) = true ↔
      Head.Fan.raw rs ⊆ st.hist.inbox x ∧ (rs.filterMap Head.Fan.aux ≠ [] → debt = 0) := by
  induction rs with
  | nil => simp [scan,links,Head.Fan.raw]
  | cons r rs ih =>
    have tail := ih (fun j m ↦ valid j (List.mem_cons_of_mem _ m))
    have next :
        scan (D1Paid.done (D1Paid.received st x)) (decide (debt = 0)) (links (address st) (r::rs)) =
          ((link (address st) r).elim (D1Paid.done (D1Paid.received st x)) (fun _ ↦ decide (debt = 0))
          && scan (D1Paid.done (D1Paid.received st x)) (decide (debt = 0)) (links (address st) rs)) := rfl
    rw [next,Bool.and_eq_true,tail]
    cases r with
    | real j =>
      have hd : Head.Fan.raw (.real j :: rs) = insert j (Head.Fan.raw rs) := by
        rw [Head.Fan.raw,List.filterMap_cons,Head.Fan.raw]
        exact List.toFinset_cons
      have red : (Head.Link.real j :: rs).filterMap Head.Fan.aux = rs.filterMap Head.Fan.aux := rfl
      rw [hd,Finset.insert_subset_iff,red,link,Sum.elim_inl,
        D1Paid.done_iff ok (valid j (List.mem_cons_self ..))]
      exact and_assoc.symm
    | note k =>
      have hd : Head.Fan.raw (.note k :: rs) = Head.Fan.raw rs := rfl
      have red : (Head.Link.note k :: rs).filterMap Head.Fan.aux = k :: rs.filterMap Head.Fan.aux := rfl
      rw [hd,red,link,Sum.elim_inr,decide_eq_true_eq]
      exact ⟨fun h ↦ ⟨h.2.1,fun _ ↦ h.1⟩,fun h ↦
        ⟨h.2 (List.cons_ne_nil _ _),h.1,fun _ ↦ h.2 (List.cons_ne_nil _ _)⟩⟩

def owed (n : ℕ) (b : Fin Q) (e : Event (Fin M)) (x : Fin M) : ℕ :=
  Head.Fan.owing (station tr b e).files ((tr.base n).state.hist.inbox x)

theorem scan_eq (pub : tr.Posted b e) (prior : b.val < n) (bound : n ≤ Q) (x : Fin M) :
    scan (D1Paid.done (D1Paid.received (tr.base n).state x)) (decide (owed tr n b e x = 0))
      (refs tr b e) = true ↔
      (tr.base n).state.hist.dag.past (tr.idx b).state.hist.rank ⊆
        (tr.base n).state.hist.inbox x := by
  rw [covered tr pub prior bound,refs,← D1Wire.Meta.causal_stable tr pub prior bound]
  have src := (D1Paid.material tr bound).origins _ (D1Paid.issued_archive tr pub prior bound)
  exact scan_links (tr.sound n bound).valid x (owed tr n b e x)
    (D1Wire.Meta.original tr b e).refs (fun j h ↦
      (tr.base n).state.hist.closed _ src.known (src.real j h))

theorem bounds (pub : tr.Posted b e) :
    (refs tr b e).length ≤ D1Wire.Meta.beforeCount tr b e + 2 ∧
    (¬ D1Wire.forked tr b e → (refs tr b e).length ≤ 1) := by
  refine ⟨(D1Wire.Meta.causal_budget tr pub).2.1,?_⟩
  intro single
  have h := D1Wire.Meta.factors_sequential tr pub single
  rw [D1Wire.Meta.factors] at h
  unfold refs
  omega

end Proofs.BeeKEM.Variants.C1.HotWire
