module

public import Proofs.BeeKEMVariants.D1.Transport.FanSites

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Fan

open Security

variable {U Sig : Type} [LinearOrder U] {s : Ledger.State U} {r : Request U}
  {sign : Sign U Sig} {q : State U Sig} {y x : U} {i c cap : ℕ}
  {fee : Note U Sig → ℕ}

def cost (fee : Note U Sig → ℕ) (ps : Archive U Sig) := (ps.map fee).sum

def charge (fee : Note U Sig → ℕ) (sign : Sign U Sig) (y : U) (i : ℕ)
    (s : Ledger.State U) (q : State U Sig) (r : Request U) :=
  if Trace.touch s r y = some i then
    cost fee (Trace.advance sign y s r q).files - cost fee q.files
  else 0

def bill (fee : Note U Sig → ℕ) (sign : Sign U Sig) (y : U) (i : ℕ)
    (s : Ledger.State U) (q : State U Sig) : List (Request U) → ℕ
  | [] => 0
  | r :: rs => charge fee sign y i s q r +
      bill fee sign y i (Ledger.step s r) (Trace.advance sign y s r q) rs

theorem row_ordinary (sent : Ledger.plan s r = .receive y i)
    (row : (s.hist.event i).row = some x) : s.hist.dag.past i ⊆ s.hist.inbox y := by
  have gate := exception sent
  have none : directed (s.hist.event i) = none := by
    cases eq : s.hist.event i <;> simp [eq, Event.row, directed] at row ⊢
  have main := gate.resolve_right (by simp [none])
  simp only [ordinary, Bool.and_eq_true, decide_eq_true_eq] at main
  exact main.2

theorem charge_hit (ok : Trace.Tracked sign y s q c)
    (price : ∀ p, p.body.length ≤ 4 → fee p ≤ cap)
    (hit : Trace.touch s r y = some i) (row : ((Ledger.step s r).hist.event i).row = some x) :
    charge fee sign y i s q r ≤ if y ≠ x then cap else 0 := by
  rw [charge, ite_eq_left hit]
  unfold Trace.touch at hit
  cases sent : Ledger.plan s r with
  | publish e =>
    rw [(Trace.published sent sign y q).1, Nat.sub_self]
    exact Nat.zero_le _
  | receive u j =>
    simp [sent] at hit
    obtain ⟨rfl, rfl⟩ := hit
    obtain ⟨_, _, known, fresh, _, _⟩ := Ledger.receive_origin sent
    rw [(Ledger.step_extends s r).event _ known] at row
    have different : y ≠ x := by
      intro eq
      have mine := s.hist.mine _ known
      rw [Event.author_of_row row, ← eq] at mine
      exact fresh mine
    rw [ite_eq_left different]
    rcases (ok.ordinary sent (row_ordinary sent row)).2.2 with old | ⟨rs, _, len, eq⟩
    · rw [old, Nat.sub_self]
      exact Nat.zero_le _
    · rw [eq, cost, cost, List.map_cons, List.sum_cons, Nat.add_sub_cancel]
      exact price _ len
  | _ => simp [sent] at hit

theorem bill_le (ok : Trace.Tracked sign y s q c)
    (price : ∀ p, p.body.length ≤ 4 → fee p ≤ cap)
    (rs : List (Request U)) (row : ((Ledger.run s rs).hist.event i).row = some x) :
    bill fee sign y i s q rs ≤ if y ∈ sites s i rs ∧ y ≠ x then cap else 0 := by
  induction rs generalizing s q c with
  | nil => simp [bill]
  | cons r rs ih =>
    have tail := ih (ok.step r) row
    simp only [bill, sites, List.mem_append]
    by_cases head : y ∈ once s i r
    · have no : y ∉ sites (Ledger.step s r) i rs :=
        fun m ↦ (sites_new m).1 (once_new head).2
      have hit := once_iff.mp head
      have known := (Trace.touched hit).1
      rw [Ledger.run_cons, (Ledger.run_extends (Ledger.step s r) rs).event i known] at row
      have first := charge_hit ok price hit row
      simp only [head, no, true_or, true_and, false_and, ite_false] at tail ⊢
      omega
    · have miss := mt once_iff.mpr head
      rw [charge, ite_eq_right miss, Nat.zero_add]
      simpa only [head, false_or] using tail

def total [Fintype U] (fee : Note U Sig → ℕ) (sign : Sign U Sig)
    (anchor : U) (i : ℕ) (rs : List (Request U)) :=
  ∑ y, bill fee sign y i (Ledger.init anchor) State.empty rs

theorem total_le [Fintype U] (sign : Sign U Sig)
    (price : ∀ p, p.body.length ≤ 4 → fee p ≤ cap)
    (anchor : U) (rs : List (Request U))
    (known : i ∈ (Ledger.run (Ledger.init anchor) rs).hist.seen)
    (row : ((Ledger.run (Ledger.init anchor) rs).hist.event i).row = some x) :
    let g := (Ledger.run (Ledger.init anchor) rs).hist
    let n := (audience g i).card
    let extra := (cross (Ledger.init anchor) i rs).card
    total fee sign anchor i rs ≤ (n - 1 + extra) * cap := by
  let g := (Ledger.run (Ledger.init anchor) rs).hist
  let a := audience g i
  let f := cross (Ledger.init anchor) i rs
  let ys := sites (Ledger.init anchor) i rs
  let paid := Finset.univ.filter fun y ↦ y ∈ ys ∧ y ≠ x
  have auth := (Trace.tracked sign anchor anchor rs).issued i known
  have who : (g.event i).author = x := Event.author_of_row row
  have owner : x ∈ a := Roster.mem_members.mpr (who ▸ auth)
  have none : directed (g.event i) = none := by
    change (g.event i).row = some x at row
    cases eq : g.event i <;> simp [eq, Event.row, directed] at row ⊢
  have sub : paid ⊆ a.erase x ∪ f := by
    intro y mem
    obtain ⟨hit, diff⟩ := (Finset.mem_filter.mp mem).2
    by_cases active : y ∈ a
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨diff, active⟩)
    rcases classify hit with same | main | spare
    · exact (diff (same.trans who)).elim
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr main, active⟩)
    · exact (by rw [none] at spare; cases spare)
  have size : paid.card ≤ a.card - 1 + f.card := by
    rw [← Finset.card_erase_of_mem owner]
    exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  calc
    _ ≤ ∑ y : U, if y ∈ ys ∧ y ≠ x then cap else 0 :=
      Finset.sum_le_sum fun y _ ↦ bill_le (Trace.start sign y anchor) price rs row
    _ = paid.card * cap := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right cap size

end Proofs.BeeKEM.Variants.C1.Head.Fan
