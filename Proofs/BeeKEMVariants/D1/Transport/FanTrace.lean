module

public import Proofs.BeeKEMVariants.D1.Transport.FanDirect

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Fan

open Security

variable {U Sig : Type} [LinearOrder U] {y : U} {s : Ledger.State U}
  {i : ℕ} {r : Request U} {rs : List (Request U)}

def once (s : Ledger.State U) (i : ℕ) (r : Request U) : List U :=
  match Ledger.plan s r with
  | .publish a => if s.hist.rank = i then [a.author] else []
  | .receive x j => if j = i then [x] else []
  | _ => []

def sites (s : Ledger.State U) (i : ℕ) : List (Request U) → List U
  | [] => []
  | r :: rs => once s i r ++ sites (Ledger.step s r) i rs

theorem once_iff : y ∈ once s i r ↔ Trace.touch s r y = some i := by
  unfold once Trace.touch
  cases Ledger.plan s r <;> simp [and_comm]

theorem once_nodup (s : Ledger.State U) (i : ℕ) (r : Request U) :
    (once s i r).Nodup := by
  unfold once
  cases Ledger.plan s r <;> simp <;> split <;> simp

theorem once_new (m : y ∈ once s i r) :
    i ∉ s.hist.inbox y ∧ i ∈ (Ledger.step s r).hist.inbox y := by
  obtain ⟨_, fresh, eq, _⟩ := Trace.touched (once_iff.mp m)
  exact ⟨fresh, by rw [eq]; exact Finset.mem_union.mpr (.inr (Finset.mem_insert_self ..))⟩

theorem sites_new (m : y ∈ sites s i rs) :
    i ∉ s.hist.inbox y ∧ i ∈ (Ledger.run s rs).hist.inbox y := by
  induction rs generalizing s with
  | nil => simp [sites] at m
  | cons r rs ih =>
    rw [sites, List.mem_append] at m
    rcases m with head | tail
    · have n := once_new head
      exact ⟨n.1, (Ledger.run_extends (Ledger.step s r) rs).inbox y n.2⟩
    · have n := ih tail
      exact ⟨fun old ↦ n.1 ((Ledger.step_extends s r).inbox y old), n.2⟩

theorem sites_nodup (s : Ledger.State U) (i : ℕ) (rs : List (Request U)) :
    (sites s i rs).Nodup := by
  induction rs generalizing s with
  | nil => simp [sites]
  | cons r rs ih =>
    rw [sites, List.nodup_append]
    refine ⟨once_nodup .., ih _, ?_⟩
    rintro _ h _ k rfl
    exact (sites_new k).1 (once_new h).2

theorem advance_le (sign : Sign U Sig) (y : U) (s : Ledger.State U) (i : ℕ)
    (r : Request U) (q : State U Sig) :
    volume i (Trace.advance sign y s r q) ≤ volume i q + if y ∈ once s i r then 1 else 0 := by
  unfold Trace.advance
  simp only [once_iff]
  cases hit : Trace.touch s r y with
  | none => simp
  | some j =>
    simp only [Option.some.injEq]
    exact next ..

theorem drive_le (sign : Sign U Sig) (y : U) (s : Ledger.State U) (i : ℕ)
    (q : State U Sig) (rs : List (Request U)) :
    volume i (Trace.drive sign y s q rs) ≤ volume i q + if y ∈ sites s i rs then 1 else 0 := by
  induction rs generalizing s q with
  | nil => simp [sites, Trace.drive]
  | cons r rs ih =>
    rw [sites, Trace.drive]
    have step := advance_le sign y s i r q
    have tail := ih (Ledger.step s r) (Trace.advance sign y s r q)
    by_cases head : y ∈ once s i r
    · have later : y ∉ sites (Ledger.step s r) i rs :=
        fun k ↦ (sites_new k).1 (once_new head).2
      simp only [List.mem_append, head, later, ite_false, ite_true, true_or] at step tail ⊢
      omega
    · simp only [List.mem_append, head, ite_false, false_or] at step ⊢
      omega

theorem direct (sign : Sign U Sig) (y anchor : U) (i : ℕ) (rs : List (Request U)) :
    let q := Trace.endpoint sign y anchor rs
    volume i q ≤ if y ∈ sites (Ledger.init anchor) i rs then 1 else 0 := by
  have bound := drive_le sign y (Ledger.init anchor) i State.empty rs
  rw [show volume i (State.empty : State U Sig) = 0 from rfl, Nat.zero_add] at bound
  exact bound

theorem archived_le (sign : Sign U Sig) (y anchor : U) (i : ℕ) (rs : List (Request U)) :
    archived i (Trace.endpoint sign y anchor rs).files ≤
      if y ∈ sites (Ledger.init anchor) i rs then 1 else 0 :=
  (Nat.le_add_left ..).trans (direct sign y anchor i rs)

theorem all_direct [Fintype U] (sign : Sign U Sig) (anchor : U) (i : ℕ)
    (rs : List (Request U)) :
    ∑ y, archived i (Trace.endpoint sign y anchor rs).files ≤
      (sites (Ledger.init anchor) i rs).length := by
  let ys := sites (Ledger.init anchor) i rs
  have eq : (Finset.univ.filter fun y ↦ y ∈ ys) = ys.toFinset := by ext; simp
  calc
    _ ≤ ∑ y : U, if y ∈ ys then 1 else 0 :=
      Finset.sum_le_sum fun y _ ↦ archived_le sign y anchor i rs
    _ = _ := by
      rw [← Finset.sum_filter, eq, Finset.sum_const, smul_eq_mul, mul_one,
        List.toFinset_card_of_nodup (sites_nodup ..)]

end Proofs.BeeKEM.Variants.C1.Head.Fan
