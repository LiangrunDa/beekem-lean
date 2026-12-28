module

public import Proofs.BeeKEM.Security.LiveAgreementObserve

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe

open Cost (Tick)
open IdealSecret SingleChallenge Wide.Select.Common.Pack

variable {U Ω R : Type} {P : Suite} {n k j q : Nat}

variable [DecidableEq U]

abbrev Test (U : Type) := DAG → List (Query U) → Request U → Tick Bool

def inspect (test : Test U) (v : State U) (r : Request U) : Tick Bool :=
  let a := test v.dag v.log r
  ⟨a.value,a.steps + Cost.scanBound v.logRev.length 4 + 6⟩

def policy (test : Test U) : Live.Monitor.Policy U R (State U) where
  boot _ := ⟨start,2⟩
  allow := inspect test
  step v r _ := step v r

def nodes (s : Syntax.State U) : View := s.elim ∅ Public.Group.seen

structure Sized (v : State U) (i : Nat) : Prop where
  length : v.log.length = i
  views : Cost.ViewBound v.log i
  history : (nodes v.s).card ≤ i

omit [DecidableEq U] in
theorem sized_start : Sized (start (U := U)) 0 :=
  ⟨rfl,fun _ _ mem ↦ (List.not_mem_nil mem).elim,le_rfl⟩

theorem nodes_step (s : Syntax.State U) (r : Request U) :
    (nodes (Syntax.step s r).state).card ≤ (nodes s).card+1 := by
  cases r with
  | create _ xs =>
    cases xs <;> cases s <;> exact Nat.le_succ _
  | add | remove | update =>
    cases s with
    | none => exact Nat.le_succ _
    | some g =>
      rw [Syntax.step,Syntax.ordinary] <;> try (intros; contradiction)
      split
      · exact Finset.card_insert_le g.rank g.seen
      exact Nat.le_succ _
  | deliver u c x =>
    cases s with
    | none => exact Nat.le_succ _
    | some g =>
      rw [Syntax.step,Syntax.ordinary,Public.Group.deliver] <;> try (intros; contradiction)
      split
      · exact Nat.le_succ _
      split
      · split <;> exact Nat.le_succ _
      exact Nat.le_succ _
  | _ => exact Nat.le_succ _

theorem local_size (s : Syntax.State U) (r : Request U)
    (x : U) (t : View) (isView : Query.compromise x t = r.record (Syntax.step s r)) :
    t.card ≤ (nodes s).card := by
  cases r with
  | compromise u =>
    obtain ⟨rfl,rfl⟩ := Query.compromise.inj isView
    cases s with
    | none => exact le_rfl
    | some g => exact Finset.card_le_card (g.sub x)
  | _ => contradiction

theorem Sized.step {v : State U} {i : Nat} (h : Sized v i) (r : Request U) :
    Sized (Observe.step v r).value (i+1) := by
  refine ⟨by rw [step_log,List.length_append,h.length]; rfl,?_,
    (nodes_step v.s r).trans (Nat.succ_le_succ h.history)⟩
  intro x t mem
  rw [step_log,List.mem_append,List.mem_singleton] at mem
  rcases mem with old | new
  · exact (h.views x t old).trans (Nat.le_succ _)
  exact ((local_size _ _ _ _ new).trans h.history).trans (Nat.le_succ _)

variable {test : Test U} {i u : Nat} {v : State U}

theorem sized (h : (policy (R := R) test).Seen i v) : Sized v i := by
  induction h with
  | start => exact sized_start
  | after _ _ _ ih => exact ih.step _

def Priced (test : Test U) (q u : Nat) : Prop :=
  ∀ v : State U, ∀ i, Sized v i → i < q → ∀ r, (test v.dag v.log r).steps ≤ u

def charge (q u : Nat) := u + Cost.scanBound q 4 + 15

theorem policy_within (R : Type) (fast : Priced test q u) :
    (policy (R := R) test).Within q (charge q u) := by
  constructor
  · intro _
    change 2 ≤ charge q u
    unfold charge
    omega
  · intro i s seen lt r
    have h := sized seen
    have len : s.logRev.length ≤ q := by
      simpa [State.log] using (h.length.trans_le lt.le)
    have price := Nat.add_le_add (fast s i h lt r) (Cost.scan_mono len (le_refl 4))
    exact Nat.add_le_add price (by decide : 6 ≤ 15)
  intro _ _ _ _ _ _ _
  exact Nat.le_add_left _ _

theorem charge_poly {q u : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u) :
    PolyBound (fun z ↦ charge (q z) (u z)) :=
  (pu.add (Cost.scan_poly pq (PolyBound.const 4))).add (PolyBound.const 15)

def gate (d : Nat) : Test U := fun g qs _ ↦ Cost.check g d qs

def check (d : Nat) (v : State U) : Tick Bool :=
  let a := Cost.check v.dag d v.log
  ⟨a.value,a.steps + Cost.scanBound v.logRev.length 4 + 6⟩

theorem check_iff (d : Nat) (v : State U) :
    (check d v).value = true ↔ BeePred v.dag d v.log :=
  Cost.check_iff ..

theorem gate_priced (d q : Nat) : Priced (gate (U := U) d) q (Cost.checkBound q q) := by
  intro s i ok lt r
  exact Cost.check_steps (ok.length.trans_le lt.le)
    (fun x t mem ↦ (ok.views x t mem).trans lt.le)

theorem gate_within (R : Type) (d q : Nat) :
    (policy (R := R) (gate (U := U) d)).Within q (charge q (Cost.checkBound q q)) :=
  policy_within R (gate_priced d q)

theorem gate_poly {q : Nat → Nat} (pq : PolyBound q) :
    PolyBound (fun z ↦ charge (q z) (Cost.checkBound (q z) (q z))) :=
  charge_poly pq (Cost.check_poly pq pq)

end Observe

end Proofs.BeeKEM.Security.Live.Agreement
