module

public import Proofs.BeeKEM.Security.LiveGuard

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

variable {U : Type} [DecidableEq U] {P : Suite} {i k : Nat}
    {g : Group U P} {s : State U P} {roots : Root U P → Prop} {p : Root U P}

theorem covered_some_iff : Covered (some g) roots ↔ g.Tracks roots :=
  ⟨fun h ↦ h g rfl, Covered.of_some⟩

namespace Group

theorem tracks_publish_iff (u : U) (msg : Message U P) :
    (g.publish u msg).Tracks roots ↔ g.Tracks roots ∧
      (match msg with
       | .update .. => roots ⟨u, g.rank, g.tree u⟩
       | _ => True) := by
  constructor
  · intro all
    constructor
    · intro j hj update
      have old : (g.publish u msg).net.isUpdate j = true := by
        change (g.network u msg).isUpdate j = true
        rw [Network.isUpdate, (g.unchanged u msg).msg j hj]
        exact update
      rw [← rootAt_old u msg hj]
      exact all _ (Finset.mem_insert_of_mem hj) old
    · cases msg with
      | update a path ds =>
        let m := Message.update a path ds
        have current : (g.publish u m).net.isUpdate g.rank = true := by
          change (g.network u m).isUpdate g.rank = true
          rw [Network.isUpdate, show (g.network u m).msg g.rank = m from ite_eq_left rfl]
        rw [← g.rootAt_new u m]
        exact all _ (Finset.mem_insert_self _ _) current
      | _ => trivial
  · exact fun h ↦ h.1.publish u msg h.2

theorem tracks_deliver_iff (u : U) (c : Nat) (x : U) :
    Covered (g.deliver u c x).state roots ↔ Covered (some g) roots := by
  unfold deliver
  split
  · rfl
  · split
    · split
      · change Covered (some _) _ ↔ _
        rw [covered_some_iff, covered_some_iff]
        rfl
      · rfl
    · rfl

theorem rootAt_read {u : U} {c : Nat} (got : g.root u c = some p) :
    g.rootAt p.op = p := by
  unfold root at got
  obtain ⟨j, _, hit⟩ := Option.bind_eq_some_iff.mp got
  split at hit
  · rename_i ok
    obtain rfl := Option.some.inj hit
    simp only [rootAt, ok.2.1]
  · contradiction

end Group

def Approved (i : Nat) (pick : Root U P → Bool) (g : Option (Group U P)) : Prop :=
  Covered g (fun p ↦ p.op = i+1 → pick p = true)

theorem approved_read {u : U} {c : Nat} (pick : Root U P → Bool)
    (got : read s u c = some p) (atOp : p.op = i+1) :
    Approved i pick s.1 ↔ pick p = true := by
  refine ⟨fun h ↦ Covered.read (s := s) h got atOp, ?_⟩
  intro chosen
  unfold read at got
  split at got
  · contradiction
  obtain ⟨g, existsG, hit⟩ := Option.bind_eq_some_iff.mp got
  rw [existsG, Approved, covered_some_iff]
  intro j _ _ op
  change j = i+1 at op
  rw [op, ← atOp, Group.rootAt_read hit]
  exact chosen

namespace Inputs

variable (I : Inputs U P) (k : Nat)

theorem plain_positive (s : State U P) (r : Request U)
    (h : Covered s.1 (fun p ↦ 0 < p.op)) :
    Covered (I.plain k s r).state.1 (fun p ↦ 0 < p.op) := by
  apply OpenAt.covered (give := fun _ _ ↦ True) _ h
  cases r with
  | compromise => exact fun _ _ ↦ trivial
  | update =>
    cases s.1 with
    | none => trivial
    | some g => exact fun _ ↦ Nat.succ_pos _
  | _ => cases s.1 <;> trivial

theorem process_mono (g : Option (Group U P)) (r : Request U) :
    boundary g ≤ boundary (I.process k g r).state := by
  cases r with
  | create u xs => cases g <;> cases xs <;> exact le_rfl
  | add | remove | update =>
    cases g with
    | none => exact le_rfl
    | some b =>
      rw [process]
      split
      · exact (Nat.le_succ _).trans_eq (b.issue_rank _ _).symm
      · exact le_rfl
  | deliver u c x =>
    cases g with
    | none => exact le_rfl
    | some b => exact (b.deliver_rank u c x).symm.le
  | _ => cases g <;> exact le_rfl

theorem plain_mono (s : State U P) (r : Request U) :
    boundary s.1 ≤ boundary (I.plain k s r).state.1 := by
  cases r with
  | challenge | reveal => exact le_rfl
  | compromise u => exact I.process_mono k s.1 (.compromise u)
  | _ => exact I.process_mono k s.1 _

theorem process_approved (i : Nat) (pick : Root U P → Bool)
    (g : Option (Group U P)) (r : Request U) :
    Approved i pick (I.process k g r).state ↔ Approved i pick g ∧ permits i pick g r = true := by
  cases r with
  | create u xs =>
    cases g with
    | some => cases xs <;> exact (and_iff_left rfl).symm
    | none =>
      cases xs with
      | nil =>
        exact iff_of_true (Covered.of_some (fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)))
          ⟨covered_none _, rfl⟩
      | cons => exact (and_iff_left rfl).symm
  | add | remove =>
    cases g with
    | none => exact (and_iff_left rfl).symm
    | some b =>
      rw [process]
      split
      · simp only [Approved, Group.issue, covered_some_iff, Group.tracks_publish_iff]
        exact and_congr_right fun _ ↦ iff_of_true trivial rfl
      · exact (and_iff_left rfl).symm
  | update u =>
    cases g with
    | none => exact (and_iff_left rfl).symm
    | some b =>
      rw [process, permits]
      split
      · rename_i legal
        simp only [Approved, Group.issue, covered_some_iff, Group.tracks_publish_iff,
          legal, true_and]
        by_cases same : b.rank = i+1 <;> simp [same]
      · rename_i invalid
        simp [invalid, denied]
  | deliver u c x =>
    cases g with
    | none => exact (and_iff_left rfl).symm
    | some b => exact (b.tracks_deliver_iff u c x).trans (and_iff_left rfl).symm
  | _ => cases g <;> exact (and_iff_left rfl).symm

theorem plain_approved (i : Nat) (pick : Root U P → Bool) (s : State U P) (r : Request U) :
    Approved i pick (I.plain k s r).state.1 ↔ Approved i pick s.1 ∧ permits i pick s.1 r = true := by
  cases r with
  | challenge | reveal =>
    change Approved i pick s.1 ↔ _
    cases s.1 <;> exact (and_iff_left rfl).symm
  | compromise u => exact I.process_approved k i pick s.1 (.compromise u)
  | _ => exact I.process_approved k i pick s.1 _

end Inputs

theorem permits_later {g : Option (Group U P)} (pick : Root U P → Bool) (r : Request U)
    (later : i+1 < boundary g) : permits i pick g r = true := by
  cases r with
  | update u =>
    cases g with
    | none => rfl
    | some b =>
      change i+1 < b.rank at later
      simp [permits, later.ne']
  | _ => cases g <;> rfl

end Proofs.BeeKEM.Security.Live.Public
