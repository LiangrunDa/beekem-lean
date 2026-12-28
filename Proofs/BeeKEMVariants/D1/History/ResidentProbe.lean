module

public import Proofs.BeeKEMVariants.D1.History.ResidentFamily
public import Proofs.BeeKEMVariants.D1.History.LocalSharedStream

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Resident

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

noncomputable def directory (d k : ℕ) : Schedule (population d k) :=
  Classical.choose (exists_schedule (population d k))

theorem directory_ok (d k : ℕ) : Certified (directory d k) :=
  Classical.choose_spec (exists_schedule (population d k))

noncomputable def preparedInput (d k : ℕ) := prep (directory d k) (table d k)

noncomputable def writes (d k : ℕ) (y : Probe.Bits d) :=
  fetch (directory d k).addr (population d k).root (choicesOf y)

noncomputable def ask (d k : ℕ) (f : Probe.Row d k) (b : Probe.Bits k) :=
  request (directory d k) (code f b)

noncomputable def memory (d k : ℕ) (y : Probe.Bits d) :=
  state (directory d k) (table d k) (choicesOf y)

def query (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) : Prop :=
  Ledger.delivery (memory d k y) ((population d k).a (code f b)) ((directory d k).num (code f b))
    (population d k).root = some (number (w := 2*d) (code f b))

theorem before_query (d k : ℕ) (y : Probe.Bits d) :
    AtStation (directory d k) (table d k) (choicesOf y) :=
  at_station _ (directory_ok d k) _ _ (choice_distinct y)

theorem end_query (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    Result (directory d k) (table d k) (choicesOf y) (code f b) :=
  result _ (directory_ok d k) _ _ (choice_distinct y) _

theorem query_iff (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    query d k y f b ↔ ∀ j, y (f j) = b j := by
  apply (end_query d k y f b).deliver.trans
  rw [table_at,labels_iff]

theorem same_query (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    query d k y f b ↔ D1LocalShared.query d k y f b :=
  (query_iff d k y f b).trans (D1LocalShared.query_iff d k y f b).symm

theorem paid_query (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    let g := (memory d k y).hist
    Policy.paid g.dag g.event (g.inbox (population d k).root) (population d k).root
      (number (w := 2*d) (code f b)) = true ↔ ∀ j, y (f j) = b j := by
  apply (end_query d k y f b).paid.trans
  rw [table_at,labels_iff]

theorem accepts_iff (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    Accepted (Ledger.init (population d k).root)
      (preparedInput d k ++ writes d k y ++ [ask d k f b]) ↔ ∀ j, y (f j) = b j := by
  apply (end_query d k y f b).accept.trans
  rw [table_at,labels_iff]

theorem decision_query (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    Ledger.plan (memory d k y) (ask d k f b) =
      if ∀ j, y (f j) = b j then .receive (population d k).root (number (w := 2*d) (code f b))
      else .deny := by
  apply (end_query d k y f b).plan.trans
  simp only [table_at,labels_iff]

noncomputable def stageAt (d k : ℕ) (y : Probe.Bits d) (n : ℕ) :=
  state (directory d k) (table d k) (segment y n)

noncomputable def stepOf (d k : ℕ) (i : Fin d) (v : Bool) :=
  let addr := (directory d k).addr (label i v)
  Request.deliver addr.1 addr.2 ((population d k).root)

theorem stage_zero (d k : ℕ) (y : Probe.Bits d) :
    stageAt d k y 0 = execute (population d k) (preparedInput d k) := by
  simp [stageAt,state,receiving,D1LocalShared.segment,fetch,preparedInput]

theorem stage_end (d k : ℕ) (y : Probe.Bits d) :
    stageAt d k y d = memory d k y := by
  rw [stageAt,D1LocalShared.segment,List.take_of_length_le (choice_count y).le]
  rfl

theorem stage_step (d k : ℕ) (y : Probe.Bits d) (i : Fin d) :
    let t := stageAt d k y i.val
    let q := stepOf d k i (y i)
    Ledger.plan t q = .receive ((population d k).root) ((directory d k).old (label i (y i))) ∧
      stageAt d k y (i.val+1) = Ledger.step t q := by
  have no : label i (y i) ∉ segment y i.val := by
    have no := segment_nodup y (i.val+1)
    rw [segment_step] at no
    exact fun hit ↦ (List.nodup_append.mp no).2.2 _ hit _ (List.mem_singleton_self _) rfl
  have yes := send_next (directory d k) (table d k) _ (segment_nodup y i.val) no
  refine ⟨yes.1,?_⟩
  rw [stageAt,segment_step]
  exact yes.2.2

theorem stage_same (d k : ℕ) (y z : Probe.Bits d) (n : ℕ)
    (same : ∀ i : Fin d, i.val < n → y i = z i) :
    stageAt d k y n = stageAt d k z n := by
  have eq : segment y n = segment z n := by
    rw [D1LocalShared.segment,D1LocalShared.segment,choicesOf,choicesOf,← List.map_take,← List.map_take]
    apply List.map_congr_left
    intro i mem
    obtain ⟨j,h,get⟩ := List.getElem_of_mem mem
    rw [List.getElem_take,List.getElem_finRange] at get
    have lt : j < n := h.trans_le (List.length_take_le _ _)
    rw [same i (by rw [← get]; exact lt)]
  rw [stageAt,stageAt,eq]

theorem writes_count (d k : ℕ) (y : Probe.Bits d) : (writes d k y).length = d := by
  rw [writes,fetch,List.length_map,choice_count]

theorem total_cost (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    let r := columns d k
    let qs := preparedInput d k ++ writes d k y ++ [ask d k f b]
    qs.length = 3+13*d+13*r+mass (table d k) ∧
    qs.length ≤ 3+13*d+(13+k)*r ∧
    (execute (population d k) qs).hist.seen.card = 1+8*d+7*r ∧
    ∀ init, List.IsPrefix init qs → Small (execute (population d k) init).hist ∧
      Clean (execute (population d k) init).hist (execute (population d k) init).hist.seen
        (population d k).root := by
  have run := end_query d k y f b
  obtain ⟨eq,seen⟩ := run.totals
  rw [choice_count] at eq
  have := table_mass d k
  dsimp only
  change (requests (directory d k) (table d k) (choicesOf y) (code f b)).length = _ ∧
    (requests (directory d k) (table d k) (choicesOf y) (code f b)).length ≤ _ ∧ _
  rw [eq,Nat.add_mul]
  exact ⟨by omega,by omega,seen.trans (by omega),run.prefixes⟩

end BeeKEMVariants.Dynamic.D1Resident
