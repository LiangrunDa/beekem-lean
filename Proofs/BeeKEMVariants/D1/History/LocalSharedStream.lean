module

public import Proofs.BeeKEMVariants.D1.History.LocalSharedProbe

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalShared

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

variable {d : ℕ}

def segment (y : Probe.Bits d) (n : ℕ) := (choicesOf y).take n

noncomputable def stageAt (d k : ℕ) (y : Probe.Bits d) (n : ℕ) :=
  station (agenda d k) (table d k) (reader d k) (segment y n)

noncomputable def stepOf (d k : ℕ) (i : Fin d) (v : Bool) :=
  let addr := (agenda d k).addr (label i v)
  Request.deliver addr.1 addr.2 (recipient d k)

theorem stage_zero (d k : ℕ) (y : Probe.Bits d) :
    stageAt d k y 0 = execute (population d k) (build d k) := by
  simp [stageAt,station,late,segment,fetch,build]

theorem stage_end (d k : ℕ) (y : Probe.Bits d) :
    stageAt d k y d = state d k y := by
  rw [stageAt,segment,List.take_of_length_le (choice_count y).le]
  rfl

theorem segment_nodup (y : Probe.Bits d) (n : ℕ) : (segment y n).Nodup :=
  (choice_distinct y).take

theorem segment_step (y : Probe.Bits d) (i : Fin d) :
    segment y (i.val+1) = segment y i.val ++ [label i (y i)] := by
  have lt : i.val < (choicesOf y).length := i.isLt.trans_eq (choice_count y).symm
  rw [segment,segment,List.take_succ_eq_append_getElem lt]
  simp only [choicesOf,List.getElem_map,List.getElem_finRange]
  rfl

theorem stage_step (d k : ℕ) (y : Probe.Bits d) (i : Fin d) :
    let t := stageAt d k y i.val
    let q := stepOf d k i (y i)
    Ledger.plan t q = .receive (recipient d k) ((agenda d k).old (label i (y i))) ∧
      stageAt d k y (i.val+1) = Ledger.step t q := by
  have no : label i (y i) ∉ segment y i.val := by
    have no := segment_nodup y (i.val+1)
    rw [segment_step] at no
    exact fun hit ↦ (List.nodup_append.mp no).2.2 _ hit _ (List.mem_singleton_self _) rfl
  have yes := next_step (agenda d k) (table d k) (reader d k) _ (segment_nodup y i.val) no
  refine ⟨yes.1,?_⟩
  rw [stageAt,segment_step]
  exact yes.2.2

theorem stage_same (d k : ℕ) (y z : Probe.Bits d) (n : ℕ)
    (same : ∀ i : Fin d, i.val < n → y i = z i) :
    stageAt d k y n = stageAt d k z n := by
  have eq : segment y n = segment z n := by
    rw [segment,segment,choicesOf,choicesOf,← List.map_take,← List.map_take]
    apply List.map_congr_left
    intro i mem
    obtain ⟨j,h,get⟩ := List.getElem_of_mem mem
    rw [List.getElem_take,List.getElem_finRange] at get
    have lt : j < n := h.trans_le (List.length_take_le _ _)
    rw [same i (by rw [← get]; exact lt)]
  rw [stageAt,stageAt,eq]

end BeeKEMVariants.Dynamic.D1LocalShared
