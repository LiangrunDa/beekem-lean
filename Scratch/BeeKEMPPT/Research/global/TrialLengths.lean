import Scratch.BeeKEMPPT.Research.global.TrialSpace

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

open TreeStack (size_pair size_unary)
open MessageSize (Bounded patchBudget)

theorem craft_length (z : ℕ) (i : Wide.Slot (q z)) (j : Fin (Varying.height q z))
    (ω pairs table msg peers : Word)
    (le : peers.length ≤ listBudget (q z+2) (limit p z ω pairs table msg)) :
    (craft p z i.val j.val ω pairs table peers).length ≤ room p z ω pairs table msg := by
  apply (fits p).choose_spec.2 _ (z,i.val,j.val,ω,pairs,table,peers)
  simp only [feedCode, length_encProd, size_unary, encBits_apply, pairBudget]
  omega

theorem wrapped_length (z : ℕ) (i : Wide.Slot (q z)) (j : Fin (Varying.height q z))
    (ω pairs msg : Word) (T : Wide.Table (P z) (m z) (q z) (Varying.height q z))
    (g : Public.Group (User (m z)) (P z)) (u : User (m z)) (lt : g.rank < q z+2) :
    let table := publicCode W z (allKeys T)
    let N := limit p z ω pairs table msg
    (W.pk z g.net.initial).length ≤ N →
    (∀ k ∈ g.seen, MsgKeys (fun y ↦ (W.pk z y).length ≤ N) (g.net.msg k)) →
    (wrapped p z i.val j.val u.val ω pairs table (treeCode W z (g.tree u))).length ≤
      room p z ω pairs table msg := by
  intro table N init msgs
  apply craft_length p z i j ω pairs table msg
    (targetList (Fields.get table (spareId (m z) (Varying.height q z) i.val j.val))
      (treeSibling u.val j.val (treeCode W z (g.tree u))))
  have spare : Fields.get table (spareId (m z) (Varying.height q z) i.val j.val) =
      W.pk z (T (Wide.spare i j)) := by
    rw [← spare_id, show table = arr (fun v ↦ W.pk z (allKeys T v)) from rfl, get_arr, allKeys,
      Equiv.symm_apply_apply]
  rw [spare, treeSibling_value, TreeStack.keys, targetList_value]
  apply listBudget_le
  · rw [List.length_map]
    exact Wide.Meter.targets_length (Wide.Meter.fits (MessageSize.room g lt) u) T i u j
  intro v hv
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
  rw [Version.targets] at hy
  split at hy
  · obtain rfl := List.mem_singleton.mp hy
    have h := MessageSize.field (fun a ↦ W.pk z (allKeys T a))
      (Wide.code (m z) (q z) (Varying.height q z) (Wide.spare i j))
    rw [allKeys, Equiv.symm_apply_apply] at h
    exact h.trans (show table.length ≤ N by unfold N limit; omega)
  · have src : Provenance g.net g.seen (g.tree u) := materialize_provenance (g.sub u)
    exact MessageSize.resolve init msgs (MessageSize.sibling src u j.val) hy

section
variable (z : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z)))
    (T : Wide.Table (P z) (m z) (q z) (Varying.height q z))
    (msg : Word)
local notation "Ω" => join S z a w
local notation "pool" => poolCode S W z x
local notation "grid" => publicCode W z (allKeys T)
local notation "cap" => limit p z Ω pool grid msg
local notation "depthBound" => padSize p z Ω pool grid msg

theorem old_length (i : Fin (Wide.count (m z) (q z) (Varying.height q z))) :
    (W.pk z (x i).1).length ≤ cap := by
  have key := MessageSize.field (fun k ↦ pairCode S W z (x k)) i
  rw [pairCode, size_pair] at key
  have le : (W.pk z (x i).1).length ≤ (pool).length := by
    unfold poolCode
    omega
  unfold limit
  omega

theorem key_length (i : Wide.Slot (q z)) (j : ℕ) :
    (W.pk z (localKeys S z w x i j).1).length ≤ cap := by
  by_cases small : j < Varying.height q z
  · rw [localKeys, dite_eq_left small]
    exact old_length p z a w x T msg _
  · have eq : backups p z Ω pool = arr (fun b : Wide.Slot (q z) ↦
        pairCode S W z (localKeys S z w x b (Varying.height q z))) :=
      tab_eq fun b ↦ keyAt_value p z a w b x _
    have key := MessageSize.field (fun b : Wide.Slot (q z) ↦
        pairCode S W z (localKeys S z w x b (Varying.height q z))) i
    rw [← eq, pairCode, size_pair, localKeys, dite_eq_right (Nat.lt_irrefl _)] at key
    rw [localKeys, dite_eq_right small]
    unfold limit
    omega

end

#print axioms key_length
#print axioms wrapped_length
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun
