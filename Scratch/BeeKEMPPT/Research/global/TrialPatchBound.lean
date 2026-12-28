import Scratch.BeeKEMPPT.Research.global.TrialLengths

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

def Short (W : Wire P) (z N B : ℕ) (v : Patch (P z)) : Prop :=
  ((W.pk z v.personal).length ≤ N ∧ ∀ y ∈ v.layers, (W.pk z y.pk).length ≤ N) ∧
    (patchCode W z v).length ≤ B

theorem short_input (W : Wire P) (z N B : ℕ) (v : Patch (P z))
    (small : (patchCode W z v).length ≤ N) (fit : (patchCode W z v).length ≤ B) :
    Short W z N B v := by
  rw [patchCode, size_pair] at small
  refine ⟨⟨by omega,fun y hy ↦ ?_⟩, fit⟩
  have cap := MessageSize.entry (List.mem_map_of_mem (f:=versionCode W z) hy)
  rw [versionCode, size_pair] at cap
  omega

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

variable (g : Public.Group (User (m z)) (P z)) (u : User (m z)) (lt : g.rank < q z+2)
    (valid : ∀ k, (S.K z).sk (x k).1 = (x k).2)
include valid lt

theorem normal_short (i : Wide.Slot (q z)) :
    let τ := localTape S z (Varying.positive q z) w x T i
    let path := Record.Original.direct (localKeys S z w x i) τ.dummy τ.coins u (g.tree u)
    (W.pk z g.net.initial).length ≤ cap →
    (∀ k ∈ g.seen, MsgKeys (fun y ↦ (W.pk z y).length ≤ cap) (g.net.msg k)) →
    Short W z cap depthBound path := by
  intro τ path init msgs
  have depth := height z g u lt
  have eq := ordinary_value p z a w i x T valid u (g.tree u) (materialize_fits _ _).perfect depth
  let row := fun j ↦ wrapped p z i.val j u.val Ω pool grid (treeCode W z (g.tree u))
  have own : left (keyAt p z Ω pool i.val 0) = W.pk z path.personal := by
    simpa only [ordinary, patchCode, left_pair] using congrArg left eq
  have layers : ((List.range (g.tree u).depth).map row).reverse =
      path.layers.map (versionCode W z) := by
    apply (encList encBits).injective
    simpa only [ordinary, patchCode, right_pair, treeDepth_value] using congrArg right eq
  rw [keyAt_value, pairCode, left_pair] at own
  have small := key_length p z a w x T msg i 0
  rw [own] at small
  refine ⟨⟨small,fun v hv ↦ ?_⟩,?_⟩
  · have mem := List.mem_map_of_mem (f:=versionCode W z) hv
    rw [← layers, List.mem_reverse] at mem
    obtain ⟨j, _, he⟩ := List.mem_map.mp mem
    have key := congrArg left he
    simp only [row, wrapped, left_pair, keyAt_value, pairCode, versionCode] at key
    rw [← key]
    exact key_length p z a w x T msg i _
  · rw [patchCode, ← layers, padSize]
    refine le_trans ?_ (Nat.le_add_left _ _)
    refine pairBudget_le small (listBudget_le ?_ ?_)
    · simpa using depth
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    exact wrapped_length p z i ⟨j,(List.mem_range.mp hj).trans_le depth⟩ Ω pool msg T g u lt init msgs

omit valid lt in
theorem depth_enough (Q H N : ℕ) : H ≤ patchBudget Q H N := by
  have grow : H ≤ listBudget H (MessageSize.versionBudget Q N) := by
    exact Nat.le_mul_of_pos_right H (Nat.succ_pos _)
  exact grow.trans (Nat.le_add_left _ _)

end

#print axioms normal_short
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun
