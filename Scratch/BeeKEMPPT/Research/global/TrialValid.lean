import Scratch.BeeKEMPPT.Research.global.TrialStages
import Scratch.BeeKEMPPT.Research.fresh_machine.Dual
import Scratch.BeeKEMPPT.Research.matrix.OriginalPre
import Scratch.BeeKEMPPT.Research.matrix.OriginalParameters

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

variable {τ : ℕ → Type} {T : Phase.Private.Tagged P bits m q τ r}
    {run : Dual.Input → Word} (ok : Dual.Spec S W T run)

section
variable (z k : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (i : Wide.Slot (q z)) (b : Front S z (m z) (q z) (Varying.height q z))

local notation "H" => Varying.height q z
local notation "posH" => Varying.positive q z
local notation "A" => localActor T z a
local notation "Q" => label S z b
local notation "pairs" => Record.Original.pool S z b
local notation "encoded" => poolCode S W z pairs
local notation "ω" => join S z a w
local notation "hit" => Record.Original.pre S z posH A k i w Q pairs
local notation "choice" => Record.Original.choose S z posH A k i w Q pairs
local notation "seen" => first S run z k (Fin.val i) ω (Wire.pk W z Q) encoded

include ok

theorem pre_run_value :
    seen = maybeCode (senderCode W z) hit := by
  rw [first, old_value]
  exact ok.before z k a w i Q pairs (fun j ↦ S.pointwise z (b.2 j))

theorem allocation_value :
    allocation (m z) (q z) H i.val encoded seen =
      List.ofFn (fun j ↦ ((choice).2 j).val) := by
  rw [pre_run_value ok z k a w i b, Record.Original.choose, allocation]
  cases he : hit with
  | none =>
    simp only [hasEvent_code, Option.isSome_none, Bool.false_eq_true, ite_false, poolCode,
      len_arr, List.ofFn_const]
  | some v =>
    obtain ⟨u,t⟩ := v
    obtain ⟨depth,cover⟩ := pre_valid S z posH A k i w b
      (Select.Meter.Actor.select_queries _) (Nat.lt_succ_self _) he
    simp only [hasEvent_code, Option.isSome_some, ite_true, dite_eq_left depth]
    simp only [maybeCode, present, right_pair, senderCode, left_pair, unaryWord_length]
    exact Assignment.plan_value S W z i u t pairs posH depth cover

theorem second_value (f : Fin (Varying.height q z) → (P z).PK) (P0 : (P z).PK)
    (C : Wide.Index (m z) (q z) (Varying.height q z) → (P z).CT) (y : Bits (bits z)) :
    second run (m z) (q z) H z k i.val ω (W.pk z Q) encoded seen
        (publicCode W z f) (W.pk z P0) (cipherCode W z C) (List.ofFn y) =
      post S z posH A k i w (choice).1 f P0 C y := by
  rw [pre_run_value ok z k a w i b, Record.Original.choose, second, post]
  cases he : hit with
  | none => rfl
  | some v =>
    obtain ⟨u,t⟩ := v
    obtain ⟨depth,cover⟩ := pre_valid S z posH A k i w b
      (Select.Meter.Actor.select_queries _) (Nat.lt_succ_self _) he
    simp only [hasEvent_code, Option.isSome_some, ite_true, dite_eq_left depth]
    simp only [maybeCode, present, right_pair, senderCode, left_pair, unaryWord_length,
      treeDepth_value, replace_value]
    rw [show Assignment.patch (m z) (q z) H i.val u.val encoded (treeCode W z t)
          (publicCode W z f) (W.pk z P0) (cipherCode W z C) = _ from
        Assignment.patch_value S W z f P0 i u t pairs C depth cover,
        ok.after z k a w i Q pairs (fun j ↦ S.pointwise z (b.2 j))]
    simp

end

include ok in
theorem phases_valid : ImplementsFamily S W T (phases S m q run) := by
  intro z k _ _ a i w b
  exact ⟨allocation_value ok z k a w i b, fun u y ↦ second_value ok z k a w i b _ _ _ y⟩

include p in
theorem stages (client : FlexClient (channel S W m) W T) :
    ∃ B : Indexed.Family Memory, Indexed.Time memCode B ∧ ImplementsFamily S W T B := by
  obtain ⟨run,fast,valid⟩ := Dual.works p client
  exact ⟨phases S m q run,phases_time p fast,phases_valid valid⟩

#print axioms stages
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun
