import Scratch.BeeKEMPPT.Research.global.TrialPatchBound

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

section
variable (z : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (i : Wide.Slot (q z)) (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z)))
    (T : Wide.Table (P z) (m z) (q z) (Varying.height q z)) (msg : Option (Patch (P z)))
    (valid : ∀ k,(S.K z).sk (x k).1 = (x k).2)
local notation "Ω" => join S z a w
local notation "pool" => poolCode S W z x
local notation "grid" => publicCode W z (allKeys T)
local notation "out" => Option.getD (Option.map (patchCode W z) msg) []
local notation "cap" => limit p z Ω pool grid out
local notation "depthBound" => padSize p z Ω pool grid out
local notation "I" => boardAt S z (Varying.positive q z) i w x T msg

theorem short_initial (u : User (m z)) :
    (W.pk z ((I).initial u)).length ≤ cap :=
  old_length p z a w x T out (Wide.code _ _ _ (Wide.init u))

theorem short_add (u : User (m z)) :
    let b := Message.add u ((I).initial u)
    MsgKeys (fun y ↦ (W.pk z y).length ≤ cap) b ∧
      (msgCode W z b).length ≤ messageBudget (m z) (q z) depthBound cap := by
  have pk := short_initial p z a w i x T msg u
  refine ⟨pk,pairBudget_le ?_ (pairBudget_le (MessageSize.user_short u) (pk.trans ?_))⟩
  · rw [size_unary]
    decide
  unfold patchBudget pairBudget
  omega

include valid

theorem short_update (g : Public.Group (User (m z)) (P z)) (u : User (m z))
    (lt : g.rank < q z+2) (initial : (W.pk z g.net.initial).length ≤ cap)
    (msgs : ∀ j ∈ g.seen, MsgKeys (fun y ↦ (W.pk z y).length ≤ cap) (g.net.msg j)) :
    let b := Message.update u ((I).patch u g.rank (g.tree u)) ((g.tree u).direct u)
    MsgKeys (fun y ↦ (W.pk z y).length ≤ cap) b ∧
      (msgCode W z b).length ≤ messageBudget (m z) (q z) depthBound cap := by
  have normal := normal_short p z a w x T out g u lt valid (Repeated.slot (q z) g.rank) initial msgs
  have size : Short W z cap depthBound ((I).patch u g.rank (g.tree u)) := by
    simp only [boardAt]
    split
    · cases msg with
      | none => exact normal
      | some b =>
        apply short_input
        · simp only [limit, Option.getD_some, Option.map_some]
          omega
        · simp only [padSize, Option.getD_some, Option.map_some]
          omega
    exact normal
  exact ⟨size.1, pairBudget_le (size_unary 2).le (pairBudget_le (MessageSize.user_short u)
    (pairBudget_le (size.2.trans (depth_enough _ _ _))
      (MessageSize.old_short W z (q z) cap g u u lt.le initial msgs)))⟩

theorem bounded_process (k : ℕ) (st : Option (Public.Group (User (m z)) (P z)))
    (req : Request (User (m z))) (prior : Bounded W z (q z) depthBound cap st)
    (lt : Public.boundary st < q z+2) :
    Bounded W z (q z) depthBound cap ((I).process k st req).state := by
  cases st with
  | none =>
    cases req with
    | create u xs =>
      cases xs
      · intro _ eq
        cases eq
        exact ⟨short_initial p z a w i x T msg u,
          fun _ ↦ short_add p z a w i x T msg u⟩
      · exact .empty
    | _ => exact .empty
  | some g =>
    change g.rank < q z+2 at lt
    obtain ⟨initial, msgs⟩ := prior g rfl
    have keys := fun j (_ : j ∈ g.seen) ↦ (msgs j).1
    cases req with
    | add u v =>
      rw [Public.Inputs.process]
      split
      · exact prior.publish u _ (short_add p z a w i x T msg v)
      · exact prior
    | remove u v =>
      rw [Public.Inputs.process]
      split
      · exact prior.publish u _ (remove_good W z (q z) depthBound cap g u v lt.le initial keys)
      · exact prior
    | update u =>
      rw [Public.Inputs.process]
      split
      · exact prior.publish u _ (short_update p z a w i x T msg valid g u lt initial keys)
      · exact prior
    | deliver u c x => exact prior.deliver u c x
    | create _ xs => cases xs <;> exact prior
    | _ => exact prior

theorem stable_step (k : ℕ) (s : Public.State (User (m z)) (P z)) (req : Request (User (m z)))
    (prior : Stable p z Ω pool grid out s) (lt : Public.boundary s.1 < q z+2) :
    Stable p z Ω pool grid out ((I).plain k s req).state := by
  cases req with
  | challenge | reveal => exact prior
  | _ => exact bounded_process p z a w i x T msg valid k s.1 _ prior lt

end
#print axioms stable_step
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun
