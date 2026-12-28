module

public import Proofs.BeeKEM.PPT.Frontier.GroupedBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Grouped

open Live Live.Wide Live.Wide.Select Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private (count)

private theorem adapt_eq {U : Type} {P : Suite} {n l v d : Nat} (fill : P.SK)
    (p w : Veil.Plan U) (a : Strategy U (Census.Prompt U P n))
    (lim : a.Within v) (le : d + v ≤ l)
    (agree : ∀ j, j < l → ∀ u, (p j u).value = (w j u).value) :
    Redact.adapt fill p d a = Redact.adapt fill w d a := by
  induction a generalizing d v with
  | stop => rfl
  | ask r next ih =>
    cases v with
    | zero => contradiction
    | succ v =>
      rw [Redact.adapt,Redact.adapt]
      congr 1
      funext y
      rw [Redact.deliver_eq fill (agree d (by omega))]
      exact ih _ (lim _) (by omega)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

theorem whole (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (i : Wide.Slot (q z)) (j : Training.Draws S m q z)
    (a : Fin (count r z)) (b : Bool) (c : Index) (R : Finset Nat)
    (cap : ∀ d, d < q z+1 → ∀ u, u < m z+1 → c d u ∈ R) :
    (Census.scene S m q z k i j).play b
      (Redact.adapt (S.fill z) (mask c k R) 0 (Census.starts S T z j a)) =
    (Census.scene S m q z k i j).play b (Census.starts S T z j a) := by
  have eq := adapt_eq (d := 0) (l := q z+1) (S.fill z) (mask c k R)
    (Polar.mask (User (m z)) k (Finset.range (q z+1))) _ (Census.limited S T z j a)
    (by simp) (fun d hd u ↦ by simp [mask,Polar.mask,cap d hd _ u.isLt,hd])
  rw [eq]
  exact Polar.whole S T z k i j a b

theorem duo_price {M Q h k : Nat} {hh : 0 < h} {i : Wide.Slot Q} {t : Transcript (User M)}
    (few : M ≤ 1) (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t) :
    RunBook.price hh k i t ≤ 2 := by
  refine (RunBook.local_le run hit (run.duo_sees few hit.2.2).localPeers).trans ?_
  refine (Finset.card_le_univ (LeafChoice.exposed t)).trans ?_
  simpa only [User,Fintype.card_fin] using Nat.succ_le_succ few

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Grouped
