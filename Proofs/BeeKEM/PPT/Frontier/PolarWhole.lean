module

public import Proofs.BeeKEM.PPT.Frontier.PolarFlags

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Polar

open Live Live.Wide Live.Wide.Select Levels
open IdealSecret SingleChallenge
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private (count)

section Step

variable {U Ω : Type} {P : Suite} {n : Nat} [DecidableEq U]

private theorem short (D : Data U Ω P n) (x : Ω) (k : Nat)
    (s : Option (Public.Group U P)) (u : U) :
    ((D.publicInputs x).snapshot s k u).held.length ≤ k := by
  change (((D.publicInputs x).retained s k u).map (fun p ↦ (p,(D.keys x).sk p))).length ≤ k
  rw [List.length_map]
  cases s with
  | none => exact List.length_take_le _ _
  | some g =>
    rw [Public.Inputs.retained]
    split
    · exact List.length_take_le _ _
    · exact (List.length_filterMap_le _ _).trans (List.length_take_le _ _)

variable (o : Public.Root U P → Bits n) (p : ReadTree.Policy (Bits n))
    (I : Public.Inputs U P) (fill : P.SK) (k q : Nat)
    (small : ∀ s u, (I.snapshot s k u).held.length ≤ k)

include small

private theorem same (s : Public.State U P) (j d : Nat) (lt : d < q) (r : Request U) :
    let y := Before.response o p r j (I.plain k s r)
    Redact.deliver fill (mask U k (Finset.range q)) d r y = y := by
  cases r with
  | compromise u =>
    change Redact.deliver (n := n) fill (mask U k (Finset.range q)) d (.compromise u)
      (.inl (.snapshot (I.snapshot s.1 k u))) = .inl (.snapshot (I.snapshot s.1 k u))
    have all : (mask U k (Finset.range q) d u).value = k := ite_eq_left (Finset.mem_range.mpr lt)
    rw [Redact.deliver,all,Redact.finished _ _ _ (small s.1 u)]
  | _ => rfl

private theorem whole_play (s : Public.State U P) (j d v : Nat)
    (a : Strategy U (Controller.Reply n (Live.Reply U P)))
    (lim : a.Within v) (cap : d + v ≤ q) :
    Before.play o p I k s j (Redact.adapt fill (mask U k (Finset.range q)) d a) =
    Before.play o p I k s j a := by
  induction a generalizing s j d v with
  | stop => rfl
  | ask r next ih =>
    cases v with
    | zero => contradiction
    | succ v =>
      rw [Redact.adapt,Before.play,Before.play]
      dsimp only
      rw [same o p I fill k q small s j d (by omega) r]
      rw [ih _ _ _ (d+1) v (lim _) (by omega)]

end Step

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

theorem whole (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (i : Wide.Slot (q z)) (j : Training.Draws S m q z)
    (a : Fin (count r z)) (b : Bool) :
    (Census.scene S m q z k i j).play b
      (Redact.adapt (S.fill z) (mask (User (m z)) k (Finset.range (q z+1))) 0
        (Census.starts S T z j a)) =
    (Census.scene S m q z k i j).play b (Census.starts S T z j a) := by
  let D := generate (m z) (q z) _ (Varying.positive q z) (S.K z) (S.e z)
  let B := Census.scene S m q z k i j
  exact whole_play B.output (B.policy b) B.input (S.fill z) k (q z+1)
    (short D (Census.sample S m q z j) k) (none,∅) 0 0 (q z+1)
    (Census.starts S T z j a) (Census.limited S T z j a) (by simp)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Polar
