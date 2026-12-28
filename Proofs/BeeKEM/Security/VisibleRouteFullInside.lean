module

public import Proofs.BeeKEM.Security.VisibleRouteSquareEnds

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet

open Agreement IdealSecret SingleChallenge ByRequest.Static Levels.Online

variable {P : Suite} {n : Nat} {Ω : Type} {m q : Nat → Nat} {z k : Nat}

private theorem adapt_within {U : Type} (fill : P.SK) (p : Veil.Plan U)
    (d : Nat) {a : Strategy U (Response U P n)} {l : Nat} (lim : a.Within l) :
    (Redact.adapt fill p d a).Within l := by
  induction a generalizing d l with
  | stop => trivial
  | ask r next ih =>
    cases l with
    | zero => contradiction
    | succ l => exact fun _ ↦ ih _ _ (lim _)

theorem full_inside (pm : PolyBound m) (pq : PolyBound q)
    (D : Data (User (m z)) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n (m z)) (lim : ∀ x, Game.QueryBound (B x) (q z+1))
    (fill : P.SK) (p : Veil.Plan (User (m z))) (b : Bool) (ω : Coins Ω (Bits n)) :
    let t := Endpoint.run D f
      (fun x ↦ Redact.player fill p (EndFilter.wrap ((fullCheck pm pq).test.run z k) (B x)))
      k b ω
    ∀ i : Slot (q z), Screen.Accept k i.val t → Cuts.Full (Varying.positive q z) k i t := by
  simp only [VisibleRoute.Square.commute,EndFilter.run_filter]
  intro i hit
  let C := fun x ↦ Redact.player fill p (B x)
  let t := Endpoint.run D f C k b ω
  have run := Replay.Script.endpoint (Varying.positive q z) (Family.space q z) D f C
    (fun x y ↦ adapt_within fill p 0 (lim x y)) k b ω
  obtain ⟨same,pass⟩ := EndFilter.kept _ _ hit.1.2
  rw [same] at hit ⊢
  have yes := ((fullCheck pm pq).eval z k t).mp pass
  exact (yes i hit.2 (Native.present_of_hit run hit)).1

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
