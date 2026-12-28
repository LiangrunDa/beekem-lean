module

public import Proofs.BeeKEM.Security.SelectLevelsReserveOuter

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Collect (Bag learn cached charge)

variable (fill : P.SK) (d : Plan m q) (k : Nat) (i : Slot q)

def tagged (T : Actor.Tagged P m n q σ) : Actor.Tagged P m n (big m q) (Memory m P n σ) :=
  fun tags ↦
    let a := T (tags ∘ Collect.slot (le_big m q))
    ⟨outerMachine fill d k i a.value,a.steps+bound m q+8⟩

theorem select (T : Actor.Tagged P m n q σ) (tags : Slot (big m q) → P.PK) :
    Actor.select (tagged fill d k i T) tags =
      outer fill d k i (Actor.select T (tags ∘ Collect.slot (le_big m q))) :=
  outer_code _ _ _ _ _

variable {fill d k i} in
theorem fits {T : Actor.Tagged P m n q σ} (orig : Actor.Fits T u)
    (win : k ≤ q+2) : Actor.Fits (tagged fill d k i T) (cost m q u) := by
  intro tags
  obtain ⟨s,t⟩ := orig (tags ∘ Collect.slot (le_big m q))
  refine ⟨?_,outer_cost t win⟩
  change (T (tags ∘ Collect.slot (le_big m q))).steps+bound m q+8 ≤ _
  unfold cost startPrice Redact.price price EndFilter.price
  omega

variable (D : Data (User m) Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem same_outer (A : Veil.Player (User m) P n) (pos : 0 < k) :
    let G := (D.derived f).game
    Game.Accept 1 true (G.run (outer fill d k i A) 1 w ω) ↔
      Game.Accept 1 true (G.run (simulateOne fill d k i A) 1 w ω) := by
  apply (preload_iff D f ω w (ids m) (fun l ↦ body fill k (values d) i.val l A)).trans
  apply Iff.trans _ (preload_iff D f ω w (ids m)
    (fun l ↦ inner fill (values d) k i.val l A)).symm
  exact drop fill k f ω w _ _ D pos _ _

theorem outer_event (B : Ω → Veil.Player (User m) P n) (b : Bool) {a : Target.Choice m q}
    (pos : 0 < k) (ok : ∀ x, Target.Before a (B x)) :
    D.derivedEvent f (fun x ↦ outer fill d k a.2.2.1 (B x)) 1 b =
      D.derivedEvent f (fun x ↦ part d k a.2.2.1 (B x)) k b := by
  refine Eq.trans ?_ (equivalent fill D f B k b d pos ok)
  ext ω
  exact same_outer fill d k _ D f ω (fun _ ↦ b) (B ω.1) pos

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
