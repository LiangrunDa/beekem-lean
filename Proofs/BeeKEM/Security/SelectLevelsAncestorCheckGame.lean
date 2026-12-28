module

public import Proofs.BeeKEM.Security.SelectLevelsAncestorCheckBook

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

namespace Ancestry

open AncestorCheck (Report)

def Witnessed (d : Target.Selectors m q) (j : Tokens m q) (z k : Nat)
    (t : Transcript (User (m z))) : Prop :=
  Game.Accept k true t → Screen.Accept k (d z).2.2.1.val t ∧
    Report (Varying.positive q z) k (d z).2.2.1 t (j z)

theorem endpoint (pm : PolyBound m) (pq : PolyBound q)
    {P : Suite} {n : Nat} {Ω : Type} (d : Target.Selectors m q)
    (j : Choice (groups pm pq)) (z k : Nat) (pos : 0 < k)
    (D : Data (User (m z)) Ω P n)
    (f : Transform Ω n) (B : Ω → Player P n (m z)) (lim : ∀ a, Game.QueryBound (B a) (q z+1))
    (stay : ∀ a, wrap ((stamp pm pq d j).run z k) (B a) = B a)
    (b : Bool) (ω : Coins Ω (Bits n)) :
    Witnessed d (decode pm pq j) z k (Endpoint.run D f B k b ω) := by
  intro good
  let F := (stamp pm pq d j).run z k
  have eq := EndFilter.run_filter D f B F k b ω
  rw [show (fun x ↦ wrap F (B x)) = B from funext stay] at eq
  have hit : EndFilter.scored F k (Endpoint.run D f B k b ω) := by
    refine ⟨good,?_⟩
    have yes := congrArg Transcript.guess eq
    exact (EndFilter.kept F _ (yes.symm.trans good.2)).2
  exact stamp_report pm pq d j pos (Timing.entries_derived D k ω (fun _ ↦ b) (B ω.1) f)
    ((lim ω.1).length (D.derived f).game k (fun _ ↦ b) ω) hit

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} (pm : PolyBound m) (pq : PolyBound q)

def FlexWitnessed (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q)
    (j : Tokens m q) (T : FlexCase P bits m q) :=
  ∀ z b ω, Witnessed T.d j z (s.win z) (Endpoint.run
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer T.player 0 z (Derived.tags x)) (s.win z) b ω)

theorem flex_witnessed (s : Schedule q) (j : Choice (groups pm pq)) (T : FlexCase P bits m q)
    (yes : FlexOnly s (stamp pm pq T.d j) T) :
    FlexWitnessed hh S s (decode pm pq j) T := by
  intro z b ω
  exact endpoint pm pq T.d j z (s.win z) (s.pos z)
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer T.player 0 z (Derived.tags x))
    (fun x ↦ Actor.tagged_limit (fix T.player 0) z (Derived.tags x))
    (fun x ↦ yes z 0 (Derived.tags x)) b ω

def RawWitnessed (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q)
    (j : Tokens m q) (A : RawCase P bits m q) :=
  ∀ z b ω, Witnessed A.d j z (s.win z) (Endpoint.run
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
    (fun _ ↦ rawPlayer q A.player 0 z) (s.win z) b ω)

theorem raw_witnessed (s : Schedule q) (j : Choice (groups pm pq)) (A : RawCase P bits m q)
    (yes : RawOnly s (stamp pm pq A.d j) A) :
    RawWitnessed hh S s (decode pm pq j) A := by
  intro z b ω
  exact endpoint pm pq A.d j z (s.win z) (s.pos z)
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
    (fun _ ↦ rawPlayer q A.player 0 z)
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z)
    (fun _ ↦ yes z 0) b ω

end Ancestry

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
