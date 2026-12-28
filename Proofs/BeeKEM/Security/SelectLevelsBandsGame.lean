module

public import Proofs.BeeKEM.Security.SelectLevelsBandsGroup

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

namespace Gap

open Replay.Nearby (Near)
variable {R : Nat → Nat} {C : References m q} {G : Grouping m q} {r l : Nat}

variable (pm : PolyBound m) (pq : PolyBound q)

variable (E : EditBudget q R)

noncomputable def test (d : Target.Selectors m q) (C : References m q)
    (j : Choice (groups pm pq G r l)) :=
  region pm pq d (catalog pm pq E C r l) (groups pm pq G r l) j

theorem endpoint {P : Suite} {n : Nat} {Ω : Type}
    (d : Target.Selectors m q) (C : References m q)
    (j : Choice (groups pm pq G r l)) (z k : Nat) (pos : 0 < k) (cap : k ≤ q z+2)
    (D : Data (User (m z)) Ω P n)
    (f : Transform Ω n) (B : Ω → Player P n (m z)) (lim : ∀ a, Game.QueryBound (B a) (q z+1))
    (stay : ∀ a, wrap ((test pm pq E d C j).run z k) (B a) = B a)
    (b : Bool) (ω : Coins Ω (Bits n)) :
    Game.Accept k true (Endpoint.run D f B k b ω) →
      Marked d C R (decode pm pq j) z k (Endpoint.run D f B k b ω) := by
  intro good
  let F := (test pm pq E d C j).run z k
  have eq := EndFilter.run_filter D f B F k b ω
  rw [show (fun x ↦ wrap F (B x)) = B from funext stay] at eq
  have hit : EndFilter.scored F k (Endpoint.run D f B k b ω) := by
    refine ⟨good,?_⟩
    have yes := congrArg Transcript.guess eq
    exact (EndFilter.kept F _ (yes.symm.trans good.2)).2
  have run := Replay.Script.endpoint (Varying.positive q z) (space q z) D f B lim k b ω
  exact marked pm pq (C := C) (d := d) E j pos cap run
    ((lim ω.1).length (D.derived f).game k (fun _ ↦ b) ω) hit

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}

def FlexMarked (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q)
    (C : References m q) (R : Nat → Nat) (j : Keys G r l) (T : FlexCase P bits m q) :=
  ∀ z b ω,
    let t := Endpoint.run
      (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
      (fun x ↦ flexPlayer T.player 0 z (Derived.tags x)) (s.win z) b ω
    Game.Accept (s.win z) true t → Marked T.d C R j z (s.win z) t

theorem flex_marked (s : Schedule q) (j : Choice (groups pm pq G r l)) (T : FlexCase P bits m q)
    (yes : FlexOnly s (test pm pq E T.d C j) T) :
    FlexMarked hh S s C R (decode pm pq j) T := by
  intro z b ω
  exact endpoint pm pq E T.d C j z (s.win z) (s.pos z) (s.cap z)
      (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
      (fun x ↦ flexPlayer T.player 0 z (Derived.tags x))
    (fun x ↦ Actor.tagged_limit (fix T.player 0) z (Derived.tags x))
    (fun x ↦ yes z 0 (Derived.tags x)) b ω

def RawMarked (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q)
    (C : References m q) (R : Nat → Nat) (j : Keys G r l) (A : RawCase P bits m q) :=
  ∀ z b ω,
    let t := Endpoint.run
      (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
      (fun _ ↦ rawPlayer q A.player 0 z) (s.win z) b ω
    Game.Accept (s.win z) true t → Marked A.d C R j z (s.win z) t

theorem raw_marked (s : Schedule q) (j : Choice (groups pm pq G r l)) (A : RawCase P bits m q)
    (yes : RawOnly s (test pm pq E A.d C j) A) :
    RawMarked hh S s C R (decode pm pq j) A := by
  intro z b ω
  exact endpoint pm pq E A.d C j z (s.win z) (s.pos z) (s.cap z)
      (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
      (fun _ ↦ rawPlayer q A.player 0 z)
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z)
    (fun _ ↦ yes z 0) b ω

end Gap

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
