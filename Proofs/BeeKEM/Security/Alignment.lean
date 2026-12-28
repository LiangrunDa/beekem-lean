module

public import Proofs.BeeKEM.Security.Target
public import Proofs.BeeKEM.Security.RouteShape

@[expose] public section

namespace Proofs.BeeKEM.Security.Controller

open IdealSecret SingleChallenge

variable {U Ω S R W : Type} [DecidableEq U] {P : Suite} {n : Nat}
  {D : Controller U Ω S R P n} {c l k i : Nat} {w : Nat → Bool}
  {A : Game.Player U (Reply n R)} {r : Batch.Rows P W} {d : Batch.Route P W}

def Aligned (D : Controller U Ω S R P n) (A : Game.Player U (Reply n R)) (k : Nat)
    (w : Nat → Bool) (i : Nat) (d : Batch.Route P W) : Prop :=
  ∃ ω, D.active A k w i ω = true ∧
    let x := D.final A k w ω
    let tr := D.source.game.run A k w ω
    ∀ e patch, Challenged tr i x.net x.keys x.ops x.seen e patch →
      ∀ u τ, x.ops e = .update u τ →
        patch.layers.length = d.top + 1 ∧
        let L := RealLayer.ofPlan (x.net.materialize (x.net.dag.past e)) x.keys u τ
        (∀ j ≤ d.top, ∃ a, (L j).Aligned (d.forward j) a) ∧
        ∀ j < d.top, ∃ a, (L j).Aligned (d.restore j) a

theorem Aligned.realized (pub : D.Publishes) (keep : D.AppendOnly)
    (h : D.Aligned A k w i d) :
    ∃ ω, d.Realized (D.source.game.run A k w ω) i := by
  obtain ⟨ω, yes, aligns⟩ := h
  obtain ⟨e, patch, found⟩ := challenged pub keep yes
  obtain ⟨u, τ, up, _⟩ := found.plan
  obtain ⟨size, forward, restore⟩ := aligns e patch found u τ up
  exact ⟨ω, .of_challenged found up size forward restore⟩

def Limits (D : Controller U Ω S R P n) (A : Game.Player U (Reply n R)) (c l : Nat) : Prop :=
  ∀ k, 1 ≤ k → ∀ w ω, let t := D.source.game.run A k w ω
    challengeCount t.log ≤ c ∧ addCount t.log ≤ l

theorem Limits.of_queries (bound : Game.QueryBound A c) : D.Limits A c c :=
  fun k _ w ω ↦ ⟨bound.challenges _ k w ω, bound.adds _ k w ω⟩

theorem Limits.budget (h : D.Limits A c l) : D.source.game.Budget A c l :=
  fun k hk b ω ↦ h k hk (fun _ ↦ b) ω

def AlignedRows (D : Controller U Ω S R P n) (A : Game.Player U (Reply n R))
    (c k : Nat) (r : Batch.Rows P W) : Prop :=
  ∀ i < c, ∀ d, r i = some d → D.Aligned A k (world c i true) i d

theorem AlignedRows.bounds (h : D.AlignedRows A c k r) (pub : D.Publishes)
    (keep : D.AppendOnly) (budget : D.Limits A c l) (hk : 1 ≤ k)
    {len : P.SK → Nat} (eq : Batch.EqualLength r c len) :
    Batch.Legal r c len (l+1) ∧ ∀ i < c, Batch.height r i ≤ Nat.clog 2 (l+2) := by
  have witness (i : Nat) (hi : i < c) (d : Batch.Route P W) (mem : r i = some d) :
      d.Legal len (l+1) ∧ d.top + 1 ≤ Nat.clog 2 (l+2) := by
    obtain ⟨ω, ok⟩ := (h i hi d mem).realized pub keep
    have adds := (budget k hk (world c i true) ω).2
    exact ⟨ok.legal adds (eq i hi d mem), ok.depth adds⟩
  refine ⟨fun i hi d mem ↦ (witness i hi d mem).1, ?_⟩
  intro i hi
  cases e : r i with
  | none => simp [Batch.height, e]
  | some d => simpa only [Batch.height, e] using (witness i hi d e).2

end Proofs.BeeKEM.Security.Controller
