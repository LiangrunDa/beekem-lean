module

public import Proofs.BeeKEM.Security.Composition

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch

section Rows

variable {U Ω S R W : Type} {P : Suite} {len : P.SK → Nat}
  {d : Route P W} {r : Rows P W} {c n k i : Nat}

namespace Route

def EqualLength (d : Route P W) (len : P.SK → Nat) : Prop :=
  (∀ j ≤ d.top, (d.forward j).se.EqualLength len) ∧
  ∀ j < d.top, (d.restore j).se.EqualLength len

theorem EqualLength.of_fixed (same : ∀ x y, len x = len y) : d.EqualLength len :=
  ⟨fun _ _ _ _ ↦ same _ _, fun _ _ _ _ ↦ same _ _⟩

variable [DecidableEq U] {tr : Transcript U}

def Realized (d : Route P W) (tr : Transcript U) (i : Nat) : Prop :=
  ∃ (N : Network U P) (K : Keys P) (ops : Nat → Action U P) (s : View)
      (e : Nat) (patch : Patch P) (u : U) (τ : BeeKEM.Tape P),
    Challenged tr i N K ops s e patch ∧ ops e = .update u τ ∧
    patch.layers.length = d.top + 1 ∧
    let L := RealLayer.ofPlan (N.materialize (N.dag.past e)) K u τ
    (∀ j ≤ d.top, ∃ a, (L j).Aligned (d.forward j) a) ∧
    ∀ j < d.top, ∃ a, (L j).Aligned (d.restore j) a

namespace Realized

theorem of_challenged {N : Network U P} {K : Keys P} {ops : Nat → Action U P}
    {s : View} {e : Nat} {patch : Patch P} {u : U} {τ : BeeKEM.Tape P}
    (target : Challenged tr i N K ops s e patch) (update : ops e = .update u τ)
    (size : patch.layers.length = d.top + 1)
    (forward : ∀ j ≤ d.top, ∃ a,
      (RealLayer.ofPlan (N.materialize (N.dag.past e)) K u τ j).Aligned (d.forward j) a)
    (restore : ∀ j < d.top, ∃ a,
      (RealLayer.ofPlan (N.materialize (N.dag.past e)) K u τ j).Aligned (d.restore j) a) :
    d.Realized tr i :=
  ⟨N, K, ops, s, e, patch, u, τ, target, update, size, forward, restore⟩

theorem depth (h : d.Realized tr i) (ha : addCount tr.log ≤ n) :
    d.top + 1 ≤ Nat.clog 2 (n+2) := by
  obtain ⟨_, _, _, _, _, _, _, _, target, _, size, _⟩ := h
  exact size.symm.trans_le (target.length_le ha)

theorem counts (h : d.Realized tr i) (ha : addCount tr.log ≤ n) :
    (∀ j ≤ d.top, 1 ≤ (d.forward j).count ∧ (d.forward j).count ≤ n+1) ∧
    ∀ j < d.top, 1 ≤ (d.restore j).count ∧ (d.restore j).count ≤ n+1 := by
  obtain ⟨N, K, ops, s, e, patch, u, τ, target, update, size, forward, restore⟩ := h
  have bound {j : Nat} (hj : j ≤ d.top) {D : Context P W}
      (aligned : ∃ a, (RealLayer.ofPlan (N.materialize (N.dag.past e)) K u τ j).Aligned D a) :
      1 ≤ D.count ∧ D.count ≤ n+1 := by
    obtain ⟨a, he⟩ := aligned
    have lt : j < patch.layers.length := by rw [size]; exact Nat.lt_succ_of_le hj
    obtain ⟨pos, le, _⟩ := target.batch_version ha lt update he
    exact ⟨pos, le⟩
  exact ⟨fun j hj ↦ bound hj (forward j hj), fun j hj ↦ bound hj.le (restore j hj)⟩

theorem legal (h : d.Realized tr i) (ha : addCount tr.log ≤ n) (hl : d.EqualLength len) :
    d.Legal len (n+1) := by
  obtain ⟨f, b⟩ := h.counts ha
  exact ⟨fun j hj ↦ ⟨(f j hj).2, hl.1 j hj⟩, fun j hj ↦ ⟨(b j hj).2, hl.2 j hj⟩⟩

theorem legal_fixed (h : d.Realized tr i) (ha : addCount tr.log ≤ n)
    (same : ∀ x y, len x = len y) : d.Legal len (n+1) :=
  h.legal ha (.of_fixed same)

end Realized
end Route

def EqualLength (r : Rows P W) (c : Nat) (len : P.SK → Nat) : Prop :=
  ∀ i < c, ∀ d, r i = some d → d.EqualLength len

theorem EqualLength.of_fixed (same : ∀ x y, len x = len y) : EqualLength r c len :=
  fun _ _ _ _ ↦ .of_fixed same

variable [DecidableEq U] {G : Game U Ω S R} {A : Game.Player U R}

def Realized (r : Rows P W) (G : Game U Ω S R) (A : Game.Player U R) (c k : Nat) : Prop :=
  ∀ i < c, ∀ d, r i = some d → ∃ b ω, d.Realized (G.run A k (fun _ ↦ b) ω) i

namespace Realized

theorem depth (h : Realized r G A c k) (budget : G.Budget A c n) (hk : 1 ≤ k) :
    ∀ i < c, height r i ≤ Nat.clog 2 (n+2) := by
  intro i hi
  cases e : r i with
  | none => simp [height, e]
  | some d =>
    obtain ⟨b, ω, hd⟩ := h i hi d e
    simpa only [height, e] using hd.depth (budget k hk b ω).2

theorem legal (h : Realized r G A c k) (budget : G.Budget A c n) (hk : 1 ≤ k)
    (hl : EqualLength r c len) : Legal r c len (n+1) := by
  intro i hi d e
  obtain ⟨b, ω, hd⟩ := h i hi d e
  exact hd.legal (budget k hk b ω).2 (hl i hi d e)

theorem legal_fixed (h : Realized r G A c k) (budget : G.Budget A c n) (hk : 1 ≤ k)
    (same : ∀ x y, len x = len y) : Legal r c len (n+1) :=
  h.legal budget hk (.of_fixed same)

end Realized
end Rows

namespace Blueprint.Models

open MeasureTheory

variable {U : Type} [DecidableEq U] {Ω S R W : Nat → Type} {P : Nat → Suite}
  [∀ z, MeasurableSpace (Ω z)] [∀ z, MeasurableSpace (W z)]
  [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
  [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
  {b : Blueprint P W} {p : Sources P W} {F : Family U Ω S R} {A : Family.Players U R}

theorem of_realized
    (observable : F.Observable A)
    (polyChallenges : PolyBound b.challenges)
    (polyAdds : PolyBound b.adds)
    (budget : ∀ z, (F.game z).Budget (A z) (b.challenges z) (b.adds z))
    (realized : ∀ z k, 1 ≤ k → Realized (b.rows z k) (F.game z) (A z) (b.challenges z) k)
    (equalLength : ∀ z k, 1 ≤ k → EqualLength (b.rows z k) (b.challenges z) (p.length z))
    (localViews : ∀ z k, 1 ≤ k →
      Presents (b.rows z k) (F.game z) (F.law z) (p.tapes z) (A z) (b.challenges z) k) :
    b.Models p F A where
  observable := observable
  polyChallenges := polyChallenges
  polyAdds := polyAdds
  budget := budget
  legal z k hk := (realized z k hk).legal (budget z) hk (equalLength z k hk)
  depth z k hk := (realized z k hk).depth (budget z) hk
  localViews := localViews

theorem of_realized_fixed
    (observable : F.Observable A)
    (polyChallenges : PolyBound b.challenges)
    (polyAdds : PolyBound b.adds)
    (budget : ∀ z, (F.game z).Budget (A z) (b.challenges z) (b.adds z))
    (realized : ∀ z k, 1 ≤ k → Realized (b.rows z k) (F.game z) (A z) (b.challenges z) k)
    (same : ∀ z x y, p.length z x = p.length z y)
    (localViews : ∀ z k, 1 ≤ k →
      Presents (b.rows z k) (F.game z) (F.law z) (p.tapes z) (A z) (b.challenges z) k) :
    b.Models p F A :=
  of_realized observable polyChallenges polyAdds budget realized
    (fun z _ _ ↦ .of_fixed (same z)) localViews

end Blueprint.Models
end Proofs.BeeKEM.Security.Batch
