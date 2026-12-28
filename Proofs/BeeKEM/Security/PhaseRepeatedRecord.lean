module

public import Proofs.BeeKEM.Security.PhaseRepeatedObserve

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

structure Record (a b : U) (xs : List U) (k : Nat) (rs : List Nat)
    (tr : Transcript U) : Prop where
  exactLog : ∃ s, tr.log = history a b xs s rs ∧
    ∀ p r, (p,r) ∈ markers (xs.length+6) rs →
      tr.dag.past (p+r) = s ∪ Finset.Ico (xs.length+6) (p+r)
  parallel : Concurrent tr.dag (xs.length+4) (xs.length+5)
  count : challengeCount tr.log = 2 + rs.length
  safe : BeePred tr.dag k tr.log ↔ ∀ u ∈ rs, 0 < k ∧ k ≤ u

variable {rs ls : List Nat} {tr : Transcript U}

theorem Record.unique (left : Record a b xs k rs tr) (right : Record a b xs k ls tr) :
    rs = ls := by
  obtain ⟨_,a,_⟩ := left.exactLog
  obtain ⟨_,b,_⟩ := right.exactLog
  exact history_injective (a.symm.trans b)

theorem Record.recovered (ok : Record a b xs k rs tr) (good : (a :: b :: xs).Nodup)
    {p r : Nat} (mem : (p,r) ∈ markers (xs.length+6) rs) :
    Query.compromise a (tr.dag.past (p+r)) ∈ tr.log ∧
      (∀ j ≤ r, Query.update a (p+j) ∈ tr.log) ∧
      Query.challenge a (p+r) (p+r) ∈ tr.log := by
  obtain ⟨s,eq,prior⟩ := ok.exactLog
  rw [eq,prior _ _ mem]
  refine ⟨(history_leak good).mpr ⟨rfl,p,r,mem,rfl⟩,?_,?_⟩
  · exact fun j le ↦ List.mem_append_right _ (timeline_rotated mem le)
  · exact List.mem_append_right _ (timeline_ask.mpr ⟨rfl,rfl,p,r,mem,rfl⟩)

theorem record_of_joined [DecidableEq U] {v : View} {g : Public.Group U P} (I : Public.Inputs U P)
    (h : Growing.Joined a b xs v (xs.length+4) g)
    (dag : tr.dag = (last I a g rs).net.dag)
    (log : tr.log = history a b xs g.seen rs) :
    Record a b xs k rs tr := by
  constructor
  · refine ⟨g.seen,log,?_⟩
    intro p r mem
    rw [dag]
    exact past I h ((marker_bounds mem).1.trans (Nat.le_add_right _ _)) (marker_bounds mem).2.1
  · rw [dag]
    exact concurrent I h
  · rw [log]
    exact history_count h.distinct _ _
  · rw [dag,log]
    exact safe_iff I h

variable {Ω : Type} [DecidableEq U] (D : Data U Ω P (n+1)) (f : Transform Ω (n+1))
    (k : Nat) (x : Ω) (t : Nat → Bits (n+1)) (w : Nat → Bool)
    (good : (a :: b :: xs).Nodup) (r d : Nat)

local notation "A" => actor a b xs (chain r d)
local notation "run" => Game.run (SingleChallenge.Source.game (Data.derived D f)) A k w (x,t)
local notation "low" => Game.run (SingleChallenge.Source.game (Data.derived D f)) A k
  (fun _ ↦ false) (x,t)

include good

theorem mixed_record :
    ∃ waits, waits.length = d ∧ Record a b xs k waits run := by
  obtain ⟨v,g,h,eq⟩ := executed D f k x t w good (chain r d)
  have dag := congrArg Transcript.dag eq
  have log := congrArg Transcript.log eq
  refine ⟨_,?_,record_of_joined (D.publicInputs x) h dag log⟩
  exact chain_length _ _ _ _ _ _ _ _ _

theorem ideal_record :
    Record a b xs k (schedule r d (signal t)) low ∧ (low).guess = signal t d := by
  obtain ⟨v,g,h,eq⟩ := executed D f k x t (fun _ ↦ false) good (chain r d)
  dsimp only at eq
  rw [result_ideal _ _ _ _ good,ideal_schedule,ideal_guess] at eq
  exact ⟨record_of_joined (D.publicInputs x) h (congrArg Transcript.dag eq)
    (congrArg Transcript.log eq),congrArg Transcript.guess eq⟩

end Cycles
end Proofs.BeeKEM.Security.Live.Phase
