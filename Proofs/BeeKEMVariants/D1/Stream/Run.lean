module

public import Proofs.BeeKEMVariants.D1.Stream.Step
public import Proofs.BeeKEMVariants.D1.Stream.Sampling
public import Proofs.BeeKEMVariants.D1.Wire.Entropy

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open D1Wire.Entropy

variable {q : Fin Q} {n b : ℕ}
    {d : Client M Word Word Word A}
    {w : ℕ → Bool} {clock : Fin Q → Bits (bits z)}
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    {x : Fin M} {k : ℕ} {X : Embedding.Draws S z (Q*(M+1))}
    {I : Addr Q M → Bits (bits z)}

def feed (d : Client M Word Word Word A) (x : Fin M) (k : ℕ)
    (w : ℕ → Bool) (clock : Fin Q → Bits b) (C : Local) (z : ℕ) :=
  Sampling.run (beginAt d Q x) (one (n := n) d k w clock C z)

variable (p : Inputs S W m t r)

theorem run_ok (sim : Simulates S W z c d)
    (valid : Play.Follows (Play.actual z x c X k (Play.threshold Q M false) I)
      (Play.ordinary p z X k).judge w clock 0) (i : ℕ) (le : i ≤ Q) :
    Accurate S W (Play.actual z x c X k (Play.threshold Q M false) I) i
      (feed d x k w clock p.program z (blocks S z Q M X) i) := by
  induction i with
  | zero => exact initial sim
  | succ i ih =>
    let j : Fin Q := ⟨i,le⟩
    unfold feed
    rw [Sampling.next _ _ _ j]
    exact Accurate.step (q := j) (X := X) (ih (Nat.le_of_succ_le le)) sim p rfl rfl valid

theorem shaped (sim : Simulates S W z c d) (x : Fin M) (k : ℕ)
    (w : ℕ → Bool) (clock : Fin Q → Bits (bits z))
    (q : Fin Q) (Y : Fin Q → Block M (S.pairs z).length (bits z)) :
    Shaped d (feed d x k w clock p.program z Y q.val) := by
  obtain ⟨X,rfl⟩ := (blocks S z Q M).surjective Y
  obtain ⟨I,law⟩ := Play.realizes p z x c X k w clock
  exact (run_ok p sim law.clocked _ q.isLt.le).shaped sim

theorem matches_station (sim : Simulates S W z c d) (x : Fin M) (k : ℕ)
    (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (X : Embedding.Draws S z (Q*(M+1)))
    (i : ℕ) (le : i ≤ Q) :
    let y := feed d x k w clock p.program z (blocks S z Q M X) i
    let s := Play.station p z x c X k w clock i
    y.pub = publicPart W z s.1 ∧ y.memory = s.2 ∧
      ∀ u, y.held u = wallet S z (Recover.savedKeys k (Recover.lane S z X) s.1 u) := by
  obtain ⟨I,law⟩ := Play.realizes p z x c X k w clock
  let tr := Play.actual z x c X k (Play.threshold Q M false) I
  have eq : Play.station p z x c X k w clock i = (Play.view tr i,Play.state tr i) :=
    Play.follows_prefix tr (Play.ordinary p z X k).judge law.clocked _ le
  rw [eq]
  have ok := run_ok p sim law.clocked i le
  exact ⟨ok.pub,ok.memory,ok.held⟩

theorem output (sim : Simulates S W z c d) (x : Fin M) (k : ℕ)
    (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (X : Embedding.Draws S z (Q*(M+1))) :
    (Play.external p z x X).run (Play.player c Q) k w clock =
      result d (feed d x k w clock p.program z (blocks S z Q M X) Q) := by
  obtain ⟨pub,mem,_⟩ := matches_station p sim x k w clock X Q le_rfl
  rw [Play.output_eq,result,pub,mem]
  simp only [Play.observed,sim.move,publicPart]

end BeeKEMVariants.Dynamic.Stream
end
