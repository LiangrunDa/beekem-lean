module

public import Proofs.BeeKEMVariants.D1.Stream.Answer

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

variable {q : Fin Q} {a : Variants.C1.Event (Fin M)} {req : Request (Fin M)}
  {tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A}
  {d : Client M Word Word Word A} {y : Frame Q M A}
  {X : Embedding.Draws S z (Q*(M+1))}
variable {w : ℕ → Bool} {clock : Fin Q → Bits (bits z)}
  {bad : Stage.Public Q M (P z).PK (Bits (bits z)) → Bool}

theorem Accurate.step (ok : Accurate S W tr q.val y) (sim : Simulates S W z tr.client d)
    (p : Inputs S W m t r) (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (valid : Play.Follows tr bad w clock 0) :
    Accurate S W tr (q.val+1) (one d tr.k w clock p.program z q y (block X q)) := by
  rw [one,ok.post_eq sim p ordinary honest,advance,ok.command sim]
  cases hit : tr.cmd q with
  | inl b =>
    have none : (tr.idx q).event (tr.cmd q) = none := by rw [hit];rfl
    constructor
    · rw [Play.stop_view tr hit]; exact ok.pub
    · rw [(Play.freeze tr hit).1]; exact ok.memory
    · intro u
      rw [Recover.held_pass tr none]; exact ok.held _
    have got := ok.next_bank
    rw [material,none] at got
    exact got
  | inr req =>
    dsimp only
    constructor
    · dsimp only
      rw [Play.next_view,← Play.old_view,hit,public_next,ok.pub,patch_eq]
    · dsimp only
      rw [ok.reply valid hit,ok.memory,sim.react,Play.resume tr bad hit]
    · exact ok.next_wallet sim
    · exact ok.next_bank

def Shaped (d : Client M Word Word Word A) (y : Frame Q M A) :=
  ∀ a, decided d y = some a → ∀ i ∈ dirty y.pub.idx.state.hist a, 0 < i ∧ i < M

theorem Accurate.shaped (ok : Accurate S W tr q.val y) (sim : Simulates S W z tr.client d) :
    Shaped d y := by
  intro a pub
  rw [ok.posting sim] at pub
  rw [ok.index]
  exact shape tr pub

end BeeKEMVariants.Dynamic.Stream
end
