module

public import Proofs.BeeKEMVariants.D1.Stream.Memory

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

theorem Accurate.read_eq (ok : Accurate S W tr q.val y)
    (time : (Play.view tr q.val).idx.state.log.length = q.val)
    (req : Request (Fin M)) (bad) (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) :
    answer w clock q y req = (Play.answerWord (Play.instanceOf tr bad)
      (Play.view tr q.val) q req ((Play.loc (Play.view tr q.val) q req).map
        (Play.supply (Play.instanceOf tr bad) w clock))).map List.ofFn := by
  have idx : (Play.view tr q.val).idx = y.pub.idx := by rw [ok.pub]; rfl
  have cn : Play.counter (Play.view tr q.val) q = Play.counter y.pub q := by
    rw [ok.pub]
    rfl
  have seq : (Play.counter y.pub q).val = challengeCount y.pub.idx.state.log := by
    rw [← cn,Play.counter_eq _ _ time,idx]
  unfold answer Play.loc Play.demand Play.answerWord readWord
  rw [idx,cn]
  cases hit : y.pub.idx.plan (.inr req) with
  | ask how j =>
    have hw := ok.session_word hit
    cases how <;> cases test : w (challengeCount y.pub.idx.state.log) <;>
      simp [Play.supply,Play.instanceOf,seq,test,hw]
  | _ => rfl

theorem Accurate.reply (ok : Accurate S W tr q.val y)
    (valid : Play.Follows tr bad w clock 0)
    (hit : tr.cmd q = .inr req) :
    response y.pub (.inr req) (material S W tr q).patch (disclose y req)
      (answer w clock q y req) =
    responseWord S W z (Play.current tr bad q req).reply := by
  obtain ⟨time,now⟩ := valid q (Nat.zero_le _) req hit
  rw [now,← Play.respond_supply _ time w clock,patch_eq,ok.saved req bad,
    ok.read_eq time req bad w clock,ok.pub]
  dsimp only [Play.respond]
  have pkg := Play.body tr bad q req hit
  rw [pkg]
  exact (reply_eq S W z _ _ _ _ _).symm

end BeeKEMVariants.Dynamic.Stream
end
