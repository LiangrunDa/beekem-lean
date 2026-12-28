module

public import Proofs.BeeKEMVariants.D1.Stream.Accurate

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
theorem wallet_insert (S : Setup P bits) (z k i : ℕ) (xs : Held (P z).SK) (v : (P z).SK) :
    wallet S z ((Retention.last k).registerKey xs (i,some v)) =
      (Retention.last k).registerKey (wallet S z xs) (i,some (PPT.message S z v)) := by
  simp only [wallet,Retention.registerKey,Retention.trim,List.map_take,List.map_cons,Option.map_some]

theorem Accurate.next_wallet (ok : Accurate S W tr q.val y)
    (sim : Simulates S W z tr.client d) (u : Fin M) :
    advanceWallet d tr.k y (material S W tr q) u =
      wallet S z (Recover.heldAt tr (q.val+1) u) := by
  rw [advanceWallet,ok.posting sim,ok.held,ok.index,Recover.held_step]
  split
  · rename_i row
    obtain ⟨a,pub,live⟩ := Option.bind_eq_some_iff.mp row
    rw [wallet_insert,material,pub]
    simp [actual,live]
  rfl

theorem Accurate.next_bank (ok : Accurate S W tr q.val y) :
    ValidAnswers tr (q.val+1) (remember y (material S W tr q)) := by
  intro j mem row i hit
  by_cases prior : j ∈ (tr.idx q).state.hist.seen
  · have ne := (History.before _ prior).ne
    rw [(tr.log_inc q).hist.event j prior] at row
    rw [tr.old] at prior row
    have same := ok.bank j prior row i hit
    unfold remember
    rw [ok.index]
    cases (material S W tr q).word <;> simp [same,Function.update_of_ne ne]
  cases pub : (tr.idx q).event (tr.cmd q) with
  | none =>
    rw [tr.ending,Trace.after,(Stage.Index.pass q pub).1] at mem
    contradiction
  | some a =>
    rw [tr.ending,Trace.after,(Stage.Index.send q pub).1] at mem row
    obtain rfl : j = (tr.idx q).state.hist.rank := by
      change j ∈ insert (tr.idx q).state.hist.rank (tr.idx q).state.hist.seen at mem
      exact (Finset.mem_insert.mp mem).resolve_right prior
    rw [History.publish_event] at row
    have eq : i = q := Option.some.inj (hit.symm.trans (tr.birth pub))
    subst i
    rw [material,pub]
    simp [remember,actual,row,ok.index]

theorem Accurate.saved (ok : Accurate S W tr q.val y) (req : Request (Fin M))
    (bad) : disclose y req =
      wallet S z (Play.kept (Play.instanceOf tr bad) (Play.view tr q.val) req) := by
  simp only [disclose,Play.kept,ok.pub,publicPart]
  cases (Play.view tr q.val).idx.plan (.inr req) with
  | expose x => exact ok.held x
  | _ => rfl

theorem Accurate.session_word (ok : Accurate S W tr q.val y) {how : Bool} {j : ℕ}
    (read : y.pub.idx.plan (.inr req) = .ask how j) :
    y.answers j = List.ofFn (tr.lane (sessionOf y.pub.idx q j)).1.word := by
  rw [ok.index] at read ⊢
  have yes : Ledger.plan (tr.idx q).state req = .ask how j := read
  have mem := Ledger.ask_seen yes
  obtain ⟨u,_,_,_,row,_⟩ := Ledger.ask_log yes
  obtain ⟨i,_,found,now⟩ := (tr.certified q).old mem
  rw [sessionOf,now,Option.getD_some]
  rw [tr.old] at mem row
  exact ok.bank _ mem (by rw [row];rfl) _ found

end BeeKEMVariants.Dynamic.Stream
end
