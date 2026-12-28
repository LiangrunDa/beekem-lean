module

public import Proofs.BeeKEMVariants.D1.Stage.Audit
public import Proofs.BeeKEMVariants.D1.Simulation.Clip

@[expose] public section

namespace BeeKEMVariants.Dynamic.Stage
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster
variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)} {g : Variants.C1.History (Fin M)}
    {r : Request (Fin M)} {creator : Fin M}

open Controller Replay Vault

variable {P S W A : Type}
namespace Trace
variable (z : Trace Q M P S W A)

open Live.Phase

theorem entries (n : ℕ) (le : n ≤ Q) : (z.base n).state.log.length ≤ n := by
  induction n with
  | zero =>
    rw [base,start]
    exact le_rfl
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    have before : (z.idx b).state.log.length ≤ n := by rw [old]; exact ih (by omega)
    rw [show n+1 = b.val+1 from rfl,ending,after]
    dsimp only [Index.next]
    cases z.cmd b with
    | inl _ => exact before.trans (Nat.le_succ n)
    | inr r => exact (Ledger.log_length (z.idx b).state r).trans_le (Nat.succ_le_succ before)

theorem history_size (b : Addr Q M) :
    (z.run b.val).value.app.data.idx.state.hist.seen.card ≤ Q := by
  obtain ⟨⟨q,o⟩,rfl⟩ := finProdFinEquiv.surjective b
  change (z.run (slot q o).val).value.app.data.idx.state.hist.seen.card ≤ Q
  rw [slot_val,(z.track q o.val (Nat.le_of_lt_succ o.isLt)).1]
  exact (z.sound q.val q.isLt.le).valid.bound.trans
    ((z.entries q.val q.isLt.le).trans q.isLt.le)

def clipped : Trace Q M P S W A := {z with k := cap Q z.k}

theorem same_wallet (b : Addr Q M) (x : Fin M) :
    let g := (z.run b.val).value.app.data.idx.state.hist
    D1Recovery.ids g x z.k = D1Recovery.ids g x (cap Q z.k) := by
  intro g
  have h : rows g.event (g.inbox x) x ⊆ g.seen :=
    (Finset.filter_subset _ _).trans (g.sub x)
  exact (D1Clip.same_cap z.k le_rfl).keep
    ((Finset.card_le_card h).trans ((z.history_size b).trans (Nat.le_succ Q)))

theorem same_feed (b : Addr Q M) (q : Fin Q) (o : ℕ) (v : Packet P W) :
    let y := (z.run b.val).value.app
    feed z.client z.k y q o v = feed z.client (cap Q z.k) y q o v := by
  simp only [feed,finish,z.same_wallet b]

theorem same_consume (b : Addr Q M) :
    consumeAt z.π z.program z.lane b (z.run b.val).value =
    consumeAt z.clipped.π z.clipped.program z.clipped.lane b (z.run b.val).value := by
  dsimp only [consumeAt,clipped,program,driver,machine,actor]
  rw [z.same_feed b]
  rfl

theorem same_run (n : ℕ) : z.run n = z.clipped.run n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases lt : n < Q*(M+1)
    · let b : Addr Q M := ⟨n,lt⟩
      change z.run (b.val+1) = z.clipped.run (b.val+1)
      rw [z.advance b,z.clipped.advance b]
      have prior : z.run b.val = z.clipped.run b.val := ih
      dsimp only
      rw [← prior,z.same_consume b]
    have extra (y : Trace Q M P S W A) : y.run (n+1) = y.run n := by
      rw [run,prefixAt,dite_eq_right lt]
      rfl
    rw [extra,extra,ih]

theorem same_score :
    Vault.verdict z.machine z.t z.ideal z.π z.lane =
    Vault.verdict z.clipped.machine z.t z.ideal z.π z.lane := by
  have ck : Ledger.check (z.base Q).state z.k = Ledger.check (z.base Q).state (cap Q z.k) := by
    rw [Bool.eq_iff_iff,Ledger.check_iff,Ledger.check_iff]
    exact pred_cap _ _ (z.entries Q le_rfl)
  have keep : z.step Q = z.clipped.step Q := z.same_run _
  change (if accept z.client z.k (z.step Q).value.app then 1 else (0 : ℝ)) =
    if accept z.client (cap Q z.k) (z.clipped.step Q).value.app then 1 else 0
  unfold base at ck
  rw [← keep,accept,accept,ck]

end Trace

end BeeKEMVariants.Dynamic.Stage
