module

public import Proofs.BeeKEMVariants.D1.History.LinkMake
public import Proofs.BeeKEMVariants.D1.Tables.FlatTrace
public import Proofs.BeeKEMVariants.D1.Machine.BatchSize

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Link
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open BeeKEMVariants.Dynamic.Embedding

variable {Q M : ℕ} {A : Type} {e : A ↪ Word}
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Security.PPT (Wire Local ShareCorrect)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {C : Local} {z t : ℕ}

def emitEncoding := encProd encBits (encProd encBits Sensor.edgesEncoding)

def emit (C : Local) (z M Q now : ℕ) (lane ledger sent decision db : Word)
    (prior : Sensor.Edges) : Word × Word × Sensor.Edges :=
  let w := left ledger
  let v := Flat.work M Q now db w decision
  let f := D1Logic.Lookup.amendFor Q sent now decision
  let data := make M now v f decision
  let out := D1Batch.produce C z M now lane data prior
  (out.1,Flat.record Q db w decision v,out.2)

@[fun_prop] theorem emit_time {k m b now : A → ℕ} {lane ledger sent decision db : A → Word}
    {prior : A → Sensor.Edges} (tc : LocalTime C)
    (hz : ComputableInPolyTime k e encUnary)
    (hm : ComputableInPolyTime m e encUnary)
    (hq : ComputableInPolyTime b e encUnary)
    (hn : ComputableInPolyTime now e encUnary)
    (hl : ComputableInPolyTime lane e encBits)
    (hs : ComputableInPolyTime ledger e encBits)
    (hf : ComputableInPolyTime sent e encBits)
    (hd : ComputableInPolyTime decision e encBits)
    (hb : ComputableInPolyTime db e encBits)
    (hp : ComputableInPolyTime prior e Sensor.edgesEncoding) :
    ComputableInPolyTime (fun x ↦ emit C (k x) (m x) (b x) (now x) (lane x)
      (ledger x) (sent x) (decision x) (db x) (prior x)) e emitEncoding := by
  have hw := left_time hs
  have hv := Flat.work_time hm hq hn hb hw hd
  have ha := D1Logic.Lookup.amendFor_time hq hf hn hd
  have info := make_time hm hn hv ha hd
  have out := D1Batch.produce_time tc hz hm hn hl info hp
  exact out.fst'.prod ((Flat.record_time hq hb hw hd hv).prod out.snd')

theorem emit_eq (hc : ShareCorrect S W C)
    (tr : D1Port.World P bits z Q (M+1) A) (hπ : tr.π = primitive S z) (q : Fin Q) :
    emit C z (M+1) Q q.val (D1Exec.laneCode S W z tr.lane)
      (D1Logic.encode Q (tr.idx q).state) (D1Logic.Lookup.table (tr.idx q).sent)
      (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q))) (Flat.book Q (tr.idx q).book)
      (D1Batch.priorEdges tr q.val) =
      (D1Port.patchCode W z (tr.patch q),Flat.book Q (tr.base (q.val+1)).book,
        D1Batch.priorEdges tr (q.val+1)) := by
  have ok := tr.certified q
  dsimp only [emit]
  rw [D1Logic.core_encode,
    Flat.work_value q _ _ _ ok.cat (Flat.room ok),
    D1Logic.Lookup.amendFor_value,make_eq,Flat.record_value,
    D1Batch.produce_eq hc tr hπ,tr.ending]
  rfl

def emitBound (M Q t : ℕ) :=
  D1Batch.outputBound (Q*(M+1)) t + 2*(Flat.bookBound M Q Q) + 1

@[fun_prop] theorem emitBound_time {m b k : A → ℕ}
    (hm : ComputableInPolyTime m e encUnary)
    (hq : ComputableInPolyTime b e encUnary)
    (ht : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x ↦ emitBound (m x) (b x) (k x)) e encUnary :=
  unary_add' (unary_add' (D1Batch.outputBound_time (unary_mul' hq (unary_add' hm (.const 1))) ht)
    (unary_mul' (.const 2) (Flat.bookBound_time hm hq hq))) (.const 1)

theorem trace_length {tr : D1Port.World P bits z Q M A} (ok : D1Port.Budget S W z t tr)
    (q : Fin Q) :
    (emitEncoding (D1Port.patchCode W z (tr.patch q),Flat.book Q (tr.base (q.val+1)).book,
      D1Batch.priorEdges tr (q.val+1))).length ≤ emitBound M Q t := by
  have h := D1Batch.trace_length ok q
  have b := (Flat.sized_base tr (q.val+1) q.isLt).bound
  simp only [emitEncoding,D1Batch.outputEncoding,length_encProd,encBits_apply,emitBound] at h ⊢
  omega

theorem emit_length {tr : D1Port.World P bits z Q (M+1) A} (hc : ShareCorrect S W C)
    (ok : D1Port.Budget S W z t tr) (hπ : tr.π = primitive S z) (q : Fin Q) :
    (emitEncoding (emit C z (M+1) Q q.val (D1Exec.laneCode S W z tr.lane)
      (D1Logic.encode Q (tr.idx q).state) (D1Logic.Lookup.table (tr.idx q).sent)
      (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q))) (Flat.book Q (tr.idx q).book)
      (D1Batch.priorEdges tr q.val))).length ≤ emitBound (M+1) Q t := by
  rw [emit_eq hc tr hπ]
  exact trace_length ok q

end BeeKEMVariants.Dynamic.D1Link
end
