module

public import Proofs.BeeKEMVariants.D1.Simulation.SensorState
public import Proofs.BeeKEMVariants.D1.History.LinkEmit
public import Proofs.BeeKEMVariants.D1.Protocol.LogicLookupReply
public import Proofs.BeeKEMVariants.D1.Simulation.SensorRollFinish

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Sensor.Entry

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller
open Proofs.BeeKEM.Variants.C1

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r) (a : Fields.Machine.Program)

def advanceRow (x : Fold.Input) (st : State) (now : ℕ) : State :=
  let data := st.1
  let ledger := data.1
  let sent := data.2.1
  let core := Fields.left ledger
  let mem := st.2.2.1
  let stop := D1PortRun.stop a (M p x) mem
  let req := D1PortRun.req a (M p x) mem
  let decision := D1Logic.resolve (Q p x) ledger stop req
  let f := D1Link.emit p.program (z x) (M p x) (Q p x) now (lane x) ledger sent decision
    st.2.1 st.2.2.2.1
  let reply := D1Logic.Lookup.reply (M p x) (n p x) (t p x) (k x) (ideals x) (lane x)
    sent now core req decision data.2.2 f.1
  let update := D1Logic.Roll.advance (M p x) (Q p x) now data stop req decision f.1
  let note := Roll.update (M p x) (Q p x) (j x) now (k x) core decision sent st.2.2.2.2.1
  let used := st.2.2.2.2.2 || D1Logic.Lookup.marks (M p x) sent now decision (slot p x)
  (update,f.2.1,D1PortRun.advance a (M p x) mem reply,f.2.2,note,used)

theorem advanceRow_time : ComputableInPolyTime
    (fun v : (Fold.Input × State) × ℕ ↦ advanceRow p a v.1.1 v.1.2 v.2)
    (Fold.stepEncoding encoding) encoding := by
  have u := ComputableInPolyTime.id' (encIn := Fold.stepEncoding encoding)
  have x := u.fst'.fst'
  have st := u.fst'.snd'
  have now := u.snd'
  have data := st.fst'
  have ledger := data.fst'
  have sent := data.snd'.fst'
  have core := Fields.left_time ledger
  have mem := st.snd'.snd'.fst'
  have hm := M_time p x
  have hq := Q_time p x
  have stop := D1PortRun.stop_time a hm mem
  have req := D1PortRun.req_time a hm mem
  have decision := D1Logic.resolve_time hq ledger stop req
  have f := D1Link.emit_time p.good.time (z_time x) hm hq now (lane_time x) ledger sent
    decision st.snd'.fst' st.snd'.snd'.snd'.fst'
  have reply := D1Logic.Lookup.reply_time hm (n_time p x) (t_time p x) (k_time x)
    (ideals_time x) (lane_time x) sent now core req decision data.snd'.snd' f.fst'
  have upd := D1Logic.Roll.advance_time hm hq now data stop req decision f.fst'
  have note := Roll.update_time hm hq (j_time x) now (k_time x) core decision sent
    st.snd'.snd'.snd'.snd'.fst'
  have mark := bool_or' st.snd'.snd'.snd'.snd'.snd'
    (D1Logic.Lookup.marks_time hm sent now decision (slot_time p x))
  exact upd.prod (f.snd'.fst'.prod ((D1PortRun.advance_time a hm mem reply).prod
    (f.snd'.snd'.prod (note.prod mark))))

end BeeKEMVariants.Dynamic.Embedding.Sensor.Entry
