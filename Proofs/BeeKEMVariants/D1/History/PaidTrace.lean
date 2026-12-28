module

public import Proofs.BeeKEMVariants.D1.History.PaidRefresh
public import Proofs.BeeKEMVariants.D1.Wire.WireHeadOrigin

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Paid

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Head.LocalName

variable {Q M i j n k : ℕ} {x : Fin M} {A α β γ Sig : Type}
    {g t : Variants.C1.History (Fin M)} {st ft : Ledger.State (Fin M)}
open D1Wire.Meta

variable {q : Fin Q} {a : Variants.C1.Event (Fin M)} {db : Cache (Fin M)}
    {xs : List (Packet (Fin M) Unit)} {homes : Fin M → Permit.Home (Fin M)}
    (tr : Stage.Trace Q M α β γ A)

theorem material (last : n ≤ Q) :
    Public (token M) (tr.base n).state (archiveHeaders tr n) (papers tr n) := by
  have pub := actual (token M) tr.anchor (requests tr n)
  rw [final,requests_run tr n last] at pub
  exact pub

theorem homes_exist (last : n ≤ Q) : ∃ homes, Permit.Valid (tr.base n).state homes := by
  rw [← requests_run tr n last]
  exact Permit.valid_run _ _

theorem issued_packet (pub : tr.Posted q a) (later : q.val < n) (last : n ≤ Q) :
    headerPacket (Sig := Unit) (tr.base n).state (original tr q a) =
      .real (causal tr q a) :=
  congrArg Packet.real (causal_stable tr pub later last)

theorem issued_archive (pub : tr.Posted q a) (later : q.val < n) (last : n ≤ Q) :
    original tr q a ∈ archiveHeaders tr n :=
  (original_iff tr last _).mpr ⟨q,later,a,pub,rfl⟩

theorem issued_schedule (pub : tr.Posted q a) (later : q.val < n) (last : n ≤ Q)
    {ids : List ℕ} (top : Boundary.Topo (tr.base n).state.hist.dag
      ((tr.base n).state.hist.dag.past (tr.idx q).state.hist.rank) ids) :
    ∃ xs db, Path (pool tr n) (fun _ ↦ none) xs db ∧
      visible xs = ids.map (address (tr.base n).state) ∧
      Ready db (.real (Sig := Unit) (causal tr q a)) := by
  rw [← issued_packet tr pub later last]
  exact schedule (material tr last) (issued_archive tr pub later last) top

theorem issued_flags (pub : tr.Posted q a) (later : q.val < n) (last : n ≤ Q)
    (path : Path (pool tr n) (fun _ ↦ none) xs db) (x : Fin M) :
    let st := (tr.base n).state
    let p := Packet.real (Sig := Unit) (causal tr q a)
    inspect db (received st x) (localRecords st x xs) xs p =
      if (check db p.refs).1 then some (checks st x (tr.idx q).state.hist.rank) else none := by
  dsimp only
  rw [← issued_packet tr pub later last]
  exact inspect_eq (material tr last) (located_trace tr last) path
    (issued_archive tr pub later last) x

theorem issued_ready (pub : tr.Posted q a) (later : q.val < n) (last : n ≤ Q)
    (ok : Permit.Valid (tr.base n).state homes)
    (path : Path (pool tr n) (fun _ ↦ none) xs db) (x : Fin M) :
    let st := (tr.base n).state
    let p := Packet.real (Sig := Unit) (causal tr q a)
    evaluate st homes x db xs (original tr q a) =
      if (check db p.refs).1
      then some (Policy.ready st.hist.dag st.hist.event st.hist.seen st.hist.inbox
        (tr.idx q).state.hist.rank x) else none := by
  dsimp only
  rw [← issued_packet tr pub later last]
  exact evaluate_eq (material tr last) (located_trace tr last) ok path
    (issued_archive tr pub later last) x

theorem no_skip_trace (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (new : j ∈ (tr.base (q.val+1)).state.hist.inbox x \ (tr.idx q).state.hist.inbox x)
    (prior : j ≠ i) (later : q.val < n) (last : n ≤ Q) :
    let g := (tr.base n).state.hist
    ¬ Active g.dag g.event (g.dag.atEvent j) x := by
  have ext := (tr.later (show q.val+1 ≤ n from later) last).hist
  rw [tr.ending,Stage.Trace.after] at ext new
  cases cmd : tr.cmd q with
  | inl _ => rw [cmd] at hit; contradiction
  | inr req =>
    rw [cmd] at hit ext new
    exact no_skip (st := (tr.idx q).state) (req := req) hit ext new prior

end BeeKEMVariants.Dynamic.D1Paid
end
