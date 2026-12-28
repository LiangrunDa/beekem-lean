module

public import Proofs.BeeKEMVariants.D1.Machine.TapePlan

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Tape

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT D1Wire D1Wire.Entropy

variable {d : Finset ℕ} {live : Bool} {n b : ℕ}

open Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {A : Type} {d : Client M Word Word Word A} {y : Stream.Frame Q M A}
    {tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A}

theorem accurate_route (ok : Stream.Accurate S W tr q.val y)
    (sim : Stream.Simulates S W z tr.client d) :
    route d q y =
      ((tr.idx q).event (tr.cmd q)).map (current (tr.idx q) q (tr.cmd q)) := by
  rw [route,ok.posting sim,ok.index,ok.command sim]

theorem accurate_read (ok : Stream.Accurate S W tr q.val y)
    (sim : Stream.Simulates S W z tr.client d) (pub : tr.Posted q a)
    (n b : ℕ) (u : ℕ → Bool) :
    Ready (dirty y.pub.idx.state.hist a) a.row.isSome n b u (drive (route d q y) n b u) := by
  rw [accurate_route ok sim,pub,ok.index]
  exact run_ready tr pub n b u

theorem issue (ok : Stream.Accurate S W tr q.val y)
    (sim : Stream.Simulates S W z tr.client d) (pub : tr.Posted q a)
    (C : Local) (n b : ℕ) (u : ℕ → Bool) :
    let r := drive (route d q y) n b u
    let h := y.pub.idx.state.hist
    let ds := dirty h a
    let live := a.row.isSome
    let t := sparseCoins ((flatten ds live n b).symm (fun j ↦ u j.val))
    r.value = describe live (ds.sort (· ≤ ·)) t ∧
      Stream.issue d C z n b y u =
        Entropy.produce C z t (Recover.layout (h.publish a) h.rank) h.rank
          (h.inbox a.author) (Stream.old y.pub a.author) live ∧
      r.stop = Stream.consume d n b y ∧
      r.value.bits = (List.range r.stop).map u ∧
      r.ticks ≤ 4*r.stop+36*(tr.frame q).dirty.card+40 := by
  have ready := accurate_read ok sim pub n b u
  dsimp only
  rw [Stream.issue,Stream.consume,ok.posting sim,pub]
  refine ⟨ready.value,rfl,ready.stop,ready.sequence,?_⟩
  have cost := ready.cost
  rw [ok.index,dirty_frame tr pub] at cost
  exact cost

end BeeKEMVariants.Dynamic.D1Tape
