module

public import Proofs.BeeKEMVariants.D1.Machine.TapeIssue

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Tape

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT D1Wire D1Wire.Entropy

variable {d : Finset ℕ} {live : Bool} {n b : ℕ}

open Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t l : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {A : Type} {d : Client M Word Word Word A} {y : Stream.Frame Q M A}
    {tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A}

structure Checked (d : Client M Word Word Word A) (C : Local) (z n b : ℕ)
    (y : Stream.Frame Q M A) (u : ℕ → Bool) (r : Read Batch) : Prop where
  stop : r.stop = Stream.consume d n b y
  sequence : r.value.bits = (List.range r.stop).map u
  linear : r.ticks ≤ 4*r.stop + 36*r.value.rows.length + 40
  quiet : Stream.decided d y = none →
    r = idle ∧ Stream.issue d C z n b y u = D1Wire.done (Stream.silent b)
  posted : ∀ a, Stream.decided d y = some a →
    let h := y.pub.idx.state.hist
    let ds := dirty h a
    let live := a.row.isSome
    Ready ds live n b u r ∧
    ∀ t : Coins n b, describe live (ds.sort (· ≤ ·)) t = r.value →
      Stream.issue d C z n b y u =
        Entropy.produce C z t (Recover.layout (h.publish a) h.rank) h.rank (h.inbox a.author)
          (Stream.old y.pub a.author) live

theorem checked (ok : Stream.Accurate S W tr q.val y)
    (sim : Stream.Simulates S W z tr.client d) (C : Local) (n b : ℕ) (u : ℕ → Bool) :
    Checked d C z n b y u (drive (route d q y) n b u) := by
  cases hit : Stream.decided d y with
  | none =>
    obtain ⟨idle',silent,stop⟩ := skip hit q C z n b u
    rw [idle']
    exact ⟨stop.symm,rfl,show 1 ≤ 4*0+36*0+40 by decide,fun _ ↦ ⟨rfl,silent⟩,
      fun a h ↦ by rw [hit] at h; contradiction⟩
  | some a =>
    have pub : tr.Posted q a := (ok.posting sim).symm.trans hit
    have ready := accurate_read ok sim pub n b u
    have len := (issue ok sim pub C n b u).2.2.1
    have lin := ready.linear
    rw [ready.sequence,List.length_map,List.length_range] at lin
    refine ⟨len,ready.sequence,lin,?_,?_⟩
    · intro h
      rw [hit] at h
      contradiction
    intro a' h
    obtain rfl := Option.some.inj (hit.symm.trans h)
    refine ⟨ready,?_⟩
    intro t same
    rw [Stream.issue,hit]
    exact (ready.produce same C z (Stream.old y.pub a.author)).symm

variable {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    (p : Frontier.Inputs S W m t l) (sim : Stream.Simulates S W z c d)

include sim in
theorem witness (x : Fin M) (k : ℕ) (w : ℕ → Bool) (clock : Fin Q → Bits (bits z))
    (u : Fin Q → ℕ → Bool) :
    ∃ X I, Stream.Witness p x c d k w clock u X I ∧
      ∀ q : Fin Q,
        let frame := Stream.sampled p d x k w clock u q.val
        Checked d p.program z (S.pairs z).length (bits z) frame (u q)
          (drive (route d q frame) (S.pairs z).length (bits z) (u q)) := by
  obtain ⟨X,I,ok⟩ := Stream.witness p sim x k w clock u
  refine ⟨X,I,ok,fun q ↦ ?_⟩
  exact checked (ok.prefixes q.val q.isLt.le) sim p.program _ _ _

end BeeKEMVariants.Dynamic.D1Tape
