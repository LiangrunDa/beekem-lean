module

public import Proofs.BeeKEMVariants.D1.Stream.Frame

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

def ValidAnswers (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (n : ℕ) (bank : ℕ → Word) : Prop :=
  ∀ j ∈ (tr.base n).state.hist.seen, ((tr.base n).state.hist.event j).row.isSome →
    ∀ i, lookup tr.flags j = some i → bank j = List.ofFn (tr.lane (session M i)).1.word

structure Accurate (S : Setup P bits) (W : Wire P)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (n : ℕ) (y : Frame Q M A) : Prop where
  pub : y.pub = publicPart W z (Play.view tr n)
  memory : y.memory = Play.state tr n
  held : ∀ u, y.held u = wallet S z (Recover.heldAt tr n u)
  bank : ValidAnswers tr n y.answers

theorem initial (sim : Simulates S W z tr.client d) :
    Accurate S W tr 0 (beginAt d Q tr.anchor) := by
  constructor
  · rw [Play.view,tr.start]
    rfl
  · rw [Play.state,tr.start]
    exact sim.init
  · intro u
    rw [Recover.held_initial]
    rfl
  intro j mem
  rw [Trace.base,tr.start] at mem
  exact (Finset.notMem_empty _ mem).elim

theorem Accurate.index (ok : Accurate S W tr q.val y) : y.pub.idx = tr.idx q := by
  rw [ok.pub,Play.old_view]
  rfl

theorem Accurate.command (ok : Accurate S W tr q.val y) (sim : Simulates S W z tr.client d) :
    d.move y.memory = tr.cmd q := by rw [sim.move,ok.memory,Play.old_move]

theorem Accurate.posting (ok : Accurate S W tr q.val y) (sim : Simulates S W z tr.client d) :
    decided d y = (tr.idx q).event (tr.cmd q) := by
  rw [decided,ok.index,ok.command sim]

theorem Accurate.old_packets (ok : Accurate S W tr q.val y) (u : Fin M) :
    old y.pub u = D1Wire.oldPackets (W.pk z) List.ofFn tr q u := by
  rw [ok.pub]
  let s := Play.view tr q.val
  funext j
  by_cases mem : j ∈ s.idx.state.hist.inbox u
  · change old (publicPart W z s) u j =
      D1Wire.represent (W.pk z) List.ofFn (Recover.atMessages (s.snapshot u ([] : Held Unit)) j)
    rw [Recover.messages_eq _ mem]
    simp [old,publicPart,mem]
  · have no : Recover.entryAt (s.snapshot u ([] : Held Unit)) j = none := by
      apply List.find?_eq_none.mpr
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      have ne : i ≠ j := fun eq ↦ mem (eq ▸ (Finset.mem_sort _).mp hi)
      simpa only [Stage.Public.fetch,beq_iff_eq] using ne
    change old (publicPart W z s) u j =
      D1Wire.represent (W.pk z) List.ofFn (Recover.atMessages (s.snapshot u ([] : Held Unit)) j)
    simp [old,publicPart,mem,Recover.atMessages,no,D1Wire.represent]

def material (S : Setup P bits) (W : Wire P)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A) (q : Fin Q) :=
  match (tr.idx q).event (tr.cmd q) with
  | none => silent (bits z)
  | some a => (actual tr S W q a).value

theorem Accurate.post_eq (ok : Accurate S W tr q.val y) (sim : Simulates S W z tr.client d)
    (p : Inputs S W m t r)
    (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = Recover.lane S z X) :
    post d p.program z y (block X q) = material S W tr q := by
  unfold post material
  rw [ok.posting sim]
  cases pub : (tr.idx q).event (tr.cmd q) with
  | none => rfl
  | some a =>
    dsimp only
    rw [ok.index,ok.old_packets,D1Wire.Entropy.real_full p tr ordinary honest pub]

theorem patch_eq (S : Setup P bits) (W : Wire P)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A) (q : Fin Q) :
    (material S W tr q).patch = D1Wire.represent (W.pk z) List.ofFn (tr.patch q) := by
  unfold material
  cases pub : (tr.idx q).event (tr.cmd q) with
  | some a => rfl
  | none => rw [D1Wire.no_patch tr q pub]; rfl

end BeeKEMVariants.Dynamic.Stream
end
