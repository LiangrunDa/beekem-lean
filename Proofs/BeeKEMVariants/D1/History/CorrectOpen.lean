module

public import Proofs.BeeKEMVariants.D1.History.CorrectPacket

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Correct

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Stage Birth Roster Recover

variable {Q M i j n z k : ℕ} {A α β γ : Type} {x u : Fin M} {q : Fin Q}
  {g h : Variants.C1.History (Fin M)} {s : View} {c : Stage.Index Q M}
  {a : Variants.C1.Event (Fin M)}
variable {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} (p : Frontier.Inputs S W m t r)
variable {w : Stage.Public Q M (P z).PK (Bits (bits z))}
    {d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z))}
    {b : Fin Q} {v : ℕ}

def secret (d : Controller.Lane (Q*(M+1)) α β γ) (w : Stage.Public Q M α γ)
    (s : State M) : Option γ :=
  s.output.bind (original d w)

theorem secret_session (row : (w.idx.state.hist.event i).row.isSome)
    (hit : lookup w.idx.sent i = some q) :
    secret d w (historical w.idx.state.hist i) = some (d (session M q)).1.word := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp row
  rw [secret,event_state]
  simp [sessionId,hx,original,hit]

theorem secret_none (row : (w.idx.state.hist.event i).row = none) :
    secret d w (historical w.idx.state.hist i) = none := by
  rw [secret,event_state]
  simp [sessionId,row]

structure Route (p : Frontier.Inputs S W m t r) (z : ℕ)
    (d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z)))
    (w : Stage.Public Q M (P z).PK (Bits (bits z))) (i j : ℕ) (b q : Fin Q) (v : ℕ) :
    Prop where
  source : lookup w.idx.sent j = some b
  target : lookup w.idx.sent i = some q
  pos : position w.idx.state.hist i j = some v
  leaf : v ∈ Heap.leaves (w.idx.book i).n
  name : (w.idx.book i).nodes v = .leaf (tag Q M j)
  decode :
    let g := w.idx.state.hist
    Open.receive p.program z (slice W z M (latestPacket w.messages (g.dag.atEvent i))) v
      (message S z (d (member M b)).1.pair.2) =
        (List.ofFn (d (session M q)).1.word,Nat.log 2 v + 1)
  cost : Nat.log 2 v + 1 ≤ Nat.clog 2 (w.idx.book i).n + 1

variable (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}

theorem route (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = lane S z X)
    (le : n ≤ Q) (mem : i ∈ (tr.base n).state.hist.seen)
    (row : ((tr.base n).state.hist.event i).row.isSome)
    (key : (historical (tr.base n).state.hist i).key x = some j) :
    ∃ b q v, Route p z tr.lane (tr.step n).value.app.data i j b q v := by
  let g := (tr.base n).state.hist
  have addr : address g (g.dag.atEvent i) x = some j := key
  have known : j ∈ g.seen := g.dag.event_subset g.closed mem (address_row addr).1
  obtain ⟨q,_,found,now⟩ := (tr.sound n le).old mem
  obtain ⟨b,_,born,leaf⟩ := (tr.sound n le).old known
  have ok := ready tr ordinary honest q le mem row found
  have fit := (tr.sound n le).cat i mem
  obtain ⟨v,hv,eq⟩ := fit.locate (mem_roster.mpr ⟨x,addr⟩)
  obtain ⟨openEq,cost⟩ := ok.receive p tr.hm fit hv eq born
  refine ⟨b,q,v,leaf,now,((index_trace tr le mem) j v).mpr ⟨hv,eq⟩,hv,eq,?_,cost⟩
  rw [honest]
  exact openEq

theorem latest_at (closed : g.dag.Closed s) (got : i ∈ s)
    (key : (historical g i).key x = some j) :
    latest g.event (s ∩ g.dag.atEvent i) x = some j := by
  rw [Finset.inter_eq_right.mpr (g.dag.event_subset closed got)]
  exact (address_iff.mp key).2

theorem Route.read {p : Frontier.Inputs S W m t r} (ok : Route p z d w i j b q v)
    (closed : w.idx.state.hist.dag.Closed s) (got : i ∈ s)
    (row : (w.idx.state.hist.event i).row.isSome)
    (key : (historical w.idx.state.hist i).key x = some j)
    (keys : List (ℕ × Word)) (hit : keys.lookup j = some (message S z (d (member M b)).1.pair.2)) :
    let g := w.idx.state.hist
    D1Recovery.read p.program z g.dag g.event s i x (position g i)
        (slice W z M (latestPacket w.messages (g.dag.atEvent i))) keys =
      some (List.ofFn (d (session M q)).1.word,Nat.log 2 v + 1) := by
  have value := ok.decode
  dsimp only at value ⊢
  simp [D1Recovery.read,got,row,latest_at closed got key,ok.pos,hit,value]

theorem key_preserved {π : Controller.Primitive (P z).PK (P z).SK (Bits (bits z))}
    (law : EventLaw π d w i) (key : (materialize w.idx.state.hist
      (w.idx.state.hist.dag.past i)).key x = some j)
    (other : x ≠ (w.idx.state.hist.event i).author)
    (row : (w.idx.state.hist.event i).row.isSome) :
    (historical w.idx.state.hist i).key x = some j := by
  have step := law.change
  dsimp only at step
  rw [step]
  cases he : w.idx.state.hist.event i <;>
    simp_all only [Variants.C1.Event.author,Variants.C1.Event.row,Option.isSome_none,
      Bool.false_eq_true,Option.isSome_some,next,changeKey,ite_false]

def Process (p : Frontier.Inputs S W m t r) (z : ℕ)
    (d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z)))
    (w : Stage.Public Q M (P z).PK (Bits (bits z))) (i : ℕ)
    (mem : i ∈ w.idx.state.hist.seen) : Prop :=
  let g := w.idx.state.hist
  ∀ x j, (materialize g (g.dag.past i)).key x = some j → x ≠ (g.event i).author →
    ∃ b, lookup w.idx.sent j = some b ∧
      let sk := (d (member M b)).1.pair.2
      processMessage p z x (w.fetch i) (fun l _ ↦ w.fetch l) j sk
          (packet_coherent mem x [(j,some sk)]) =
        (historical g i,(secret d w (historical g i)).map List.ofFn)

theorem process (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = lane S z X)
    (le : n ≤ Q) (mem : i ∈ (tr.base n).state.hist.seen) :
    Process p z tr.lane (tr.step n).value.app.data i mem := by
  let w := (tr.step n).value.app.data
  let g := w.idx.state.hist
  intro x j key other
  have past : j ∈ g.dag.past i := (address_row key).1
  obtain ⟨b,_,_,hit⟩ := (tr.sound n le).old (g.closed i mem past)
  refine ⟨b,hit,?_⟩
  dsimp only
  rw [process_packet p (w := w) mem]
  refine congrArg (Prod.mk _) ?_
  cases row : (w.idx.state.hist.event i).row with
  | none =>
    rw [secret_none row]
    rw [D1Recovery.read,row]
    simp
  | some u =>
    have live : (w.idx.state.hist.event i).row.isSome := by rw [row];rfl
    have here := key_preserved (event tr le mem) key other live
    obtain ⟨b',q,v,ok⟩ := route p tr ordinary honest le mem live here
    have eq : b' = b := Option.some.inj (ok.source.symm.trans hit)
    subst b'
    rw [secret_session live ok.target,
      ok.read (g.dag.event_closed i) (Finset.mem_insert_self ..) live here
        [(j,message S z (tr.lane (member M b)).1.pair.2)] (by simp)]
    rfl

end BeeKEMVariants.Dynamic.D1Correct
end
