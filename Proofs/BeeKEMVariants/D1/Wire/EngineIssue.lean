module

public import Proofs.BeeKEMVariants.D1.Wire.EnginePublish

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    {tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A}
    {d : Client M Word Word Word A} {y : Stream.Frame Q M A}
    {bank : Bank Q} {e : ℕ → Fin Q}

def idle : Execution := ⟨⟨⟨[],none,none⟩,⟨0,0,0,0⟩,1⟩,0,0,1⟩

def issue (C : Local) (z n b M : ℕ) (bank : Bank Q)
    (action : Option (Bool × Input Q)) (u : ℕ → Bool) : Execution :=
  match action with
  | none => idle
  | some (live,j) => publish C z n b M bank live j u

theorem quiet (no : Stream.decided d y = none) (C : Local) (n b : ℕ) (u : ℕ → Bool)
    (db : Bank Q) :
    let r := issue C z n b M db none u
    r = idle ∧ asWork b r.result = Stream.issue d C z n b y u ∧
      r.stop = Stream.consume d n b y ∧ r.reads = 0 := by
  rw [Stream.issue,Stream.consume,no]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem posted (ok : Stream.Accurate S W tr q.val y)
    (sim : Stream.Simulates S W z tr.client d) (pub : tr.Posted q a)
    (slots : Slots tr q a e) (loaded : Loaded (W.pk z) List.ofFn tr q a e bank)
    (C : Local) (n b : ℕ) (u : ℕ → Bool) :
    let r := publish C z n b M bank a.row.isSome (here tr q a e) u
    r.result.val = raw (Stream.issue d C z n b y u).value ∧
      asWork b r.result = Stream.issue d C z n b y u := by
  have align := here_aligned (W.pk z) List.ofFn tr pub slots loaded
  rw [Stream.issue,ok.posting sim,pub]
  dsimp only
  rw [ok.index,ok.old_packets]
  apply sample_eq
  · rw [Entropy.dirty,public_layout tr pub]
    exact (frame_cost tr pub).1
  rw [Entropy.dirty,public_layout tr pub]
  exact align

noncomputable def command (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (q : Fin Q) (e : ℕ → Fin Q) :=
  ((tr.idx q).event (tr.cmd q)).map fun a ↦ (a.row.isSome,here tr q a e)

theorem issue_eq (ok : Stream.Accurate S W tr q.val y)
    (sim : Stream.Simulates S W z tr.client d)
    (slots : ∀ a, tr.Posted q a → Slots tr q a e)
    (loaded : ∀ a, tr.Posted q a → Loaded (W.pk z) List.ofFn tr q a e bank)
    (C : Local) (n b : ℕ) (u : ℕ → Bool) :
    let r := issue C z n b M bank (command tr q e) u
    r.result.val = raw (Stream.issue d C z n b y u).value ∧
      asWork b r.result = Stream.issue d C z n b y u ∧ r.stop = Stream.consume d n b y := by
  rw [command]
  cases event : (tr.idx q).event (tr.cmd q) with
  | none =>
    have off := (ok.posting sim).trans event
    rw [Stream.issue,Stream.consume,off]
    exact ⟨rfl,rfl,rfl⟩
  | some a =>
    have proof := posted ok sim event (slots a event) (loaded a event) C n b u
    refine ⟨proof.1,proof.2,?_⟩
    rw [← Stream.issue_read d C z y u,← proof.2]
    obtain ⟨stop,_,cost,_⟩ :=
      publish_cost C z n b M bank a.row.isSome (here tr q a e) u (fixed id 0)
    dsimp only [issue,Option.map_some,asWork]
    rw [cost]
    exact stop

theorem installed (ok : Stream.Accurate S W tr q.val y)
    (sim : Stream.Simulates S W z tr.client d) (pub : tr.Posted q a)
    (slots : Slots tr q a e)
    {ram : Memory} (space : Space ram Q M) {is : List ℕ}
    (all : is.toFinset = inbox tr q a)
    (C : Local) (n b : ℕ) (u : ℕ → Bool) :
    let received := files e (Stream.old y.pub a.author) is
    let db := view (Q := Q) (load received ram).val
    let r := publish C z n b M db a.row.isSome (here tr q a e) u
    r.result.val = raw (Stream.issue d C z n b y u).value ∧
      asWork b r.result = Stream.issue d C z n b y u := by
  dsimp only
  rw [ok.old_packets]
  apply posted ok sim pub slots _ C n b u
  exact start space all
    (fun i hi j hj ↦ slots i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)) _

end BeeKEMVariants.Dynamic.D1Wire.Engine
