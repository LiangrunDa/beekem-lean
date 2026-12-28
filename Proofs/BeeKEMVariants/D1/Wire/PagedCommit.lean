module

public import Proofs.BeeKEMVariants.D1.Wire.PagedEpoch

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

namespace Gate
open Proofs.BeeKEM.Variants.C1.Head

variable {M i j : ℕ} {world : Finset ℕ} {name : ℕ → LocalName.Name (Fin M)}
    {m : ℕ → Patch Word Word} {is : List ℕ} {s : Directory.Archive M Unit}
variable {st : State M} {v : File M}

def commit (st : State M) (info : Meta.Record (Fin M)) (saved : PublicRAM) :
    Codec.Meter (State M) :=
  let t := st.dirs.process ⟨[],info,[],[]⟩
  ⟨⟨t.state,Function.update st.tags t.slot st.ram.heads,saved⟩,t.frames+14⟩

theorem committed (ok : Ready world name m is s st) (unique : Set.InjOn name ↑world)
    (inside : j ∈ world) (fresh : j ∉ is) (hit : (Meta.cachePacket v.1).id = .inl (name j))
    (data : v.2 = m j) (x : Fin M) :
    let c := commit st v.1.info (RAM.attach M st.ram v.2).val
    Ready world name m (is++[j]) (Directory.Wire.process s v.1).state c.val ∧
      c.ticks ≤ 63*Meta.metadataBits x v.1.info+14 := by
  have dp := Directory.Depot.process_eq ok.refines ok.valid v.1
  have p := Directory.Wire.process_spec ok.valid v.1
  have added : (st.dirs.process v.1).added = true := by
    rw [dp.added,p.added,hit]
    exact (ok.absent j inside).mpr fresh
  have eq : (step st v).val = (commit st v.1.info (RAM.attach M st.ram v.2).val).val := by
    simp only [step,hit,added,Bool.not_true,ite_true,RAM.receive,Bool.false_eq_true,ite_false]
    rfl
  have ready := (real ok unique inside hit data x).1
  rw [eq] at ready
  refine ⟨ready,?_⟩
  change (st.dirs.process v.1).frames+14 ≤ _
  rw [dp.frames]
  exact Nat.add_le_add_right (Directory.Wire.process_price x ok.valid v.1) _

end Gate

namespace TraceGate
open ScalarTransfer.KeyLaw UniformEntry Birth Head
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z i : ℕ} {q b : Fin Q} {a u : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    {key : Code Word} {is : List ℕ} {vs : List (Gate.File M)}
    {X : Embedding.Draws S z (Q*(M+1))}
    {tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A}
variable {st : Gate.State M} {last : Directory.Archive M Unit}

theorem fresh_commit (pub : tr.Posted q a) (all : is.toFinset = inbox tr q a)
    (old : Gate.Ready (scope tr q a) (names tr q) (extended tr W q a) is last st)
    {ps : Patch Word Word} (eq : ps = represent (W.pk z) List.ofFn (tr.patch q))
    (key : Code Word) (group auth : Word) (x : Fin M) :
    let c := Gate.commit st (Meta.record tr q a 0) (RAM.attach M st.ram ps).val
    let v := Meta.message tr W q a key group auth
    Gate.Ready (scope tr q a) (names tr q) (extended tr W q a)
      (is++[(tr.idx q).state.hist.rank]) (Directory.Wire.process last v).state c.val ∧
        c.ticks ≤ 77*(Meta.encode x v).length := by
  let v := Meta.message tr W q a key group auth
  have data : ps = extended tr W q a (tr.idx q).state.hist.rank := by
    rw [extended,Function.update_self,eq]
  obtain ⟨done,time⟩ := Gate.committed old (disjoint pub)
    (Finset.mem_insert_self ..) (new_event all) (v := (v,ps)) rfl data x
  refine ⟨done,?_⟩
  change (Gate.commit st v.info _).ticks ≤ 77*(Meta.encode x v).length
  change (Gate.commit st v.info _).ticks ≤ 63*Meta.metadataBits x v.info+14 at time
  apply time.trans
  rw [Meta.length_exact,Meta.contextBits,Meta.width]
  omega

end TraceGate

end BeeKEMVariants.Dynamic.D1Wire.Paged
