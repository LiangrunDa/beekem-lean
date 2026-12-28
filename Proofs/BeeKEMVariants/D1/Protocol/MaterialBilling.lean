module

public import Proofs.BeeKEMVariants.D1.Protocol.MaterialChange

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Material

open Security Head.LocalName
open Head.Relay
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

open BeeKEMVariants.Dynamic.Directory (Archive wireBits)
variable {B : ℕ} {xs : List (Meta.Item M)} {db : Cache (Fin M)}

def machine (B n : ℕ) (x : Fin M) := device B (log tr n x)

theorem installed_step (B : ℕ) (cmd : tr.cmd q = .inr (.deliver a j x))
    (idx : (tr.idx q).state.index a j = some i)
    (src : Home.Origin tr q.val i b r e) :
    machine tr B (q.val+1) x =
      (load (report tr q.val b e)).foldl (Device.insertOne B) (machine tr B q.val x) := by
  rw [machine,batch tr cmd idx src,bundle,append,rows,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  rfl

theorem head_bit (wide : 0 < B) (pub : tr.Posted b e) (prior : b.val < n)
    (bound : n ≤ Q) (sup : HotWire.Supply tr n b e xs db) (x : Fin M) :
    let z := device B (bundle tr n x b e)
    let done := D1Paid.received (tr.base n).state x
    HotWire.indexed (Meta.causal tr b e) (D1Paid.done done) (press B z done)
      (HotWire.join db (HotWire.prepared tr n x xs).values) =
      HotWire.cells tr n b e x xs db := by
  intro z done
  have stored : report tr n b e ∈ bundle tr n x b e := by simp [bundle]
  have eq := indexed tr wide (trusted tr pub prior bound x) stored done
    (HotWire.join db (HotWire.prepared tr n x xs).values)
  exact eq.trans ((HotWire.indexed_eq tr pub prior.le bound x _ _).trans
    (HotWire.use_prepared tr sup x))
structure Bill (B : ℕ) (q b : Fin Q) (e : Event (Fin M)) (x : Fin M)
    (xs : List (Meta.Item M)) (db : Cache (Fin M)) : Prop where
  supplied : Depot.get (slots tr q.val e.author) (HotWire.refs tr b e) =
    (some (response tr q.val b e),(response tr q.val b e).length)
  stage : log tr (q.val+1) x = bundle tr q.val x b e
  append : machine tr B (q.val+1) x =
    (load (report tr q.val b e)).foldl (Device.insertOne B) (machine tr B q.val x)
  relation : (rows (log tr (q.val+1) x)).length =
    (rows (log tr q.val x)).length + (names (response tr q.val b e)).length
  papers : (packets (log tr (q.val+1) x)).length =
    (packets (log tr q.val x)).length + (response tr q.val b e).length
  counter : (machine tr B (q.val+1) x).t.bank.count = (rows (log tr (q.val+1) x)).length
  valid : (machine tr B (q.val+1) x).Good B
  size : let c := (machine tr B (q.val+1) x).t.bank.cap
         c = 1 ∨ B * c * c < 4 * (rows (log tr (q.val+1) x)).length
  direct : (HotWire.cells tr q.val b e x xs db).length = (HotWire.refs tr b e).length
  receive : let z := machine tr B (q.val+1) x
            charge B z (Meta.causal tr b e) ≤ 1 + 2 * (2 * z.t.bank.cap - 1)
  loaded : let old := front tr q.val x
           let new := front tr (q.val+1) x
           let ps := (response tr q.val b e).map Packet.aux
           let step := old.state.load ps
           new.state = step.state ∧ new.frames + 1 = old.frames + step.frames ∧
             Directory.Archive.Census old.state ps step
  directory : lookup tr q.val (log tr (q.val+1) x) xs (Meta.causal tr b e) db
  hot : let z := machine tr B (q.val+1) x
        let done := D1Paid.received (tr.base q.val).state x
        HotWire.indexed (Meta.causal tr b e) (D1Paid.done done) (press B z done)
          (HotWire.join db (HotWire.prepared tr q.val x xs).values) =
          HotWire.cells tr q.val b e x xs db

theorem bill (wide : 0 < B) (cmd : tr.cmd q = .inr (.deliver a j x))
    (idx : (tr.idx q).state.index a j = some i)
    (src : Home.Origin tr q.val i b r e) (sup : HotWire.Supply tr q.val b e xs db) :
    Bill tr B q b e x xs db := by
  have pub : tr.Posted b e := Index.event_iff.mpr src.actual
  have same := batch tr cmd idx src
  have ok := Device.scan wide (rows (log tr (q.val+1) x))
  refine ⟨obtained tr pub src.before q.isLt.le,same,installed_step tr B cmd idx src,?_,?_,
    ok.2.1,ok.1,(Device.work wide (rows (log tr (q.val+1) x))).2.2,
    (HotWire.visits tr pub _ x xs db).1,charge_bound tr wide _ b e,
    installed_docs tr cmd idx src,?_,?_⟩
  · rw [same,count_batch]
  · rw [same,count_notes]
  · rw [same]
    exact ready tr pub src.before q.isLt.le x sup
  rw [machine,same]
  exact head_bit tr wide pub src.before q.isLt.le sup x
end Proofs.BeeKEM.Variants.C1.Material
