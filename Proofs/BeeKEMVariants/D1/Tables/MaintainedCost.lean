module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedTape

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {Q : Nat} {P S W A : Type} (tr : Stage.Trace Q M P S W A)
    {φ : Slots M} {tape : Fin Q → Input M} {w : Network M} {msg : Input M}
    {n : Nat} {q : Fin Q}

variable {r : Request (Fin M)} {u a : Fin M} {j : Nat}

open Head.LocalName HistoryPull.Named
open D1Wire.Meta (token archiveHeaders papers pool)

variable {l : Local M}

def net (b : Fin Q) (w : Link tr b) (x : Fin M) (i : Nat) (bytes : Ptr (Fin M) → Nat) :=
  let z := pulled tr b w x i
  HistoryPull.meter z bytes (messages z).length

def networkBill (b : Fin Q) (w : Link tr b) (x : Fin M) (i : Nat) (bytes : Ptr (Fin M) → Nat) :=
  let ok := (archive_ok tr b.val b.isLt.le w.auth w.localOK).1
  let z := pulled tr b w x i
  let count := (gap (tr.idx b).state.hist x i).card
  let e := HistoryPull.edges ok.graph z.order
  HistoryPull.bill e (count + (notes z).length) count z.reserve.length z.transfer.length
    (HistoryPull.volume bytes z.transfer)

theorem net_exact (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (w : Link tr q) (bytes : Ptr (Fin M) → Nat) :
    net tr q w x i bytes = networkBill tr q w x i bytes := by
  have known := (reached tr hit).1
  obtain ⟨ok,has⟩ := archive_ok tr q.val q.isLt.le w.auth w.localOK
  have eq := (ok.cost (installed tr x q.val q.isLt.le ok) known (has _ known) bytes).1
  let g := (tr.base q.val).state.hist
  have same : gap (tr.idx q).state.hist x i = g.dag.atEvent i \ g.inbox x := by
    rw [tr.old]
    ext
    simp only [gap,g,Finset.mem_sdiff,Finset.mem_union]
    tauto
  dsimp only [networkBill]
  rw [same]
  exact eq

theorem Exact.ordinary (loc : Resolve M) (ok : Exact tr l (handles tr loc) q.val)
    (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (init : Metadata M) (full : Home.Ordinary tr q x i) :
    let g := (tr.idx q).state.hist
    let msg := Input.deliver x [singleInput tr q init loc x i]
    let next := Maintained.execute l (creation tr q) (tip tr q.val) msg
    Exact tr next.1 (handles tr loc) (q.val+1) ∧
      expense l (creation tr q) (tip tr q.val) msg ≤
        ceiling (people g x) (people (g.receive x i) x) (splitAtEvent g (g.inbox x) i) + 6 := by
  have src := direct_ok tr hit init loc full
  have len := src.length.symm
  have step := ok.execute tr (msg := .deliver x [singleInput tr q init loc x i])
    (by rw [hit]; exact ⟨_,rfl,src⟩)
  refine ⟨step.1,?_⟩
  apply step.2.trans
  dsimp only [price]
  rw [hit,boundFor,receiveBound,len]
  dsimp only
  unfold Home.Ordinary at full
  rw [ite_eq_left full]
  exact le_rfl

theorem Exact.delayed (loc : Resolve M) (ok : Exact tr l (handles tr loc) q.val)
    (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (init : Metadata M) (w : Link tr q) (bytes : Ptr (Fin M) → Nat)
    (lag : ¬ Home.Ordinary tr q x i) :
    let g := (tr.idx q).state.hist
    let h := (gap g x i).card
    let as := restored tr q w init loc x i
    let msg := Input.deliver x as
    let next := Maintained.execute l (creation tr q) (tip tr q.val) msg
    Exact tr next.1 (handles tr loc) (q.val+1) ∧ as.length = h ∧ 2 ≤ h ∧
      expense l (creation tr q) (tip tr q.val) msg + net tr q w x i bytes ≤
        repair (people (g.receive x i) x) h + (3*h+3) + networkBill tr q w x i bytes := by
  have src := restored_ok tr hit w init loc
  have step := ok.execute tr (msg := .deliver x (restored tr q w init loc x i))
    (by rw [hit]; exact ⟨_,rfl,src⟩)
  obtain ⟨_,_,_,_,_,_,fresh⟩ := Home.receive_source tr hit
  refine ⟨step.1,src.length,src.length ▸ src.more fresh lag,?_⟩
  rw [net_exact tr hit]
  apply Nat.add_le_add _ le_rfl
  apply step.2.trans
  dsimp only [price]
  rw [hit,boundFor,receiveBound]
  dsimp only
  unfold Home.Ordinary at lag
  rw [ite_eq_right lag]

end BeeKEMVariants.Dynamic.Maintained
