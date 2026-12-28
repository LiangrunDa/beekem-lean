module

public import Proofs.BeeKEM.PPT.Frontier.Panel
public import Proofs.BeeKEM.PPT.Frontier.Rebuild
public import Proofs.BeeKEM.PPT.Frontier.Replies

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open _root_.Proofs.BeeKEM.Security.Batch (Public Pair)
open IdealSecret (Bits)
variable {A : Type} {enc : A ↪ Word}
variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def restore (c : Local) (box : Seal) (z i : Nat) (base peers focus cts fill : Word) : Word :=
  let pk := left (up base i)
  rebuild c box z (top base) (right base) peers fill i focus (packVersion pk focus peers cts)

theorem restore_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) {X : Type} {H N : Nat}
    (write : X → Word) (s : Batch.Pool.Private (P z) X (bits z) H N)
    (y : Batch.Public (P z) N) (ct : Fin N → (P z).CT) (fill : (P z).SK) (i : Fin H) :
    restore p.program b.encrypt z i.val (store p z write s) (publicCode W z y.peer)
      (W.pk z y.focus) (cipherCode W z ct) (message S z fill) =
      let root := s.1.1.1.2
      let blocks := Batch.Pool.place fill y.peer s.2
      let above := Batch.Path.parent root blocks i
      pathCode W z (Function.update (Batch.Path.frames fill root
        (Function.update blocks i (Batch.Path.disclose (P := P z) (blocks i) y.focus)) i.val)
        i (y.pack above.1 ct)) := by
  unfold restore
  rw [up_store p z write s i y.peer fill,top_store,rows_store]
  simp only [pairCode,left_pair]
  rw [packVersion_value W z _ y ct]
  exact rebuild_value p b z _ _ _ _ _ _ _

@[fun_prop] theorem restore_time {c : Local} {box : Seal} {z i : A → Nat}
    {base peers focus cts fill : A → Word}
    (hc : LocalTime c) (hb : SealTime box)
    (hz : ComputableInPolyTime z enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hbase : ComputableInPolyTime base enc encBits)
    (hpeers : ComputableInPolyTime peers enc encBits)
    (hfocus : ComputableInPolyTime focus enc encBits)
    (hcts : ComputableInPolyTime cts enc encBits)
    (hfill : ComputableInPolyTime fill enc encBits) :
    ComputableInPolyTime (fun a ↦ restore c box (z a) (i a) (base a)
      (peers a) (focus a) (cts a) (fill a)) enc encBits :=
  let top := right_time (left_time (left_time (left_time hbase)))
  let packed := packVersion_time (left_time (up_time hbase hi)) hfocus hpeers hcts
  rebuild_time hc hb hz top (right_time hbase) hpeers hfill hi hfocus packed

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
