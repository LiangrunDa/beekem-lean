module

public import Proofs.BeeKEM.PPT.Frontier.Panel
public import Proofs.BeeKEM.PPT.Frontier.Rebuild
public import Proofs.BeeKEM.PPT.Frontier.Replies

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Flex.Machine (target)

variable {P : Nat → Suite} {bits m q r Q : Nat → Nat} {S : Setup P bits} {W : Wire P}

def rootData (p : Inputs S W m q r) (b : Boxes p) : Expand := fun z i y side ↦
  let data := left (left (left side))
  let rows := right data
  let peers := right (left (left side))
  let pad := message S z (S.fill z)
  let fresh := pair (pair (left (right y)) pad) (right side)
  let updated := changeRow rows i fresh
  let path := makePath p.program b.encrypt z (top data) updated peers pad (len rows)
  let replies := rootAnswers i rows (right (left side)) (right (right y))
  pair peers (pair (context data) (pair path replies))

theorem rootData_time (p : Inputs S W m q r) (b : Boxes p) : Expands (rootData p b) := by
  let front := encProd (encProd encUnary encUnary) encBits
  have hdr := ComputableInPolyTime.fst front encBits
  have side := ComputableInPolyTime.snd front encBits
  have z := hdr.fst'.fst'
  have i := hdr.fst'.snd'
  have challenge := right_time hdr.snd'
  have data := left_time (left_time (left_time side))
  have root := right_time (left_time (left_time (left_time data)))
  have ctx := right_time (left_time data)
  have rows := right_time data
  have peers := right_time (left_time (left_time side))
  have pad := (pad_time p.size p.good).comp z
  have fresh := pair_time (pair_time (left_time challenge) pad) (right_time side)
  have updated := changeRow_time rows i fresh
  have path := makePath_time p.good.time b.time z root updated peers pad (len_time rows)
  have replies := rootAnswers_time i rows (right_time (left_time side)) (right_time challenge)
  exact pair_time peers (pair_time ctx (pair_time path replies))

theorem rootData_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat)
    {X : Type} {H N : Nat} (write : X → Word) (D : Raw.Delivery (P z) X (bits z) H N)
    (fill : D.fill = S.fill z) (encode : D.encode = S.e z)
    (i : Fin H) (y : Batch.Root.Output (P z) (bits z)) (s : Raw.Side (P z) X (bits z) H N) :
    rootData p b z i.val (pair (W.pk z y.1) (pair (W.pk z y.2.1) (List.ofFn y.2.2)))
        (exposed p z write s) =
      rawViewCode W z s.1.1.2 (write s.1.1.1.1.2)
        (D.versions H (Raw.plug i s.1 ((y.2.1,D.fill),s.2) y.2.2))
        (Function.update (D.values i.val (Raw.hide s.1)) i y.2.2) := by
  have fresh : pair (pair (W.pk z y.2.1) (message S z (S.fill z))) (extraCode p z s.2) =
      rowCode p z ((y.2.1,S.fill z),s.2) := rfl
  have size : len (layersCode p z s.1.1.1.2) = H := len_arr _
  have replies := rootAnswers_value p z i D encode (Raw.hide s.1) y.2.2
  simp only [Raw.hide] at replies
  simp only [rootData, exposed, left_pair, right_pair, top_store, rows_store, context_store]
  rw [fresh, changeRow_value, size, makePath_value, replies]
  simp only [rawViewCode, Raw.Delivery.versions, Raw.plug, Raw.hide, fill]

theorem observe_root {p : Inputs S W m q r} {D : RawPlans P bits m q Q} {f : Observer}
    (b : Boxes p) (pos : ComputableInPolyTime Q encUnary encNat) (shape : RawShape S D)
    (time : Time f) (read : RawReads p D f) (V : Compile.Original.Devices D) :
    RootBatch (bits := bits) W (p.side pos) (fun z k ↦ Raw.Machine.out (V z k)) := by
  refine ⟨route Q (Varying.height q) (rootData p b) f,
    route_time pos p.size.height (rootData_time p b) time, ?_⟩
  intro z k y x
  change route Q (Varying.height q) (rootData p b) f
    (((z,k),pair (W.pk z y.1) (pair (W.pk z y.2.1) (List.ofFn y.2.2))),
      pair (address x.1) (exposed p z (p.reserve.code z) x.2)) = (Raw.Machine.out (V z k) y x).value
  rw [Raw.Machine.out]
  cases hit : target (Q z) (Varying.height q z) x.1 with
  | none => exact route_no (Q := Q) (h := Varying.height q) hit _ _ _ _ _
  | some t =>
    obtain ⟨fill, encode⟩ := shape z k t.index t.branch
    rw [route_yes (Q := Q) (h := Varying.height q) hit,
      rootData_value p b z (p.reserve.code z) _ fill encode t.layer y x.2, read]
    exact congrArg (Flex.Machine.answer t.branch) (Raw.Machine.public_value (V z k t.index t.branch)
      t.layer y x.2).symm

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
