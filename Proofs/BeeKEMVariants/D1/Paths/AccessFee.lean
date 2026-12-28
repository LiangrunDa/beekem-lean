module

public import Proofs.BeeKEMVariants.D1.Paths.AccessReceipt

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

open D1Traverse
variable {α β γ A : Type} {Q M n i j k l : ℕ} {x : Fin M} {q : Fin Q}
  {e f : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}
  {order : Fin Q → List ℕ}

def Packet.reads (p : Packet Q M α γ) : ℕ :=
  match p.op with
  | .first ids => 1 + ids.length
  | .revise .. => 2

theorem parse_reads (loc : Label M → Fin Q) (msg : Named M α γ) :
    (msg.parse loc).reads = msg.reads := by
  dsimp only [Packet.reads,Named.parse,Named.reads]
  cases msg.op <;> simp only [NamedOp.parse,List.length_map]

def Site.prepare (s : Site Q M α γ) (x : Fin M) (msg : Packet Q M α γ) : ℕ :=
  msg.reads + match msg.op with
    | .first ids => (D1Reset.make msg.id (s.reader msg.id msg.event) ids).steps x
    | .revise old c =>
      1 + ((s.entry old).map fun prior ↦
        (Address.advance msg.id msg.event x prior.frame c).steps).getD 0

def Site.charge (s : Site Q M α γ) (x : Fin M) (msg : Packet Q M α γ) (u : Meter) :=
  s.prepare x msg + msg.patch.length + stores M msg.patch + 4 + u.blocks

structure HeaderFee (actual n : ℕ) (fork : Prop) : Prop where
  sequential : ¬fork → actual ≤ 16 + 4*Nat.clog 2 (n+2)
  merged : fork → actual ≤ 3 + 13*n

structure Fee (actual n : ℕ) (fork : Prop) : Prop where
  sequential : ¬fork → actual ≤ 35 + 14*Nat.clog 2 (n+2)
  merged : fork → actual ≤ 22 + 15*n + 6*Nat.clog 2 n

noncomputable section

theorem Origin.version (ok : Origin tr n i q) :
    (tr.base n).book i = tr.frame q := by
  obtain ⟨b,_,pub,rank,book,_⟩ := Recover.from_history tr q n ok.le i ok.mem
  have birth := tr.birth pub
  rw [rank] at birth
  have eq := Option.some.inj (birth.symm.trans ok.born)
  exact book.trans (congrArg tr.frame eq)

theorem Origin.fee (ok : Origin tr n i q) {out : Option Run} {u : Meter}
    (given : HeaderFee (s.prepare x (D1Access.item tr e n i)) ((tr.base n).book i).n
      (D1Wire.forked tr q ((tr.base n).state.hist.event i)))
    (count : Billed ((tr.base n).book i).n out u) :
    Fee (s.charge x (D1Access.item tr e n i) u) ((tr.base n).book i).n
      (D1Wire.forked tr q ((tr.base n).state.hist.event i)) := by
  have charge := count.limit
  rw [ok.version] at given charge
  rw [Site.charge,ok.version]
  have patch : (D1Access.item tr e n i).patch = tr.patch q := ok.raw
  rw [patch,D1Wire.patch_length tr ok.pub,new_rows tr ok.pub]
  have live : ((tr.idx q).live (tr.cmd q)).toNat ≤ 1 := by
    cases (tr.idx q).live (tr.cmd q) <;> decide
  constructor
  · intro single
    have setup := given.sequential single
    have rows := (D1Wire.sequential_dirty tr ok.pub single).1
    have same : Nat.clog 2 (tr.frame q).n ≤ Nat.clog 2 ((tr.frame q).n+2) :=
      Nat.clog_mono_right 2 (by omega)
    have inc : Nat.clog 2 ((tr.frame q).n+1) ≤ Nat.clog 2 ((tr.frame q).n+2) :=
      Nat.clog_mono_right 2 (by omega)
    omega
  intro fork
  have setup := given.merged fork
  have rows := (D1Wire.frame_cost tr ok.pub).2.1
  omega

end
end BeeKEMVariants.Dynamic.D1Access
