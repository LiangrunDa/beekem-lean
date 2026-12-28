module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingSession
public import Proofs.BeeKEMVariants.D1.Machine.TransitBillSigned

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Fee
open Stage Feedback D1Wire

def body (route data index : Word) (ok : Bool) (old : Word) :=
  let pub := pair data index
  let fresh := entry route (pair pub [ok]) old
  pair route (pair pub fresh)

def wire (route data index : Word) (ok : Bool) (old auth : Word) :=
  pair (pair data index) (pair (body route data index ok old) auth)

def label (extra : Word) := left (left (Routing.unpack extra))
def status (extra : Word) := right (right (left (Routing.unpack extra)))
def serial (extra : Word) := right (left extra)
def frame (extra : Word) := left (left extra)
def prior (extra : Word) := right (Routing.unpack extra)
def stamp (extra : Word) := right (right extra)

theorem projected (route data index : Word) (ok : Bool) (old auth : Word) :
    let extra := wire route data index ok old auth
    label extra = route ∧ status extra = [ok] ∧ serial extra = index ∧
    frame extra = data ∧ prior extra = old ∧ stamp extra = auth := by
  simp only [wire,body,entry,label,status,serial,frame,prior,stamp,Routing.unpack,
    left_pair,right_pair,and_self]

theorem history_size (route data index : Word) (ok : Bool) (old : Word) :
    (entry route (pair (pair data index) [ok]) old).length =
    old.length + 4*route.length + 8*data.length + 4*index.length + 11 := by
  simp only [entry,size_pair,List.length_cons,List.length_nil]
  omega

theorem wire_size (route data index : Word) (ok : Bool) (old auth : Word) :
    (wire route data index ok old auth).length =
    28*data.length + 14*index.length + 12*route.length + 34 + 2*old.length + auth.length := by
  simp only [wire,body,entry,size_pair,List.length_cons,List.length_nil]
  omega

theorem request_size {M : ℕ} (u d : Fin (M+1)) (c : ℕ) :
    (requestCode (.deliver u c d)).length = 2*u.val + d.val + 2*(encNat c).length + 17 := by
  simp only [requestCode,size_pair,size_unary]
  omega

theorem receipt_size (j : ℕ) :
    (D1Port.delivered j).length = j + 9 ∧ D1Port.denied.length = 3 := by
  simp only [D1Port.delivered,D1Port.denied,D1Port.item,size_pair,unaryWord_length,List.length_nil]
  constructor <;> norm_num
  omega

variable {z M Q : ℕ} {A : Type} {p : ℕ → ℕ}
    {i : Fin (q z+1)} {req : Request (Fin (m z+1))}
    {I : Inputs S W m q r} {g : Labels} {a : Program}
    {x : Bits (s z)} {y : Bits (t z)}
    {v : Live.Wide.Select.Meter.Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A}
    {X : Side.Supply S q m z}
    {tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A)}

variable {d : Fin (m z+1)} {j : ℕ}

variable {B : ℕ → Type} {V : Side.Family P bits m r B}
    {k : ℕ} {w : ℕ → Bool} {u : Bits (r z)} {clock : Side.Clock bits q z}
    {J : Birth.Addr (q z+1) (m z+1) → Bits (bits z)}

variable {tag : Labels}

variable {n l : ℕ}

theorem observed (h : Routing.Correct I g (Program.relay tag) x y v X tr p i)
    (cmd : tr.cmd i = .inr req) :
    let extra := (Play.state tr (i.val+1)).1.2
    extra = wire (schedule true (requestCode req)) (Routing.frame tr i)
      (Routing.number S W tr i req) (accepted ((tr.idx i).plan (tr.cmd i)))
      (history S W true tr i.val) (stamp extra) := by
  dsimp only
  rw [h.observed,history_next S W true tr cmd,log,Program.relay_eq]
  simp only [stamp,right_pair]
  rw [h.wrapped req cmd]
  unfold packet
  rw [Send.raw,ack_response]
  rfl

theorem response_wire (h : Routing.Match I g (Program.relay tag) V k w u x y clock X p J) :
    let tr := Routing.witness (W:=W) g (Program.relay tag) V k u x y X p J
    tr.cmd i = .inr req →
      let extra := (Routing.sessionCall I g (Program.relay tag) V k w u x y clock X p J i req).reply.2
      extra = wire (schedule true (requestCode req)) (Routing.frame tr i)
        (Routing.number S W tr i req) (accepted ((tr.idx i).plan (tr.cmd i)))
        (history S W true tr i.val) (stamp extra) := by
  intro tr cmd
  dsimp only
  obtain ⟨_,reply,ok⟩ := h.step i req cmd
  rw [reply]
  exact observed ok cmd

def overhead (extra : Word) :=
  14*(serial extra).length + 12*(label extra).length + 34 + 2*(prior extra).length +
    (stamp extra).length

theorem overhead_size {extra route data index old auth : Word} {ok : Bool}
    (e : extra = wire route data index ok old auth) :
    extra.length = 28*(frame extra).length + overhead extra := by
  subst extra
  have ⟨p,_,s,f,o,a⟩ := projected route data index ok old auth
  rw [wire_size,overhead,p,s,f,o,a]
  omega

theorem unpacked {extra route data index old auth : Word} {ok : Bool}
    (e : extra = wire route data index ok old auth) :
    label extra = route ∧ status extra = [ok] ∧ serial extra = index ∧
    frame extra = data ∧ prior extra = old ∧ stamp extra = auth := by
  subst extra
  exact projected _ _ _ _ _ _

end Fee
end BeeKEMVariants.Dynamic.D1Transit
