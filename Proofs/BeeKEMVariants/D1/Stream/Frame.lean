module

public import Proofs.BeeKEMVariants.D1.Stream.Program
public import Proofs.BeeKEMVariants.D1.Wire.EntropyReal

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

structure Frame (Q M : ℕ) (A : Type) where
  pub : ViewState Q M
  memory : A
  held : Fin M → Held Word
  answers : ℕ → Word

variable {b n : ℕ}
variable (d : Client M Word Word Word A) (k : ℕ)
    (w : ℕ → Bool) (clock : Fin Q → Bits b)

def beginAt (Q : ℕ) (x : Fin M) : Frame Q M A :=
  ⟨Stage.Public.init x,d.init,fun _ ↦ [],fun _ ↦ []⟩

def decided (y : Frame Q M A) := y.pub.idx.event (d.move y.memory)

def old (s : ViewState Q M) (u : Fin M) (j : ℕ) :=
  if j ∈ s.idx.state.hist.inbox u then s.messages j else []

def silent (b : ℕ) : D1Wire.Entropy.Result b := ⟨[],none,none⟩

def post (C : Local) (z : ℕ) (y : Frame Q M A) (x : Block M n b) :=
  match decided d y with
  | none => silent b
  | some a => (full C z y.pub.idx.state.hist (old y.pub a.author) a x).value

def advanceWallet (y : Frame Q M A) (v : D1Wire.Entropy.Result b) (u : Fin M) :=
  if (decided d y).bind Event.row = some u then
    (Retention.last k).registerKey (y.held u) (y.pub.idx.state.hist.rank,v.own.map Prod.snd)
  else y.held u

def remember (y : Frame Q M A) (v : D1Wire.Entropy.Result b) :=
  match v.word with
  | none => y.answers
  | some a => Function.update y.answers y.pub.idx.state.hist.rank (List.ofFn a)

def disclose (y : Frame Q M A) (req : Request (Fin M)) :=
  match y.pub.idx.plan (.inr req) with
  | .expose x => y.held x
  | _ => []

def answer (q : Fin Q) (y : Frame Q M A) (req : Request (Fin M)) :=
  match y.pub.idx.plan (.inr req) with
  | .ask how j => some (if how && !w (challengeCount y.pub.idx.state.log) then
      List.ofFn (clock (Play.counter y.pub q)) else y.answers j)
  | _ => none

def advance (q : Fin Q) (y : Frame Q M A) (v : D1Wire.Entropy.Result b) :=
  match d.move y.memory with
  | .inl _ => y
  | .inr req =>
    let ans := response y.pub (.inr req) v.patch (disclose y req) (answer w clock q y req)
    Frame.mk (y.pub.next q (.inr req) v.patch) (d.react y.memory ans)
      (advanceWallet d k y v) (remember y v)

def one (C : Local) (z : ℕ) (q : Fin Q) (y : Frame Q M A) (x : Block M n b) :=
  advance d k w clock q y (post d C z y x)

def result (y : Frame Q M A) := Play.observed (y.pub,y.memory) d

end BeeKEMVariants.Dynamic.Stream
end
