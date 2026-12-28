import Scratch.BeeKEMPPT.Research.global.CipherIndex
import Scratch.BeeKEMPPT.Research.global.CipherPlug

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Cipher

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators NNReal ENNReal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 720000

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
variable {D N L : ℕ → ℕ} {σ : Type} {s : σ ↪ Word} {A : Indexed.Family σ}

abbrev Pieces := Public.FixedWords × Word × Word × Word
abbrev pieceCode := encProd Public.fixedCode (encProd encBits (encProd encBits encBits))

def radix (q D N : ℕ → ℕ) (z : ℕ) := q z + 3 + D z + N z

def count (S : Setup P bits) (D N L : ℕ → ℕ) (z : ℕ) :=
  let l := (S.pairs z).length
  let n := tapeLength S D N z
  Public.fixedLength l (L z) (bits z) + (n+(n+D z*N z*bits z))

def pieces (S : Setup P bits) (D N L : ℕ → ℕ) (z : ℕ) (t : Word) : Pieces :=
  let l := (S.pairs z).length
  let n := tapeLength S D N z
  let a := Indexed.segments (Public.fixedLength l (L z) (bits z)) n n t
  (Public.fixedRead l (L z) a.1,a.2)

def secretWord (C : Local) (z : ℕ) (p : Public.FixedWords) (b : Bool) : Word :=
  (C.pair (z,if b then p.1 else p.2.2.1)).2

def ask (S : Setup P bits) (C : Local) (D N : ℕ → ℕ)
    (z : ℕ) (a : Args) (t : Pieces) (e : Flags) : Word × Word :=
  (message S z (S.fill z), Record.Machine.text C z (D z) (N z) (S.pairs z).length
    a.2.2.2.1 (secretWord C z t.1 e.2.2.1) t.2.2.1)

def observe (C : Local) (D N : ℕ → ℕ) (A : Indexed.Family σ)
    (z k i : ℕ) (p : Public.FixedWords) (b : Bool) (record : Word) : Bool :=
  let x := C.pair (z,p.1)
  let l := (C.pair (z,p.2.2.2.1)).1
  let key := if b then C.share (z,l,x.2) else p.2.2.2.2
  Projection.score (A k i) z (D z) (N z) p.2.1 (l,x.1,record,key)

def answer (S : Setup P bits) (C : Local) (D N : ℕ → ℕ) (A : Indexed.Family σ)
    (z : ℕ) (a : Args) (t : Pieces) (e : Flags) (ct : Word) : Bool :=
  let first := Record.Machine.run S C D N (z,secretWord C z t.1 e.1,t.2.1)
  let second := modify C z (D z) (N z) (S.pairs z).length (S.coins z).length (bits z)
    (a.2.2.2.1 * N z + a.2.2.2.2) (secretWord C z t.1 e.2.2.1) (message S z (S.fill z))
      t.2.2.1 t.2.2.2 ct
  observe C D N A z a.1 a.2.1 t.1 e.2.1 first &&
    observe C D N A z a.1 a.2.2.1 t.1 e.2.2.2 second

def machine (S : Setup P bits) (C : Local) (D N q L : ℕ → ℕ) (A : Indexed.Family σ)
    (e : Flags) : Single where
  width := count S D N L
  ask x := ask S C D N x.1.1 (readArgs (radix q D N x.1.1) x.1.2)
    (pieces S D N L x.1.1 x.2) e
  answer x := answer S C D N A x.1.1 (readArgs (radix q D N x.1.1) x.1.2)
    (pieces S D N L x.1.1 x.2.1) e x.2.2

theorem radix_time (p : Inputs S W m q r)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (radix q D N) encUnary encUnary :=
  unary_add' (unary_add' (unary_add' p.size.queries (.const 3)) hD) hN

theorem fixed_time (p : Inputs S W m q r) (hL : ComputableInPolyTime L encUnary encUnary) :
    ComputableInPolyTime (fun z ↦ Public.fixedLength (S.pairs z).length (L z) (bits z))
      encUnary encUnary :=
  let l := p.size.pairs
  unary_add' l (unary_add' hL (unary_add' l (unary_add' l p.size.secret)))

theorem count_time (p : Inputs S W m q r)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    ComputableInPolyTime (count S D N L) encUnary encUnary :=
  let n := Record.Machine.hl p hD hN
  unary_add' (fixed_time p hL) (unary_add' n (unary_add' n
    (unary_mul' (unary_mul' hD hN) p.size.secret)))

section Step
variable {X : Type} {c : X ↪ Word} {z k i : X → ℕ} {t : X → Word}
    {v : X → Public.FixedWords}

theorem pieces_time (p : Inputs S W m q r)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hz : ComputableInPolyTime z c encUnary) (ht : ComputableInPolyTime t c encBits) :
    ComputableInPolyTime (fun x ↦ pieces S D N L (z x) (t x)) c pieceCode := by
  have n := (Record.Machine.hl p hD hN).comp hz
  have a := Indexed.segments_time ((fixed_time p hL).comp hz) n n ht
  exact (Public.fixedRead_time (p.size.pairs.comp hz) (hL.comp hz) a.fst').prod a.snd'

theorem secret_time (p : Inputs S W m q r) (b : Bool)
    (hz : ComputableInPolyTime z c encUnary) (hv : ComputableInPolyTime v c Public.fixedCode) :
    ComputableInPolyTime (fun x ↦ secretWord p.program (z x) (v x) b) c encBits :=
  (p.good.time.pair.comp (hz.prod ((ComputableInPolyTime.const (encOut := encBool) b).ite
    hv.fst' hv.snd'.snd'.fst'))).snd'

theorem observe_time (p : Inputs S W m q r) (ht : Indexed.Time s A) (b : Bool)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hz : ComputableInPolyTime z c encUnary) (hk : ComputableInPolyTime k c encUnary)
    (hi : ComputableInPolyTime i c encUnary) (hv : ComputableInPolyTime v c Public.fixedCode)
    (hr : ComputableInPolyTime t c encBits) :
    ComputableInPolyTime (fun x ↦ observe p.program D N A (z x) (k x) (i x) (v x) b (t x))
      c encBool := by
  have root := p.good.time.pair.comp (hz.prod hv.fst')
  have label := (p.good.time.pair.comp (hz.prod hv.snd'.snd'.snd'.fst')).fst'
  have share := p.good.time.share.comp (hz.prod (label.prod root.snd'))
  exact Indexed.score_time ht (hk.prod hi) hz (hD.comp hz) (hN.comp hz) hv.snd'.fst'
    label root.fst' hr ((ComputableInPolyTime.const (encOut := encBool) b).ite share hv.snd'.snd'.snd'.snd')

end Step

theorem machine_fast (p : Inputs S W m q r) (ht : Indexed.Time s A)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) (e : Flags) :
    (machine S p.program D N q L A e).Fast := by
  refine ⟨count_time p hD hN hL,?_,?_⟩
  · let c := encProd Indexed.indices encBits
    have inp : ComputableInPolyTime (@id ((ℕ × ℕ) × Word)) c c := id'
    have z := inp.fst'.fst'
    have a := readArgs_time ((radix_time p hD hN).comp z) inp.fst'.snd'
    have t := pieces_time p hD hN hL z inp.snd'
    exact ((PPT.Frontier.pad_time p.size p.good).comp z).prod
      (Record.Machine.text_time p.good.time z (hD.comp z) (hN.comp z) (p.size.pairs.comp z)
        a.snd'.snd'.snd'.fst' (secret_time p e.2.2.1 z t.fst') t.snd'.snd'.fst')
  · let c := encProd Indexed.indices (encProd encBits encBits)
    have inp : ComputableInPolyTime (@id ((ℕ × ℕ) × Word × Word)) c c := id'
    have z := inp.fst'.fst'
    have a := readArgs_time ((radix_time p hD hN).comp z) inp.fst'.snd'
    have t := pieces_time p hD hN hL z inp.snd'.fst'
    have x := secret_time p e.1 z t.fst'
    have first := (Record.Machine.time p hD hN).comp (z.prod (x.prod t.snd'.fst'))
    have addr := unary_add' (unary_mul' a.snd'.snd'.snd'.fst' (hN.comp z)) a.snd'.snd'.snd'.snd'
    have second := modify_time p.good.time z (hD.comp z) (hN.comp z) (p.size.pairs.comp z)
      (p.size.coins.comp z) (p.size.secret.comp z) addr (secret_time p e.2.2.1 z t.fst')
      ((PPT.Frontier.pad_time p.size p.good).comp z) t.snd'.snd'.fst' t.snd'.snd'.snd' inp.snd'.snd'
    exact bool_and' (observe_time p ht e.2.1 hD hN z a.fst' a.snd'.fst' t.fst' first)
      (observe_time p ht e.2.2.2 hD hN z a.fst' a.snd'.snd'.fst' t.fst' second)

#print axioms machine_fast

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Cipher
