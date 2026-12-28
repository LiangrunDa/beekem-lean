import Scratch.BeeKEMPPT.Research.matrix.RecordLayout
import Scratch.BeeKEMPPT.Research.matrix.RecordCell

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine

open IdealSecret PPT PPT.Frontier Fields Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

def words (C : Local) (z D N l c : ℕ) (x t : Word) : Word :=
  let prev := tab N fun i ↦
    let a := old C z N l i t
    pair a.1 a.2
  let keys := tab D fun j ↦ (fresh C z D N l j t).1
  let rows := tab D fun j ↦ tab N fun i ↦ cell C z D N l c j i x t
  pair (pair prev keys) rows

theorem words_time {A : Type} {e : A ↪ Word} {C : Local}
    {z D N l c : A → ℕ} {x t : A → Word}
    (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hD : ComputableInPolyTime D e encUnary) (hN : ComputableInPolyTime N e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hc : ComputableInPolyTime c e encUnary)
    (hx : ComputableInPolyTime x e encBits) (htape : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun a ↦ words C (z a) (D a) (N a) (l a) (c a) (x a) (t a))
      e encBits := by
  have a := ComputableInPolyTime.fst e encUnary
  have k := ComputableInPolyTime.snd e encUnary
  have prev := old_time ht (hz.comp a) (hN.comp a) (hl.comp a) k (htape.comp a)
  have keys := fresh_time ht (hz.comp a) (hD.comp a) (hN.comp a) (hl.comp a) k (htape.comp a)
  have aj := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have i := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have b := a.comp aj
  have one := cell_time ht (hz.comp b) (hD.comp b) (hN.comp b) (hl.comp b) (hc.comp b)
    (k.comp aj) i (hx.comp b) (htape.comp b)
  let f := fun a j i ↦ cell C (z a) (D a) (N a) (l a) (c a) j i (x a) (t a)
  have rows := tab_time (f := fun u : A × ℕ ↦ f u.1 u.2) (hN.comp a) one
  let g := fun a i ↦ old C (z a) (N a) (l a) i (t a)
  exact pair_time (pair_time
    (tab_time (f := fun a i ↦ pair (g a i).1 (g a i).2) hN (pair_time prev.fst' prev.snd'))
    (tab_time (f := fun a j ↦ (fresh C (z a) (D a) (N a) (l a) j (t a)).1) hD keys.fst'))
    (tab_time (f := fun a j ↦ tab (N a) (f a j)) hD rows)

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

theorem words_value (p : Inputs S W m q r) (z D N : ℕ) (x : (P z).SK)
    (t : Tape S z D N) :
    words p.program z D N (S.pairs z).length (S.coins z).length
      (message S z x) (List.ofFn t) = write S W z (row (source S z D N t) x) := by
  dsimp only [words, write, publicCode, cipherCode]
  refine congrArg₂ pair (congrArg₂ pair (tab_eq fun i ↦ ?_) (tab_eq fun j ↦ ?_))
    (tab_eq fun j ↦ tab_eq fun i ↦ cell_value p z D N j i x t)
  · rw [old_value p z D N i t]
    rfl
  · exact congrArg Prod.fst (fresh_value p z D N j t)

abbrev tapeLength (S : Setup P bits) (D N : ℕ → ℕ) (z : ℕ) :=
  length (D z) (N z) (S.pairs z).length (S.coins z).length

def run (S : Setup P bits) (C : Local) (D N : ℕ → ℕ) (a : ℕ × Word × Word) : Word :=
  words C a.1 (D a.1) (N a.1) (S.pairs a.1).length (S.coins a.1).length a.2.1 a.2.2

variable {D N : ℕ → ℕ}

theorem hl (p : Inputs S W m q r) (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (tapeLength S D N) encUnary encUnary :=
  length_time hD hN p.size.pairs p.size.coins

theorem time (p : Inputs S W m q r) (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (run S p.program D N) (encProd encUnary (encProd encBits encBits))
      encBits := by
  have z := ComputableInPolyTime.fst encUnary (encProd encBits encBits)
  have v := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  exact words_time p.good.time z (hD.comp z) (hN.comp z) (p.size.pairs.comp z)
    (p.size.coins.comp z) v.fst' v.snd'

theorem ok (p : Inputs S W m q r) (D N : ℕ → ℕ) (z : ℕ) (x : (P z).SK)
    (t : Bits (tapeLength S D N z)) :
    run S p.program D N (z, message S z x, List.ofFn t) =
      write S W z (row (source S z (D z) (N z) t) x) :=
  words_value p z (D z) (N z) x t

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine
