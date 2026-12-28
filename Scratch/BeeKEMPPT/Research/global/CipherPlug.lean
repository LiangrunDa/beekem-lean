import Scratch.BeeKEMPPT.Research.fresh_probability.TrialPairSupport
import Scratch.BeeKEMPPT.Research.matrix.PublicTape

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Cipher

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators NNReal ENNReal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 720000

open Record.Machine (address text fresh old draw cell address_time old_time fresh_time
  draw_time cell_time Tape write coin_value address_value cell_value old_value fresh_value)
open Record.Machine (source)

def modifyCell (C : Local) (z D N l c b n j i : ℕ) (x pad t u ct : Word) : Word :=
  let a := address C z N l i t
  let off := j*N+a
  if off = n then ct else
  if off < n then C.encrypt (((z,pad),Public.keyRead N b j a u),draw D N l c j a t)
  else cell C z D N l c j i x t

def modify (C : Local) (z D N l c b n : ℕ) (x pad t u ct : Word) : Word :=
  let prev := tab N fun i ↦
    let a := old C z N l i t
    pair a.1 a.2
  let keys := tab D fun j ↦ (Record.Machine.fresh C z D N l j t).1
  let rows := tab D fun j ↦ tab N fun i ↦ modifyCell C z D N l c b n j i x pad t u ct
  pair (pair prev keys) rows

section Program
variable {A : Type} {e : A ↪ Word} {C : Local}
  {z D N l c b n j i : A → ℕ} {x pad t u ct : A → Word}

theorem modifyCell_time (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hD : ComputableInPolyTime D e encUnary) (hN : ComputableInPolyTime N e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hc : ComputableInPolyTime c e encUnary)
    (hb : ComputableInPolyTime b e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hj : ComputableInPolyTime j e encUnary) (hi : ComputableInPolyTime i e encUnary)
    (hx : ComputableInPolyTime x e encBits) (hp : ComputableInPolyTime pad e encBits)
    (htape : ComputableInPolyTime t e encBits) (hu : ComputableInPolyTime u e encBits)
    (hct : ComputableInPolyTime ct e encBits) :
    ComputableInPolyTime (fun y ↦ modifyCell C (z y) (D y) (N y) (l y) (c y) (b y)
      (n y) (j y) (i y) (x y) (pad y) (t y) (u y) (ct y)) e encBits := by
  have ha := address_time ht hz hN hl hi htape
  have off := unary_add' (unary_mul' hj hN) ha
  have key := Public.keyRead_time hN hb hj ha hu
  have coins := draw_time hD hN hl hc hj ha htape
  have enc := ht.encrypt.comp (((hz.prod hp).prod key).prod coins)
  exact (off.decide_eq' hn).ite_decide hct
    ((unary_lt' off hn).ite_decide enc (cell_time ht hz hD hN hl hc hj hi hx htape))

theorem modify_time (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hD : ComputableInPolyTime D e encUnary) (hN : ComputableInPolyTime N e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hc : ComputableInPolyTime c e encUnary)
    (hb : ComputableInPolyTime b e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hx : ComputableInPolyTime x e encBits) (hp : ComputableInPolyTime pad e encBits)
    (htape : ComputableInPolyTime t e encBits) (hu : ComputableInPolyTime u e encBits)
    (hct : ComputableInPolyTime ct e encBits) :
    ComputableInPolyTime (fun y ↦ modify C (z y) (D y) (N y) (l y) (c y) (b y)
      (n y) (x y) (pad y) (t y) (u y) (ct y)) e encBits := by
  have a := ComputableInPolyTime.fst e encUnary
  have k := ComputableInPolyTime.snd e encUnary
  have prev := old_time ht (hz.comp a) (hN.comp a) (hl.comp a) k (htape.comp a)
  have keys := fresh_time ht (hz.comp a) (hD.comp a) (hN.comp a) (hl.comp a) k (htape.comp a)
  have aj := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have i := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have y := a.comp aj
  have one := modifyCell_time ht (hz.comp y) (hD.comp y) (hN.comp y) (hl.comp y) (hc.comp y)
    (hb.comp y) (hn.comp y) (k.comp aj) i (hx.comp y) (hp.comp y)
    (htape.comp y) (hu.comp y) (hct.comp y)
  let f := fun a j i ↦ modifyCell C (z a) (D a) (N a) (l a) (c a) (b a) (n a)
    j i (x a) (pad a) (t a) (u a) (ct a)
  have rows := tab_time (f := fun u : A × ℕ ↦ f u.1 u.2) (hN.comp a) one
  let g := fun a i ↦ old C (z a) (N a) (l a) i (t a)
  exact pair_time (pair_time
    (tab_time (f := fun a i ↦ pair (g a i).1 (g a i).2) hN (pair_time prev.fst' prev.snd'))
    (tab_time (f := fun a j ↦ (Record.Machine.fresh C (z a) (D a) (N a) (l a) j (t a)).1) hD keys.fst'))
    (tab_time (f := fun a j ↦ tab (N a) (f a j)) hD rows)

end Program

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

theorem modifyCell_ok (p : Inputs S W m q r) (z D N n : ℕ) (j : Fin D) (i : Fin N)
    (x pad : (P z).SK) (t : Record.Machine.Tape S z D N) (u : Bits (D*N*bits z)) (ct : (P z).CT) :
    modifyCell p.program z D N (S.pairs z).length (S.coins z).length (bits z) n j.val i.val
      (message S z x) (message S z pad) (List.ofFn t) (List.ofFn u) (W.ct z ct) =
      W.ct z ((plug (Record.Machine.source S z D N t)
        (fun a v ↦ (S.key z).symm (Public.uniform D N (bits z) u a v)) x pad n ct).cells j i) := by
  dsimp only [modifyCell,plug,update]
  rw [address_value p z D N i t, ← show number (Record.Machine.source S z D N t) j i =
    j.val*N+(Record.first (Record.pubs (Record.Machine.source S z D N t).old) i).val from rfl]
  by_cases e : number (Record.Machine.source S z D N t) j i = n
  · rw [ite_eq_left e,ite_eq_left e]
  rw [ite_eq_right e, ite_eq_right e]
  split
  · rename_i h
    rw [Public.keyRead_uniform, Record.Machine.draw_value, p.good.encrypt, coin_value S z D N j i t]
    simp only [h,true_or, ite_true]
  · rename_i h
    rw [cell_value p z D N j i x t]
    simp only [h,Bool.false_eq_true,and_false,or_false,ite_false]
    rfl

theorem modify_ok (p : Inputs S W m q r) (z D N n : ℕ)
    (x pad : (P z).SK) (t : Record.Machine.Tape S z D N) (u : Bits (D*N*bits z)) (ct : (P z).CT) :
    modify p.program z D N (S.pairs z).length (S.coins z).length (bits z) n
      (message S z x) (message S z pad) (List.ofFn t) (List.ofFn u) (W.ct z ct) =
      Record.Machine.write S W z (plug (Record.Machine.source S z D N t)
        (fun a v ↦ (S.key z).symm (Public.uniform D N (bits z) u a v)) x pad n ct) := by
  dsimp only [modify, Record.Machine.write, publicCode, cipherCode]
  refine congrArg₂ pair (congrArg₂ pair (tab_eq fun i ↦ ?_) (tab_eq fun j ↦ ?_))
    (tab_eq fun j ↦ tab_eq fun i ↦ modifyCell_ok p z D N n j i x pad t u ct)
  · rw [old_value p z D N i t]
    rfl
  · exact congrArg Prod.fst (fresh_value p z D N j t)

#print axioms modify_ok
#print axioms modify_time

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Cipher
