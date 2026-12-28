import Scratch.BeeKEMPPT.Research.global.IndexJoint

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Family σ}

abbrev indices := encProd encUnary encUnary

structure Time (s : σ ↪ Word) (A : Family σ) : Prop where
  plan : ComputableInPolyTime
    (fun x : (ℕ × ℕ) × (ℕ × Word × Word × Word) => (A x.1.1 x.1.2).plan x.2)
    (encProd indices (encProd encUnary (encProd encBits (encProd encBits encBits))))
    (encProd s (encList encUnary))
  run : ComputableInPolyTime
    (fun x : (ℕ × ℕ) × (ℕ × σ × Word × Word × Word × Word) => (A x.1.1 x.1.2).run x.2)
    (encProd indices (encProd encUnary (encProd s
      (encProd encBits (encProd encBits (encProd encBits encBits)))))) encBool

abbrev save (s : σ ↪ Word) := encProd indices (encProd encBits s)

section Flow

variable {X : Type} {e : X ↪ Word} {z d n : X → ℕ} {idx : X → ℕ × ℕ}
    {ω x y record key v : X → Word}

theorem score_time (ht : Time s A) (hi : ComputableInPolyTime idx e indices)
    (hz : ComputableInPolyTime z e encUnary)
    (hd : ComputableInPolyTime d e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hω : ComputableInPolyTime ω e encBits) (hx : ComputableInPolyTime x e encBits)
    (hy : ComputableInPolyTime y e encBits) (hr : ComputableInPolyTime record e encBits)
    (hu : ComputableInPolyTime key e encBits) :
    ComputableInPolyTime (fun a => Projection.score (A (idx a).1 (idx a).2)
      (z a) (d a) (n a) (ω a) (x a,y a,record a,key a)) e encBool := by
  have front := Fields.left_time hr
  have t := ht.plan.comp (hi.prod (hz.prod (hω.prod (hx.prod (Fields.left_time front)))))
  have chosen := Projection.selected_time hd hn t.snd' (Fields.right_time hr)
  exact ht.run.comp (hi.prod (hz.prod
    (t.fst'.prod ((Fields.right_time front).prod (hy.prod (chosen.prod hu))))))

theorem signal_time (p : Inputs S W m q r) (ht : Time s A)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hi : ComputableInPolyTime idx e indices) (hz : ComputableInPolyTime z e encUnary)
    (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun a =>
      signal S p.program D N L (A (idx a).1 (idx a).2) (z a) (v a)) e (encProd encBool encBool) := by
  have w := take_time hv (hL.comp hz)
  have rest := Machine.skip_time hv (hL.comp hz)
  have l := p.size.pairs.comp hz
  have u := segments_time l l ((Record.Machine.hl p hD hN).comp hz) rest
  have key := p.good.time.pair.comp (hz.prod u.fst')
  have label := (p.good.time.pair.comp (hz.prod u.snd'.fst')).fst'
  have shared := p.good.time.share.comp (hz.prod (label.prod key.snd'))
  have recd := (Record.Machine.time p hD hN).comp (hz.prod (key.snd'.prod u.snd'.snd'.fst'))
  exact (score_time ht hi hz (hD.comp hz) (hN.comp hz) w label key.fst' recd shared).prod
    (score_time ht hi hz (hD.comp hz) (hN.comp hz) w label key.fst' recd u.snd'.snd'.snd')

theorem digits_time (hq : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun a => digits (n a)) e encUnary :=
  unary_add' (unary_log_two.comp (unary_add' hq (.const 2))) (.const 1)

end Flow

theorem size_time (p : Inputs S W m q r)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    ComputableInPolyTime (size S D N q L) encUnary encUnary := by
  have w := digits_time p.size.queries
  have l := p.size.pairs
  have s := unary_add' l (unary_add' l (unary_add' (Record.Machine.hl p hD hN) p.size.secret))
  exact unary_add' w (unary_add' w (unary_add' hL (unary_add' hL s)))

theorem calibrate_time (p : Inputs S W m q r) (ht : Time s A)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    Projection.Time (save s) (calibrate p D N L A) := by
  constructor
  · let e := encProd encUnary (encProd encBits (encProd encBits encBits))
    have x : ComputableInPolyTime (@id (ℕ × Word × Word × Word)) e e := id'
    have z := x.fst'
    have bound := p.size.queries.comp z
    have w := digits_time bound
    have u := segments_time w w (hL.comp z) x.snd'.fst'
    have k := unary_add' (binary_min_unary' (unary_add' bound (.const 1))
      (bitsToNat.comp u.fst')) (.const 1)
    have i := binary_min_unary' bound (bitsToNat.comp u.snd'.fst')
    have ki := k.prod i
    have t := ht.plan.comp (ki.prod (z.prod (u.snd'.snd'.fst'.prod x.snd'.snd')))
    exact (ki.prod (u.snd'.snd'.snd'.prod t.fst')).prod t.snd'
  · let tail := encProd encBits (encProd encBits (encProd encBits encBits))
    have z := ComputableInPolyTime.fst encUnary (encProd (save s) tail)
    have x := ComputableInPolyTime.snd encUnary (encProd (save s) tail)
    have st := x.fst'
    have w := signal_time p ht hD hN hL st.fst' z st.snd'.fst'
    have v := ht.run.comp (st.fst'.prod (z.prod (st.snd'.snd'.prod x.snd')))
    exact w.fst'.ite (bool_and.comp ((bool_not.comp w.snd').prod v))
      (bool_and.comp (w.snd'.prod (bool_not.comp v)))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed
