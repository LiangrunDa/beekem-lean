import Scratch.BeeKEMPPT.Research.matrix.PublicLegal

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open Lottery.AddressSampler (rank)
open scoped BigOperators NNReal Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Indexed.Family σ}

def frameFor (S : Setup P bits) (C : Local) (D N : ℕ → ℕ) (y : Bool)
    (z j v : ℕ) (w : Word) (h : FixedWords) (t u : Word) : Frame :=
  ⟨z,D z,N z,(S.pairs z).length,(S.coins z).length,bits z,j,v,
   message S z (S.fill z),Fields.left (Fields.left w),Fields.right (Fields.left w),
   Fields.right w,(C.pair (z,if y then h.1 else h.2.2.1)).2,t,u⟩

def score (S : Setup P bits) (C : Local) (D N : ℕ → ℕ) (A : Indexed.Family σ)
    (y b : Bool) (z k i j v : ℕ) (w : Word) (h : FixedWords) (t u : Word) : Bool :=
  let root := C.pair (z,h.1)
  let label := (C.pair (z,h.2.2.2.1)).1
  let key := if b then C.share (z,label,root.2) else h.2.2.2.2
  let recd := (frameFor S C D N y z j v w h t u).pack C
  Projection.score (A k i) z (D z) (N z) h.2.1 (label,root.1,recd,key)

def pick (M : ℕ) (w : Word) : ℕ × ℕ :=
  (Indexed.window M (w.take (Indexed.digits M)),Indexed.slot M (w.drop (Indexed.digits M)))

abbrev block (M : ℕ) := Indexed.digits M + Indexed.digits M

abbrev width (S : Setup P bits) (D N q L : ℕ → ℕ) (z : ℕ) :=
  fixedLength (S.pairs z).length (L z) (bits z) +
    (tapeLength S D N z + (D z * N z * bits z + (block (q z) + block (D z + N z))))

def read (S : Setup P bits) (C : Local) (D N q L : ℕ → ℕ) (A : Indexed.Family σ)
    (y b : Bool) : PPT.Reader := fun x ↦
  let z := x.1.1
  let l := (S.pairs z).length
  let data := Indexed.segments (fixedLength l (L z) (bits z)) (tapeLength S D N z)
    (D z * N z * bits z) x.2
  let w := data.2.2.2
  let a := pick (q z) (w.take (block (q z)))
  let r := pick (D z + N z) (w.drop (block (q z)))
  score S C D N A y b z a.1 a.2 (r.1 - 1) r.2 x.1.2
    (fixedRead l (L z) data.1) data.2.1 data.2.2.1

variable (p : Inputs S W m q r) (ht : Indexed.Time s A)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)

section
variable {X : Type} {e : X ↪ Word}

theorem fixedLength_time {l a b : X → ℕ} (hl : ComputableInPolyTime l e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun x ↦ fixedLength (l x) (a x) (b x)) e encUnary :=
  unary_add' hl (unary_add' ha (unary_add' hl (unary_add' hl hb)))

theorem block_time {n : X → ℕ} (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x ↦ block (n x)) e encUnary :=
  unary_add' (Indexed.digits_time hn) (Indexed.digits_time hn)

theorem pick_time {n : X → ℕ} {w : X → Word}
    (hn : ComputableInPolyTime n e encUnary) (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x ↦ pick (n x) (w x)) e Indexed.indices := by
  have digs := Indexed.digits_time hn
  have k := unary_add' (binary_min_unary' (unary_add' hn (.const 1))
    (bitsToNat.comp (take_time hw digs))) (.const 1)
  have i := binary_min_unary' hn (bitsToNat.comp (Product.Machine.skip_time hw digs))
  exact k.prod i

end

include p hD hN hL in
theorem width_time : ComputableInPolyTime (width S D N q L) encUnary encUnary :=
  unary_add' (fixedLength_time p.size.pairs hL p.size.secret)
    (unary_add' (Record.Machine.hl p hD hN)
      (unary_add' (unary_mul' (unary_mul' hD hN) p.size.secret)
        (unary_add' (block_time p.size.queries) (block_time (unary_add' hD hN)))))

include p ht hD hN hL in
theorem read_time (y b : Bool) : ConditionalHKR.Fast (read S p.program D N q L A y b) := by
  let e := encProd (encProd encUnary encBits) encBits
  have inp : ComputableInPolyTime (@id ((ℕ × Word) × Word)) e e := id'
  have z := inp.fst'.fst'
  have w := inp.fst'.snd'
  have l := p.size.pairs.comp z
  have d := hD.comp z
  have n := hN.comp z
  have u := p.size.secret.comp z
  have h := hL.comp z
  have c := p.size.queries.comp z
  have data := Indexed.segments_time (fixedLength_time l h u) ((Record.Machine.hl p hD hN).comp z)
    (unary_mul' (unary_mul' d n) u) inp.snd'
  have fixed := fixedRead_time l h data.fst'
  have ind := data.snd'.snd'.snd'
  have ij := pick_time c (take_time ind (block_time c))
  have jv := pick_time (unary_add' d n) (Product.Machine.skip_time ind (block_time c))
  have root := p.good.time.pair.comp (z.prod fixed.fst')
  have label := (p.good.time.pair.comp (z.prod fixed.snd'.snd'.snd'.fst')).fst'
  have shared := p.good.time.share.comp (z.prod (label.prod root.snd'))
  have choose {b : Bool} {u v : (ℕ × Word) × Word → Word}
      (hu : ComputableInPolyTime u e encBits) (hv : ComputableInPolyTime v e encBits) :
      ComputableInPolyTime (fun x ↦ if b then u x else v x) e encBits := by
    cases b
    · exact hv
    exact hu
  have key := choose (b := b) shared fixed.snd'.snd'.snd'.snd'
  have source := choose (b := y) fixed.fst' fixed.snd'.snd'.fst'
  have msg := (p.good.time.pair.comp (z.prod source)).snd'
  let model := fun x : (ℕ × Word) × Word ↦
    let z := x.1.1
    let l := (S.pairs z).length
    let data := Indexed.segments (fixedLength l (L z) (bits z)) (tapeLength S D N z)
      (D z * N z * bits z) x.2
    let a := pick (D z + N z) (data.2.2.2.drop (block (q z)))
    frameFor S p.program D N y z (a.1 - 1) a.2 x.1.2
      (fixedRead l (L z) data.1) data.2.1 data.2.2.1
  have hf : Frame.Fast e model := ⟨z,d,n,l,p.size.coins.comp z,u,unary_sub' jv.fst' (.const 1),
    jv.snd',(pad_time p.size p.good).comp z,Fields.left_time (Fields.left_time w),
    Fields.right_time (Fields.left_time w),Fields.right_time w,msg,data.snd'.fst',
    data.snd'.snd'.fst'⟩
  exact Indexed.score_time ht ij z d n fixed.snd'.fst' label root.fst'
    (hf.pack_time p.good.time) key

#print axioms read_time

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public
