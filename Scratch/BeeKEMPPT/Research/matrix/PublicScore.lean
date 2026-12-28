import Scratch.BeeKEMPPT.Research.matrix.PublicIndex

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

variable (g : Run P bits σ) (h : Inputs g.S g.W m q r) (y b : Bool)

def scene (a : g.PairSeed) (p : g.Fixed) (t : g.Sample) (u : Extra g)
    (d : g.PairSeed) (k : Bits (bits g.z)) : g.Scene :=
  ⟨p,(g.unpack t).1,(g.unpack t).2.1,(g.unpack t).2.2,expanded g u,a,d,k⟩

def leaf (s : g.Scene) (i : Wide.Slot (g.q g.z)) (j : Fin (g.D g.z))
    (v : Fin (g.N g.z)) (e : Bool) :=
  s.out j v i false (if b then g.actualKey s.p else g.idealKey s.p) e y

def delta (s : g.Scene) (i : Wide.Slot (g.q g.z)) (j : Fin (g.D g.z))
    (v : Fin (g.N g.z)) :=
  leaf g y b s i j v true - leaf g y b s i j v false

theorem combine (s : g.Scene) (i : Wide.Slot (g.q g.z)) (j : Fin (g.D g.z))
    (v : Fin (g.N g.z)) :
    s.atSlot j v i false =
      (delta g true true s i j v - delta g false true s i j v) -
      (delta g true false s i j v - delta g false false s i j v) := by
  simp only [Run.Scene.atSlot,corner,delta,leaf,↓reduceIte,Bool.false_eq_true]
  ring

section
variable (a : g.PairSeed) (p : g.Fixed) (t : g.Sample) (u : Extra g)
    (i : Wide.Slot (g.q g.z)) (j : Fin (g.D g.z)) (v : Fin (g.N g.z))

theorem score_value (d : g.PairSeed) (k : Bits (bits g.z)) (e : Bool) :
    let s := scene g a p t u d k
    let key := if e then s.real else s.fair
    let w := pair (pair (g.W.pk g.z s.pk) (g.W.pk g.z s.fk)) (List.ofFn (g.S.key g.z key))
    Tally.point (score g.S h.program g.D g.N g.A y b g.z g.k i.val j.val v.val w
      (fixedWrite p) (List.ofFn t) (List.ofFn u)) = leaf g y b s i j v e := by
  intro s key w
  have msg : h.program.pair (g.z,if y then List.ofFn p.1 else List.ofFn p.2.2.1) =
      (g.W.pk g.z (g.pairAt (if y then p.1 else p.2.2.1)).1,
        message g.S g.z (g.secret (if y then p.1 else p.2.2.1))) := by
    cases y
    · exact h.good.keys _ _
    exact h.good.keys _ _
  have recd : (frameFor g.S h.program g.D g.N y g.z j.val v.val w (fixedWrite p)
      (List.ofFn t) (List.ofFn u)).pack h.program =
      Record.Machine.write g.S g.W g.z (supplied (prepare g t j v s.pk s.fk)
        (g.keys (expanded g u)) (g.secret (if y then p.1 else p.2.2.1)) (g.S.fill g.z) j v
        (g.proxy (g.unpack t).1 s.pk) key) := by
    simp only [frameFor,fixedWrite,w,Fields.left_pair,Fields.right_pair,msg]
    exact pack_value g h t u j v s.pk s.fk (g.secret (if y then p.1 else p.2.2.1)) key
  rw [score,recd]
  simp only [fixedWrite,h.good.keys g.z,h.good.share g.z]
  rfl

theorem gap_value :
    pointGap g h.program y b a p t u g.k i.val j.val v.val =
      𝔼 d, 𝔼 k, delta g y b (scene g a p t u d k) i j v := by
  unfold pointGap reduced ConditionalHKR.gap
  rw [retry, retry _ (fun j ↦ Lottery.Retry.mean fun k ↦ Tally.point
    (ConditionalHKR.trial g.S g.W _ g.z (rank _ a) [] false j k)), ← expect_sub_distrib]
  refine expect_congr rfl fun d _ ↦ ?_
  rw [retry,retry,← expect_sub_distrib]
  refine expect_congr rfl fun k _ ↦ ?_
  rw [delta,← score_value g h y b a p t u i j v d k true,
    ← score_value g h y b a p t u i j v d k false]
  simp only [ConditionalHKR.trial,Copies.pairAt,ConditionalHKR.tape,Equiv.symm_apply_apply,
    Bool.false_eq_true,↓reduceIte,Run.Scene.fair,Run.randomKey,Equiv.apply_symm_apply]
  rfl

end

#print axioms gap_value

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public
