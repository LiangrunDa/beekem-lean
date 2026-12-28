import Scratch.BeeKEMPPT.Research.global.CipherSamples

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

variable (g : Run P bits σ)

abbrev SlotAt := Wide.Slot (g.q g.z)
abbrev Layer := Fin (g.D g.z)
abbrev Column := Fin (g.N g.z)

def one (f : g.Fixed) (i : SlotAt g) (y : Bool)
    (packet : Packet (P g.z) (g.D g.z) (g.N g.z)) : ℝ :=
  let x := g.pairAt f.1
  let label := (g.pairAt f.2.2.2.1).1
  let key := if y then (g.S.key g.z) ((P g.z).share label x.2) else f.2.2.2.2
  Indexed.value (Projection.score (g.A g.k i.val) g.z (g.D g.z) (g.N g.z) (List.ofFn f.2.1)
    (g.W.pk g.z label,g.W.pk g.z x.1,Record.Machine.write g.S g.W g.z packet,List.ofFn key))

def firstRead (f : g.Fixed) (d : g.Sample) (i : SlotAt g) (b y : Bool) : ℝ :=
  one g f i y (row (g.source d) (g.secret (pickSeed g f b)))

def lastRead (f : g.Fixed) (t : g.Sample) (u : g.Fresh)
    (j : Layer g) (v : Column g) (a : SlotAt g)
    (k : Bits (bits g.z)) (w : Bits (g.S.coins g.z).length) (b y real : Bool) : ℝ :=
  let x := g.secret (pickSeed g f b)
  let text := if real then birth (g.source t) x j else g.S.fill g.z
  let ct := (P g.z).enc (g.randomKey k) text (g.coinsAt w)
  one g f a y (plug (g.source t) (g.keys u) x (g.S.fill g.z) (j.val*g.N g.z+v.val) ct)

def item (i a : SlotAt g) (j : Layer g) (v : Column g) (e : Flags) : ℝ :=
  𝔼 f, 𝔼 d, 𝔼 t, 𝔼 u, 𝔼 k, 𝔼 w,
    firstRead g f d i e.1 e.2.1 *
      (lastRead g f t u j v a k w e.2.2.1 e.2.2.2 true -
        lastRead g f t u j v a k w e.2.2.1 e.2.2.2 false)

theorem observe_ok (p : Inputs g.S g.W m g.q r) (f : g.Fixed) (i : SlotAt g) (b : Bool)
    (packet : Packet (P g.z) (g.D g.z) (g.N g.z)) :
    Indexed.value (observe p.program g.D g.N g.A g.z g.k i.val (Public.fixedWrite f) b
      (Record.Machine.write g.S g.W g.z packet)) = one g f i b packet := by
  dsimp only [observe, Public.fixedWrite]
  erw [p.good.keys g.z f.1,p.good.keys g.z f.2.2.2.1,p.good.share]
  cases b <;> rfl

theorem value_and (a b : Bool) :
    Indexed.value (a && b) = Indexed.value a * Indexed.value b := by
  cases a <;> cases b <;> simp [Indexed.value]

def wordScore (C : Local) (S : Setup P bits) (D N : ℕ → ℕ) (A : Indexed.Family σ)
    (z : ℕ) (arg : Args) (t : Pieces) (e : Flags) (k w : Word) (real : Bool) : ℝ :=
  let msg := ask S C D N z arg t e
  Indexed.value (answer S C D N A z arg t e
    (C.encrypt (((z,if real then msg.2 else msg.1),k),w)))

theorem ask_ok (p : Inputs g.S g.W m g.q r) (f : g.Fixed) (d t : g.Sample) (u : Flat g)
    (i a : SlotAt g) (j : Layer g) (v : Column g) (e : Flags) (real : Bool) :
    let msg := ask g.S p.program g.D g.N g.z (g.k,i.val,a.val,j.val,v.val) (bundle g f d t u) e
    (if real then msg.2 else msg.1) =
      message g.S g.z (if real then birth (g.source t) (g.secret (pickSeed g f e.2.2.1)) j
        else g.S.fill g.z) := by
  cases real
  · rfl
  dsimp only [ask,bundle]
  erw [secret_ok g p f e.2.2.1,Record.Machine.text_value p g.z (g.D g.z) (g.N g.z) j _ t]
  rfl

theorem wordScore_ok (p : Inputs g.S g.W m g.q r) (f : g.Fixed) (d t : g.Sample) (u : Flat g)
    (i a : SlotAt g) (j : Layer g) (v : Column g) (e : Flags)
    (k : Bits (bits g.z)) (w : Bits (g.S.coins g.z).length) (real : Bool) :
    wordScore p.program g.S g.D g.N g.A g.z (g.k,i.val,a.val,j.val,v.val) (bundle g f d t u) e
      (List.ofFn k) (List.ofFn w) real =
    firstRead g f d i e.1 e.2.1 * lastRead g f t (Public.uniform (g.D g.z) (g.N g.z)
      (bits g.z) u) j v a k w e.2.2.1 e.2.2.2 real := by
  dsimp only [wordScore]
  erw [ask_ok g p f d t u i a j v e real,p.good.encrypt]
  dsimp only [answer,bundle]
  erw [secret_ok g p f e.1,secret_ok g p f e.2.2.1,
    Record.Machine.ok p g.D g.N g.z _ d,modify_ok p g.z (g.D g.z) (g.N g.z) _ _ _ t u,
    value_and]
  exact congrArg₂ (· * ·) (observe_ok g p f i _ _) (observe_ok g p f a _ _)

theorem gap_eq (p : Inputs g.S g.W m g.q r)
    (i a : SlotAt g) (j : Layer g) (v : Column g) (e : Flags)
    (n : ℕ) (hn : readArgs (radix g.q g.D g.N g.z) n = (g.k,i.val,a.val,j.val,v.val)) :
    (machine g.S p.program g.D g.N g.q g.L g.A e).gap g.S p.program g.z n = item g i a j v e := by
  let H := fun (t : Pieces) (k : Bits (bits g.z)) (w : Bits (g.S.coins g.z).length) ↦
    wordScore p.program g.S g.D g.N g.A g.z (readArgs (radix g.q g.D g.N g.z) n) t e
      (List.ofFn k) (List.ofFn w)
  refine (pieces_law g (fun t ↦ 𝔼 k, 𝔼 w, (H t k w true - H t k w false))).trans ?_
  refine expect_congr rfl fun f _ ↦ expect_congr rfl fun d _ ↦ expect_congr rfl fun t _ ↦ ?_
  refine Fintype.expect_equiv (Public.uniform (g.D g.z) (g.N g.z) (bits g.z)) _ _ fun u ↦ ?_
  refine expect_congr rfl fun k _ ↦ expect_congr rfl fun w _ ↦ ?_
  unfold H
  rw [hn,wordScore_ok g p,wordScore_ok g p,mul_sub]

#print axioms gap_eq

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Cipher
