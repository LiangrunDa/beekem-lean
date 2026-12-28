import Scratch.BeeKEMPPT.HiddenLabel

noncomputable section
namespace JointRows.Bee.CrossView

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)

abbrev Key := W × W
abbrev Detail := Key × Key × Key × W

def rows4 (z : ℕ) : PMF Detail :=
  ProbComp.eval do
    let a ← gen p z
    let f ← gen p z
    let m ← gen p z
    let u ← BitString.sampleList (S.coins z).length
    let k := p.program.share (z, f.1, a.2)
    return (a,f,m,p.program.encrypt (((z,m.2),k),u))

def front (z : ℕ) (af : W) (m : Key) : W :=
  pair (p.program.share (z,left af,m.2)) (p.program.share (z,right af,m.2))

def back (z : ℕ) (a f : Key) (m : W) : W :=
  pair (p.program.share (z,m,a.2)) (p.program.share (z,m,f.2))

theorem opposite (z : ℕ) {a f m : Key} (ha : a ∈ (ProbComp.eval (gen p z)).support)
    (hf : f ∈ (ProbComp.eval (gen p z)).support) (hm : m ∈ (ProbComp.eval (gen p z)).support) :
    front p z (pair a.1 f.1) m = back p z a f m.1 := by
  simp only [front,back,left_pair,right_pair,Hidden.swap_key p z hm ha,Hidden.swap_key p z hm hf]

def visible (z : ℕ) (x : Detail) : W :=
  let af := pair x.1.1 x.2.1.1
  let m := x.2.2.1
  pair m.1 (pair af (pair (front p z af m) x.2.2.2))

def reveal : Sample := fun b v ↦ do
  let q ← gen p v.1
  let u ← BitString.sampleList (bits v.1)
  let key := if b then p.program.share (v.1,left v.2,q.2) else u
  return pair (pair q.1 key) (front p v.1 (left (right v.2)) q)

theorem ready4 : Ready (reveal p) := by
  have hg := p.good.time.pair
  have hq := p.good.time.share
  have hp := p.size.pairs
  have hn := p.size.secret
  intro b
  cases b <;> realize_ppt [reveal,gen,front]

variable (d : Reader) (b : Bool)

def first4 (z : ℕ) (x : W) : ProbComp Bool := do
  let m ← gen p z
  let u ← BitString.sampleList (S.coins z).length
  let c := p.program.encrypt (((z,m.2),right x),u)
  trial (reveal p) d b (z,pair m.1 (pair (left x) (pair (front p z (left x) m) c)))

def stage4 (z : ℕ) : Stage W where
  choose _ := do
    let a ← gen p z
    let f ← gen p z
    let m ← gen p z
    let pad ← gen p z
    let af := pair a.1 f.1
    return (⟨pad.2,m.2⟩, pair m.1 (pair af (front p z af m)))
  guess x c := trial (reveal p) d b
    (z,pair (left x) (pair (left (right x)) (pair (right (right x)) c)))

def last4 (z : ℕ) (x : W) : ProbComp Bool := do
  let a ← gen p z
  let f ← gen p z
  let pad ← gen p z
  let c ← drawCipher S p.program z pad.2
  let q := left (left x)
  let m := right (left x)
  d ((z,pair m (pair (pair a.1 f.1) (pair (back p z a f m) c))),
     pair (pair q (right x)) (back p z a f q))

variable (hd : Fast d)
include hd

theorem first_fast : IsPPT encBool (first4 p d b) := by
  have hg := p.good.time.pair
  have hs := p.good.time.share
  have he := p.good.time.encrypt
  have hp := p.size.pairs
  have hc := p.size.coins
  have hl := ready4 p b
  unfold Fast at hd
  realize_ppt [first4,gen,trial,front]

theorem stage_fast :
    TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool encBits (stage4 p d b) := by
  have hg := p.good.time.pair
  have hs := p.good.time.share
  have hp := p.size.pairs
  have hl := ready4 p b
  unfold Fast at hd
  constructor
  · realize_ppt [stage4,gen,front]
  · realize_ppt [stage4,trial]

theorem last_fast : IsPPT encBool (last4 p d) := by
  have hg := p.good.time.pair
  have hs := p.good.time.share
  have hp := p.size.pairs
  have he := draw_cipher_time p.size.secret p.size.coins p.good.time
  unfold Fast at hd
  realize_ppt [last4,gen,back]

omit hd

theorem proper (z : ℕ) : Legal (valid S z) (stage4 p d b z) := by
  intro x hx
  simp only [stage4, gen, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    ← toss_eq, toss, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
  obtain ⟨_,_,_,_,t,_,u,_,rfl⟩ := hx
  simp only [p.good.keys z, valid_message, Bool.and_self]

end JointRows.Bee.CrossView
