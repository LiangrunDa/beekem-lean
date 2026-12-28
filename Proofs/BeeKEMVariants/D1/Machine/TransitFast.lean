module

public import Proofs.BeeKEMVariants.D1.Machine.Transit

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

variable {X : Type} {e : X ↪ Word} {req ans pub : X → Word} {n : X → ℕ}
    (visible : Bool) {f g : Side.Feed}

theorem schedule_time (h : ComputableInPolyTime req e encBits) :
    ComputableInPolyTime (fun x ↦ schedule visible (req x)) e encBits := by
  cases visible
  · exact .const _
  exact ((Inspect.qTag_time h).decide_eq' (.const 7)).ite_decide
    (pair_time (left_time (right_time h)) (right_time (right_time (right_time h)))) (.const [])

theorem ack_time (h : ComputableInPolyTime ans e encBits) :
    ComputableInPolyTime (fun x ↦ ack visible (ans x)) e encBits := by
  cases visible
  · exact .const _
  have one : ComputableInPolyTime (fun x : Bool ↦ [x]) encBool encBits := of_finite _
  exact one.comp ((Inspect.qTag_time h).decide_eq' (.const 4))

private theorem drop_time (hu : ComputableInPolyTime req e encBits)
    (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x ↦ (req x).drop (n x)) e encBits :=
  (bits_encList_polyTime encBool).2.comp
    ((dropUnary (encA := encBool) (encL := encList encBool)).comp
      (((bits_encList_polyTime encBool).1.comp hu).prod hn))

theorem cascade_time (hs : ComputableInPolyTime s encUnary encUnary)
    (hf : f.Time) (hg : g.Time) : (cascade visible s f g).Time := by
  constructor
  · have boot := ComputableInPolyTime.id' (encIn := encProd encUnary encBits)
    have sz := hs.comp boot.fst'
    have one := hf.start.comp (boot.fst'.prod (take_time boot.snd' sz))
    have two := hg.start.comp (boot.fst'.prod (drop_time boot.snd' sz))
    exact (pair_time one.fst' two.fst').prod (pair_time one.snd' two.snd')
  have step := ComputableInPolyTime.id' (encIn := encProd encBits (encProd encBits encBits))
  have one := hf.tick.comp ((left_time step.fst').prod step.snd')
  have traffic := schedule_time visible step.snd'.fst'
  have sent := pair_time one.snd' (ack_time visible step.snd'.snd')
  have two := hg.tick.comp ((right_time step.fst').prod (traffic.prod sent))
  exact (pair_time one.fst' two.fst').prod (pair_time one.snd' two.snd')

def extend (b : ℕ → ℕ) (n : ℕ) := n + 2*b n + 2
def room (b c : ℕ → ℕ) (n : ℕ) := 2*b n + 1 + c (extend b n)

variable {b c : ℕ → ℕ}

theorem room_poly (hb : PolynomiallyBounded b) (hc : PolynomiallyBounded c) :
    PolynomiallyBounded (room b c) := by
  have e : PolynomiallyBounded (extend b) := by unfold extend; fun_prop
  exact (((PolynomiallyBounded.const 2).mul hb).add (.const 1)).add (hc.comp e)

theorem separate (hf : f.Room s q b) {z n i : ℕ} (hz : z ≤ n) (hs : s z ≤ n)
    (x : Bits (s z)) (y : Bits (t z)) {out : Word × Word} (hi : i ≤ q z+1)
    (seen : Side.Seen (cascade visible s f g) z (List.ofFn x ++ List.ofFn y) n i out) :
    ∃ a w, out = combine a w ∧ Side.Seen f z (List.ofFn x) n i a ∧
      Side.Seen g z (List.ofFn y) (extend b n) i w := by
  induction seen with
  | first => exact ⟨_,_,start visible s f g z x y,.first,.first⟩
  | @next i prior _ req reply le ih =>
    obtain ⟨a,w,rfl,seenA,seenB⟩ := ih (Nat.le_of_succ_le hi)
    have seen' := seenA.next req reply le
    have bound := (hf z x n hz hs (i+1) hi _ seen').2
    have sent : (packet visible (f.tick (a.1,req,reply)).2 reply).length ≤ extend b n := by
      exact (packet_length ..).trans (by unfold extend; omega)
    exact ⟨_,_,tick visible s f g a.1 w.1 req reply,seen',
      seenB.next (schedule visible req) _ sent⟩

theorem cascade_room (hf : f.Room s q b) (hg : g.Room t q c) :
    (cascade visible s f g).Room (Side.total s t) q (room b c) := by
  intro z seed n hz hsz i hi out seen
  unfold Side.total at seed hsz seen
  obtain ⟨⟨x,y⟩,rfl⟩ := (Product.cut (s z) (t z)).symm.surjective seed
  rw [KeyLaw.pack_cut] at seen
  have hs : s z ≤ n := by omega
  obtain ⟨a,w,rfl,seenA,seenB⟩ := separate visible hf hz hs x y hi seen
  obtain ⟨la,ra⟩ := hf z x n hz hs i hi a seenA
  obtain ⟨lw,rw⟩ := hg z y (extend b n) (by unfold extend; omega) (by unfold extend; omega)
    i hi w seenB
  simp only [combine,size_pair,room]
  omega

theorem cascade_fast (hs : ComputableInPolyTime s encUnary encUnary)
    (hf : f.Fast s q) (hg : g.Fast t q) :
    (cascade visible s f g).Fast (Side.total s t) q := by
  obtain ⟨tf,b,pb,bf⟩ := hf
  obtain ⟨tg,c,pc,bg⟩ := hg
  exact ⟨cascade_time visible hs tf tg,room b c,room_poly pb pc,cascade_room visible bf bg⟩

end BeeKEMVariants.Dynamic.D1Transit
