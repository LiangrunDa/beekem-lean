import Scratch.BeeKEMPPT.Research.global.CipherStages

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

theorem split4 (a b c d : ℕ) (w : Bits (a+(b+(c+d)))) :
    ∃ (i : Bits a) (j : Bits b) (k : Bits c) (l : Bits d),
      Indexed.segments a b c (List.ofFn w) =
        (List.ofFn i,List.ofFn j,List.ofFn k,List.ofFn l) := by
  unfold Indexed.segments
  rw [KeyLaw.split_left,KeyLaw.split_right,KeyLaw.split_left,KeyLaw.split_right,
    KeyLaw.split_left,KeyLaw.split_right]
  exact ⟨_,_,_,_,rfl⟩

theorem fixed_form (l L b : ℕ) (w : Bits (Public.fixedLength l L b)) :
    ∃ p : Bits l × Bits L × Bits l × Bits l × Bits b,
      Public.fixedRead l L (List.ofFn w) = Public.fixedWrite p := by
  obtain ⟨x,y,u,t,h⟩ := split4 l L l (l+b) w
  unfold Public.fixedRead
  rw [h]
  dsimp only
  rw [KeyLaw.split_left,KeyLaw.split_right]
  exact ⟨(x,y,u,_,_),rfl⟩

variable (g : Run P bits σ)

abbrev Flat := Bits (g.D g.z * g.N g.z * bits g.z)

def bundle (f : g.Fixed) (d t : g.Sample) (u : Flat g) : Pieces :=
  (Public.fixedWrite f,List.ofFn d,List.ofFn t,List.ofFn u)

theorem pieces_form (w : Bits (count g.S g.D g.N g.L g.z)) :
    ∃ (f : g.Fixed) (d t : g.Sample) (u : Flat g),
      pieces g.S g.D g.N g.L g.z (List.ofFn w) = bundle g f d t u := by
  obtain ⟨a,d,t,u,h⟩ := split4 (Public.fixedLength (g.S.pairs g.z).length (g.L g.z) (bits g.z))
    (tapeLength g.S g.D g.N g.z) (tapeLength g.S g.D g.N g.z) (g.D g.z*g.N g.z*bits g.z) w
  obtain ⟨f,hf⟩ := fixed_form (g.S.pairs g.z).length (g.L g.z) (bits g.z) a
  refine ⟨f,d,t,u,?_⟩
  dsimp only [pieces]
  erw [h]
  exact congrArg (fun e ↦ (e,List.ofFn d,List.ofFn t,List.ofFn u)) hf

theorem pieces_law (F : Pieces → ℝ) :
    (𝔼 w : Bits (count g.S g.D g.N g.L g.z), F (pieces g.S g.D g.N g.L g.z (List.ofFn w))) =
      𝔼 f, 𝔼 d, 𝔼 t, 𝔼 u, F (bundle g f d t u) := by
  refine (Indexed.four (Public.fixedLength (g.S.pairs g.z).length (g.L g.z) (bits g.z))
    (tapeLength g.S g.D g.N g.z) (tapeLength g.S g.D g.N g.z) (g.D g.z*g.N g.z*bits g.z)
    (fun p ↦ F (Public.fixedRead (g.S.pairs g.z).length (g.L g.z) p.1,p.2))).trans ?_
  exact Public.fixed_law (g.S.pairs g.z).length (g.L g.z) (bits g.z) (fun f ↦
    𝔼 d : g.Sample, 𝔼 t : g.Sample, 𝔼 u : Flat g,
      F (f,List.ofFn d,List.ofFn t,List.ofFn u))

def pickSeed (f : g.Fixed) (b : Bool) : g.PairSeed := if b then f.1 else f.2.2.1

theorem secret_ok (p : Inputs g.S g.W m g.q r) (f : g.Fixed) (b : Bool) :
    secretWord p.program g.z (Public.fixedWrite f) b =
      message g.S g.z (g.secret (pickSeed g f b)) := by
  cases b
  · exact congrArg Prod.snd (p.good.keys g.z f.2.2.1)
  · exact congrArg Prod.snd (p.good.keys g.z f.1)

theorem text_valid (p : Inputs S W m q r) (z D N j : ℕ) (x : (P z).SK)
    (t : Record.Machine.Tape S z D N) :
    PPT.valid S z (Record.Machine.text p.program z D N (S.pairs z).length j
      (message S z x) (List.ofFn t)) = true := by
  by_cases h : j < D
  · rw [Record.Machine.text_value p z D N ⟨j,h⟩ x t]
    exact valid_message _ _ _
  have h' : ¬ j + 1 < D := by omega
  rw [Record.Machine.text,ite_eq_right h']
  exact valid_message _ _ _

theorem machine_honest (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Indexed.Family σ)
    (e : Flags) : (machine S p.program D N q L A e).Honest S := by
  intro z n w
  let g : Run P bits σ := ⟨S,W,D,N,q,L,A,z,0⟩
  obtain ⟨f,d,t,u,hw⟩ := pieces_form g w
  change _ = true ∧ _ = true
  refine ⟨valid_message _ _ _,?_⟩
  change PPT.valid S z (ask S p.program D N z (readArgs (radix q D N z) n)
    (pieces g.S g.D g.N g.L g.z (List.ofFn w)) e).2 = true
  erw [hw]
  dsimp only [ask,bundle]
  erw [secret_ok g p f e.2.2.1]
  exact text_valid p z (D z) (N z) _ _ t

#print axioms machine_honest
#print axioms pieces_law

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Cipher
