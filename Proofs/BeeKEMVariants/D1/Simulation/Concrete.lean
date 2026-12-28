module

public import Proofs.BeeKEMVariants.D1.Embedding.Uniform
public import Proofs.BeeKEMVariants.D1.Simulation.Outer

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Concrete

open Finset Replay Controller Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret Oracle.OneKey.Meter ScalarTransfer UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime PPT PPT.Frontier
open UniformChoice D1Bounds
open scoped BigOperators ENNReal

abbrev Data := ((ℕ × ℕ) × ℕ) × D1Index.Raw × PPT.Word × PPT.Word

def encoding := encProd (encProd (encProd encUnary encUnary) encUnary)
  (encProd D1Index.rawEncoding (encProd encBits encBits))

structure Machine where
  read : Data → Bool
  time : ComputableInPolyTime read encoding encBool

abbrev Source := (UniformChoice.Params × PPT.Word) × PPT.Word

def sourceEncoding := encProd (encProd paramEncoding encBits) encBits

def prepare (q m : ℕ → ℕ) (d : ℕ) (p : Source) : Data :=
  let param := p.1.1
  let z := param.1.1
  ((param.1, R q m 0 d z), D1Index.project q m (R q m 0 d) param, p.1.2, p.2)

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {A : ℕ → Type}
    (S : Setup P bits) (wire : PPT.Wire P)

def width (q m r : ℕ → ℕ) (d z : ℕ) :=
  OuterTape.size S z (r z) (B q m z) (R q m 0 d z) (M m z)

theorem width_time (sz : Sizes S m q r) (d : ℕ) : Fast (width S q m r d) :=
  OuterTape.width_time sz.privateBits (B_time sz.queries sz.members)
    (R_time sz.queries sz.members 0 d) (M_time sz.members) sz.pairs sz.secret

theorem prepare_time (hq : Fast q) (hm : Fast m) (d : ℕ) :
    ComputableInPolyTime (prepare q m d) sourceEncoding encoding := by
  have input := ComputableInPolyTime.id' (encIn := sourceEncoding)
  have params := input.fst'.fst'
  have size := R_time hq hm 0 d
  have count := size.comp params.fst'.fst'
  have fields := (D1Index.project_time hq hm size).comp params
  exact (params.fst'.prod count).prod (fields.prod (input.fst'.snd'.prod input.snd'))

def code (sz : Sizes S m q r) (d : ℕ) (T : Machine) : UniformChoice.Code where
  width p := width S q m r d p.1.1
  read := T.read ∘ prepare q m d
  count := (width_time S sz d).comp
    (ComputableInPolyTime.id' (encIn := paramEncoding)).fst'.fst'
  body := T.time.comp (prepare_time sz.queries sz.members d)

theorem code_read (sz : Sizes S m q r) (d : ℕ) (T : Machine) (z k : ℕ)
    (j : Fin (Q q z)) (s : Bool)
    (a : Address (B q m z) (R q m 0 d z) (D1Index.depth m z))
    (e : ℕ) (b : Bool) (v t : PPT.Word) :
    (code S sz d T).read ((((z,k),((D1Index.index j s a).val,e),b),v),t) =
      T.read (((z,k),R q m 0 d z),D1Index.fields j s a,v,t) := by
  simp only [code, Function.comp_apply, prepare, D1Index.project_index]

variable (D : ∀ z, ℕ → PPT.Word → Vault.Actor (B q m z)
      (P z).PK (P z).SK (Bits (bits z)) (A z))
    (addr : ∀ z, Fin (Q q z) ↪ Fin (B q m z))

def actors (r : ℕ → ℕ) := fun z k (w : Bits (r z)) ↦ D z k (List.ofFn w)

def CorrectAt (r : ℕ → ℕ) (d : ℕ) (T : Machine) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ K q z → ∀ (j : Fin (Q q z)) (s : Bool)
    (a : Address (B q m z) (R q m 0 d z) (D1Index.depth m z))
    (mode : Bool) (x y : UniformEntry.Seed S z) (u : Bits (bits z))
    (t : PPT.Word), t.length = width S q m r d z →
    let v := entry S z mode x y u
    T.read (((z,k),R q m 0 d z), D1Index.fields j s a, Wire.keyInput S wire frame z v, t) =
      OuterTape.readWord S z (D z k) (addr z) j s a v (r z) t

variable {S wire D addr}

theorem CorrectAt.implements {d : ℕ} {T : Machine}
    (ok : CorrectAt S wire D addr r d T) (sz : Sizes S m q r) :
    Implements S wire (actors D r) addr d (code S sz d T) := by
  intro z k lo hi j s a mode x y u
  let v := entry S z mode x y u
  refine Eq.trans ?_ (OuterTape.word_average S z (D z k) (addr z) j s a v (r z)).symm
  unfold UniformChoice.Code.accept
  refine expect_congr rfl fun t _ ↦ ?_
  have body := ok z k lo hi j s a mode x y u (List.ofFn t) List.length_ofFn
  exact congrArg Trials.bit ((code_read S sz d T z k j s a _ _ _ _).trans body)

section UniformBound
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem bound
    (p : Inputs S wire m q r) (secure : HKR S wire)
    (clip : ∀ z k, 1 ≤ k →
      delta S z (actors D r z k) = delta S z (actors D r z (min k (K q z))))
    (elig : ∀ z k, 1 ≤ k → k ≤ K q z → Eligible S z (actors D r z k) (addr z))
    (checks : ∀ z k, 1 ≤ k → k ≤ K q z → Checks S z (actors D r z k) (addr z) (M m z))
    (build : ∀ d, ∃ T : Machine, CorrectAt S wire D addr r d T) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |delta S z (actors D r z k)|) := by
  apply uniform_bound p secure clip elig checks
  intro d
  obtain ⟨T, ok⟩ := build d
  exact ⟨code S p.size d T, ok.implements p.size⟩

theorem fixed_bound
    (p : Inputs S wire m q r) (secure : HKR S wire)
    (clip : ∀ z k, 1 ≤ k →
      delta S z (actors D r z k) = delta S z (actors D r z (min k (K q z))))
    (elig : ∀ z k, 1 ≤ k → k ≤ K q z → Eligible S z (actors D r z k) (addr z))
    (checks : ∀ z k, 1 ≤ k → k ≤ K q z → Checks S z (actors D r z k) (addr z) (M m z))
    (T : Machine) (body : ∀ d, CorrectAt S wire D addr r d T) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |delta S z (actors D r z k)|) :=
  bound p secure clip elig checks (fun d ↦ ⟨T,body d⟩)

end UniformBound

end BeeKEMVariants.Dynamic.Embedding.Concrete
