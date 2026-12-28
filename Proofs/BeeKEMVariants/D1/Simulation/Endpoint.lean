module

public import Proofs.BeeKEMVariants.D1.Simulation.EndpointTerminal

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Endpoint

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret Oracle.OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller

open UniformEntry D1Bounds

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {E : Engine} {State : ℕ → Type}
    {D : ∀ z, ℕ → Word → Vault.Actor (B q m z) (P z).PK (P z).SK (Bits (bits z)) (State z)}
    {addr : ∀ z, Fin (Q q z) ↪ Fin (B q m z)}

def prepare (p : Inputs S W m q r) (u : Concrete.Data) : Bundle :=
  let z := u.1.1.1
  let count := B q m z
  let tape := u.2.2.2
  let h : Header := (u.1.1,u.2.1.1,OuterTape.player (r z) tape,
    OuterTape.table (r z) count (bits z) tape)
  let block := OuterTape.tail (r z) count (bits z) tape
  (h,(count,u.1.2),u.2.1.2.1,u.2.2.1,
    catalog p.program z (S.pairs z).length (bits z) count u.1.2 (D1Index.depth m z) block)

theorem prepare_time (p : Inputs S W m q r) :
    ComputableInPolyTime (prepare p) Concrete.encoding bundleEncoding := by
  have x := ComputableInPolyTime.id' (encIn := Concrete.encoding)
  have z := x.fst'.fst'.fst'
  have count := (B_time p.size.queries p.size.members).comp z
  have tape := x.snd'.snd'.snd'
  have priv := p.size.privateBits.comp z
  have n := p.size.secret.comp z
  have header := x.fst'.fst'.prod (x.snd'.fst'.fst'.prod
    ((OuterTape.player_time priv tape).prod (OuterTape.table_time priv count n tape)))
  have block := OuterTape.tail_time priv count n tape
  have depth := (D1Index.depth_time p.size.members).comp z
  have mats := catalog_time p.good.time z (p.size.pairs.comp z) n count x.fst'.snd' depth block
  exact header.prod ((count.prod x.fst'.snd').prod
    (x.snd'.fst'.snd'.fst'.prod (x.snd'.snd'.fst'.prod mats)))

def machine (p : Inputs S W m q r) (E : Engine) : Concrete.Machine where
  read u := run E (prepare p u) u.2.1.2.2
  time := run_time E (prepare_time p)
    (ComputableInPolyTime.id' (encIn := Concrete.encoding)).snd'.fst'.snd'.snd'

theorem index_fields {N C T H : ℕ} (j : Fin N) (s : Bool) (a : Address C T H) :
    (D1Index.fields j s a).2.2 = fields a.target := by
  unfold D1Index.fields
  cases a.target <;> rfl

theorem Exact.reader_eq {A : Type} {z C T H : ℕ} {h : Header}
    {L : Program C (P z).PK (P z).SK (Bits (bits z)) A} {G : Goal C A}
    (ok : Exact E h S W z L G) {localAlg : Local} (alg : PairCorrect S W localAlg)
    (a : Address C T H) (v : Input (P z)) (t : Word)
    (len : t.length = Boolean.count S z C T H) :
    run E (h,(C,T),(a.path,a.side),Wire.keyInput S W frame z v,
      catalog localAlg z (S.pairs z).length (bits z) C T H t) (fields a.target) =
      Boolean.reader S z L G a v t := by
  obtain ⟨x,rfl⟩ : ∃ x : Bits (Boolean.count S z C T H), List.ofFn x = t := by
    generalize Boolean.count S z C T H = n at *
    subst n
    exact ⟨t.get,List.ofFn_get t⟩
  rw [catalog_eq alg x,Boolean.reader_ofFn]
  exact ok.run_eq a v (Boolean.unroll S z C T H x)

theorem Correct.read_eq (ok : Correct E S W r D addr) (p : Inputs S W m q r)
    (z k : ℕ) (lower : 1 ≤ k) (upper : k ≤ K q z)
    (j : Fin (Q q z)) (s : Bool) {T : ℕ} (a : Address (B q m z) T (D1Index.depth m z))
    (v : Input (P z)) (t : Word)
    (len : t.length = OuterTape.size S z (r z) (B q m z) T (M m z)) :
    (machine p E).read (((z,k),T),D1Index.fields j s a,Wire.keyInput S W frame z v,t) =
      OuterTape.readWord S z (D z k) (addr z) j s a v (r z) t := by
  let count := B q m z
  let width := Boolean.count S z count T (D1Index.depth m z)
  change t.length = r z + count * bits z + width at len
  have hp : (OuterTape.player (r z) t).length = r z := by
    rw [OuterTape.player,List.length_take]
    omega
  have hi : (OuterTape.table (r z) count (bits z) t).length = count * bits z := by
    rw [OuterTape.table,List.length_drop,List.length_take]
    omega
  have ht : (OuterTape.tail (r z) count (bits z) t).length = width := by
    rw [OuterTape.tail,List.length_drop]
    omega
  have once := ok z k lower upper j s _ _ hp hi
  change run E _ (D1Index.fields j s a).2.2 = _
  rw [index_fields]
  exact once.reader_eq p.good.keys a v _ ht

theorem Correct.correctAt (ok : Correct E S W r D addr) (p : Inputs S W m q r) (d : ℕ) :
    Concrete.CorrectAt S W D addr r d (machine p E) := by
  intro z k lower upper j s a mode x y u t len
  exact ok.read_eq p z k lower upper j s a (entry S z mode x y u) t len

theorem Correct.implements (ok : Correct E S W r D addr) (p : Inputs S W m q r) (d : ℕ) :
    Implements S W (Concrete.actors D r) addr d (Concrete.code S p.size d (machine p E)) :=
  (ok.correctAt p d).implements p.size

section Uniform
open scoped ENNReal
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem Correct.bound (ok : Correct E S W r D addr) (p : Inputs S W m q r) (secure : HKR S W)
    (clip : ∀ z k, 1 ≤ k → delta S z (Concrete.actors D r z k) =
      delta S z (Concrete.actors D r z (min k (K q z))))
    (elig : ∀ z k, 1 ≤ k → k ≤ K q z → Eligible S z (Concrete.actors D r z k) (addr z))
    (checks : ∀ z k, 1 ≤ k → k ≤ K q z →
      Checks S z (Concrete.actors D r z k) (addr z) (M m z)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |delta S z (Concrete.actors D r z k)|) :=
  Concrete.fixed_bound p secure clip elig checks (machine p E) (ok.correctAt p)

end Uniform

end BeeKEMVariants.Dynamic.Embedding.Endpoint
