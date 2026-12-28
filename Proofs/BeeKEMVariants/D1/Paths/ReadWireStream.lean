module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireInput

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} {e : ℕ → Fin Q}
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {h : D1Traverse.Arrays Q M (P z).PK (Bits (bits z))}
  {hdr : D1Reset.Header Q M}
variable {a : Variants.C1.Event (Fin M)} {order : Fin Q → List ℕ} {u : Fin Q}
  {code : Code Word}
open ScalarTransfer.KeyLaw UniformEntry

variable {f : Codec.Field code} {group : Word} {tags : Meta.Tags M} {reader : Reader M}

def emitted (X : Embedding.Draws S z (Q*(M+1))) (code : Code Word) (group : Word)
    (tags : Meta.Tags M) (b : Fin Q) (i : ℕ) : Word :=
  let q := (lookup tr.flags i).getD b
  let a := (tr.base (b.val+1)).state.hist.event i
  (Meta.submit p tr X q a code group (Meta.tagAt tr tags q a)).value

def front (W : Wire P) (code : Code Word) (group : Word)
    (tags : Meta.Tags M) (b : Fin Q) (i : ℕ) :=
  let q := (lookup tr.flags i).getD b
  let a := (tr.base (b.val+1)).state.hist.event i
  Meta.message tr W q a code group (Meta.tagAt tr tags q a)

theorem sourced (all : Published p tr X f) (mem : i ∈ (tr.base (b.val+1)).state.hist.seen)
    (group : Word) (tags : Meta.Tags M) :
    Parsed f (bits z) (front tr W code group tags b i)
      (emitted p tr X code group tags b i) (expected tr W (b.val+1) i b) := by
  obtain ⟨q,born,every⟩ := all _ i b.isLt mem
  rw [front,emitted]
  simp only [born.born,Option.getD_some]
  exact (every group _).2 b

def supply (X : Embedding.Draws S z (Q*(M+1))) (code : Code Word) (group : Word)
    (tags : Meta.Tags M) (x : Fin M) (order : Fin Q → List ℕ) (q : Fin Q) :
    Batch M (P z).SK :=
  ⟨(order q).map (emitted p tr X code group tags q),rotation tr x q⟩

def inputs (X : Embedding.Draws S z (Q*(M+1))) (code : Code Word) (group : Word)
    (tags : Meta.Tags M) (x : Fin M) (order : Fin Q → List ℕ) : ℕ → List (Batch M (P z).SK)
  | 0 => []
  | n+1 =>
    let old := inputs X code group tags x order n
    if h : n < Q then old ++ [supply p tr X code group tags x order ⟨n,h⟩] else old

theorem input_step (X : Embedding.Draws S z (Q*(M+1))) (code : Code Word) (group : Word)
    (tags : Meta.Tags M) (x : Fin M) (order : Fin Q → List ℕ) (q : Fin Q) :
    inputs p tr X code group tags x order (q.val+1) =
      inputs p tr X code group tags x order q.val ++ [supply p tr X code group tags x order q] := by
  rw [inputs,dite_eq_left q.isLt]

def Readable (X : Embedding.Draws S z (Q*(M+1))) (code : Code Word) (group : Word)
    (tags : Meta.Tags M) (order : Fin Q → List ℕ) (reader : Reader M) (n : ℕ) :=
  ∀ q : Fin Q, q.val < n → ∀ i ∈ order q,
    reader (emitted p tr X code group tags q i) = some (expected tr W (q.val+1) i q)

end BeeKEMVariants.Dynamic.D1ReadWire
