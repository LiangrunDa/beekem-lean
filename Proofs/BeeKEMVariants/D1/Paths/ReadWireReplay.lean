module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireStream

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

theorem one_batch
    (sched : Schedule tr x order (q.val+1))
    (good : ∀ i ∈ order q,
      reader (emitted p tr X code group tags q i) = some (expected tr W (q.val+1) i q))
    (k : ℕ) :
    extend x q.pos k reader (some (state tr W x order q.val q.pos k))
        (supply p tr X code group tags x order q) =
      some (state tr W x order (q.val+1) q.pos k) := by
  have parsed := map_messages (order q) reader (emitted p tr X code group tags q)
    (fun i ↦ expected tr W (q.val+1) i q) good
  have work := map_step (W.pk z) List.ofFn (q := q) sched k
  rw [rows,List.map_map] at work
  dsimp only [extend,supply,Option.bind_some]
  rw [parsed,Option.map_some]
  exact congrArg some work

theorem replay
    (le : n ≤ Q) (sched : Schedule tr x order n)
    (ready : Readable p tr X code group tags order reader n)
    (pos : 0 < Q) (k : ℕ) :
    load x pos k reader (inputs p tr X code group tags x order n) =
      some (state tr W x order n pos k) := by
  induction n with
  | zero =>
    exact congrArg some (empty_eq (W.pk z) List.ofFn tr x order pos k)
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    have old := ih b.isLt.le (fun j lt ↦ sched _ (lt.trans n.lt_succ_self))
      (fun j lt ↦ ready _ (lt.trans n.lt_succ_self))
    rw [show n+1 = b.val+1 from rfl,input_step,load,List.foldl_append,List.foldl_cons,
      List.foldl_nil]
    rw [load] at old
    rw [old]
    exact one_batch p tr (q := b) sched (ready b n.lt_succ_self) k

theorem available (all : Published p tr X f) (sched : Schedule tr x order n)
    (group : Word) (tags : Meta.Tags M) :
    Readable p tr X code group tags order (original x f (bits z)) n := by
  intro q lt i here
  have prior : Schedule tr x order (q.val+1) := fun b h ↦ sched b (lt_of_lt_of_le h lt)
  have mem := (tr.base (q.val+1)).state.hist.sub x (belongs (q := q) prior here)
  obtain ⟨_,_,eq⟩ := (sourced p tr all mem group tags).slice x []
  rw [List.append_nil] at eq
  exact congrArg Prod.fst eq

def Approved (W : Wire P) (code : Code Word) (group : Word) (tags : Meta.Tags M)
    (x : Fin M) (order : Fin Q → List ℕ) (auth : Meta.Auth M) (n : ℕ) :=
  ∀ q : Fin Q, q.val < n → ∀ i ∈ order q,
    valid x (front tr W code group tags q i) auth = true

theorem authorized (all : Published p tr X f) (sched : Schedule tr x order n)
    {auth : Meta.Auth M} (checks : Approved tr W code group tags x order auth n) :
    Readable p tr X code group tags order (authenticated x f (bits z) group auth) n := by
  intro q lt i here
  have prior : Schedule tr x order (q.val+1) := fun b h ↦ sched b (lt_of_lt_of_le h lt)
  have mem := (tr.base (q.val+1)).state.hist.sub x (belongs (q := q) prior here)
  have op := ((sourced p tr all mem group tags).verified x auth).1
  rw [checks q lt i here] at op
  exact op

end BeeKEMVariants.Dynamic.D1ReadWire
