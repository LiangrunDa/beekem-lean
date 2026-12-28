module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireMonitor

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

theorem at_frame (le : n ≤ Q) (word : Word) (X : Embedding.Draws S z (Q*(M+1))) :
    word ∈ delivered p tr X code group tags x order n ↔
      ∃ q : Fin Q, q.val < n ∧ ∃ i ∈ order q,
        emitted p tr X code group tags q i = word := by
  induction n with
  | zero => simp [delivered,inputs]
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    have split : delivered p tr X code group tags x order (n+1) =
        delivered p tr X code group tags x order n ++
          (order b).map (emitted p tr X code group tags b) := by
      dsimp only [delivered]
      rw [show n+1 = b.val+1 from rfl,input_step,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil]
      rfl
    rw [split,List.mem_append,List.mem_map,ih b.isLt.le]
    constructor
    · rintro (⟨q,lt,found⟩|latest)
      · exact ⟨q,lt.trans n.lt_succ_self,found⟩
      · exact ⟨b,n.lt_succ_self,latest⟩
    rintro ⟨q,lt,found⟩
    by_cases eq : q.val = n
    · have same : q = b := Fin.ext eq
      exact .inr (same ▸ found)
    exact .inl ⟨q,by omega,found⟩

def verify (x : Fin M) (f : Codec.Field code) (bits : ℕ) (group : Word) (auth : Meta.Auth M) :=
  read x f bits auth group

theorem frame_valid (all : Published p tr X f) (sched : Schedule tr x order n)
    (lt : q.val < n) (inBatch : i ∈ order q)
    (group : Word) (tags : Meta.Tags M) (auth : Meta.Auth M) :
    let w := emitted p tr X code group tags q i
    let r := verify x f (bits z) group auth w
    (r.message.isSome = true ↔ valid x (front tr W code group tags q i) auth = true) ∧
      r.ticks ≤ 8000*w.length+24 ∧ r.checks = 1 := by
  have prior : Schedule tr x order (q.val+1) := fun b h ↦ sched _ (lt_of_lt_of_le h lt)
  have mem := (tr.base (q.val+1)).state.hist.sub x (belongs (q := q) prior inBatch)
  obtain ⟨value,work⟩ := (sourced p tr all mem group tags).verified x auth
  refine ⟨?_,work⟩
  dsimp only [verify]
  rw [show (front tr W code group tags q i).group = group from rfl] at value
  rw [value]
  cases valid x (front tr W code group tags q i) auth <;> rfl

theorem available_iff (all : Published p tr X f) (le : n ≤ Q) (sched : Schedule tr x order n)
    (group : Word) (tags : Meta.Tags M) (auth : Meta.Auth M) :
    let xs := delivered p tr X code group tags x order n
    let fn := verify x f (bits z) group auth
    (Passed fn xs ↔ Approved tr W code group tags x order auth n) ∧
      ∀ w ∈ xs, (fn w).ticks ≤ 8000*w.length+24 ∧ (fn w).checks = 1 := by
  constructor
  · constructor
    · intro read q lt i mem
      exact (frame_valid p tr all sched lt mem group tags auth).1.mp
        (read _ ((at_frame p tr le _ X).mpr ⟨q,lt,i,mem,rfl⟩))
    intro checked w hw
    obtain ⟨q,lt,i,mem,rfl⟩ := (at_frame p tr le _ X).mp hw
    exact (frame_valid p tr all sched lt mem group tags auth).1.mpr (checked q lt i mem)
  intro w hw
  obtain ⟨q,lt,i,mem,rfl⟩ := (at_frame p tr le _ X).mp hw
  exact (frame_valid p tr all sched lt mem group tags auth).2

end BeeKEMVariants.Dynamic.D1ReadWire
