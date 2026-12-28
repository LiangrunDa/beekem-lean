module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireChecked

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire
variable {α β γ : Type} {Q M : ℕ} {fn : Word → Read M} {xs ys : List Word}

theorem increment (x : Fin M) (pos : 0 < Q) (k : ℕ) (fn : Word → Read M)
    (bs : List (Batch M β)) (w : Word) (key : Rotation M β) :
    let prev := monitor x pos k fn bs
    let next := monitor x pos k fn (bs ++ [⟨[w],key⟩])
    (next.value.isSome = true ↔ prev.value.isSome = true ∧ (fn w).message.isSome = true) ∧
      next.steps = prev.steps + (if prev.value.isSome then (fn w).ticks else 0) ∧
      next.calls = prev.calls + (if prev.value.isSome then (fn w).checks else 0) := by
  intro prev next
  have change : next = addBatch x pos k fn prev ⟨[w],key⟩ := by
    dsimp only [next,monitor,prev]
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw [change]
  dsimp only [addBatch,Counted.next]
  cases v : prev.value with
  | none => simp
  | some s =>
    simp only [takeBatch,takeOne,Counted.next,Counted.change]
    cases h : (fn w).message <;> simp

noncomputable section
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

def current (X : Embedding.Draws S z (Q*(M+1))) (f : Codec.Field code)
    (x : Fin M) (order : Fin Q → List ℕ) (n : ℕ) (pos : 0 < Q) (k : ℕ)
    (group : Word) (tags : Meta.Tags M) (auth : Meta.Auth M) :=
  monitor x pos k (verify x f (bits z) group auth) (inputs p tr X code group tags x order n)

theorem Delivery.incremental (d : Delivery p tr X f)
    (hit : (tr.idx u).plan (tr.cmd u) = .receive x i)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x)
    (sched : Schedule tr x order (u.val+1)) (k : ℕ) (group : Word)
    (tags : Meta.Tags M) (auth : Meta.Auth M) :
    let prev := current p tr X f x order u.val u.pos k group tags auth
    let next := current p tr X f x order (u.val+1) u.pos k group tags auth
    let w := emitted p tr X code group tags u i
    let pass := valid x (front tr W code group tags u i) auth
    let r := read x f (bits z) auth group w
    (next.value.isSome = true ↔ prev.value.isSome = true ∧ pass = true) ∧
      next.steps = prev.steps + (if prev.value.isSome then r.ticks else 0) ∧
      next.calls = prev.calls + (if prev.value.isSome then 1 else 0) := by
  have unique := one_item tr hit past sched
  have mem : i ∈ order u := by simp [unique]
  have value := frame_valid p tr d.publications sched u.val.lt_succ_self mem group tags auth
  let fn := verify x f (bits z) group auth
  let bs := inputs p tr X code group tags x order u.val
  let w := emitted p tr X code group tags u i
  have final : inputs p tr X code group tags x order (u.val+1) =
      bs ++ [⟨[w],rotation tr x u⟩] := by
    rw [input_step,supply,unique,List.map_cons,List.map_nil]
  dsimp only [current]
  rw [final]
  have result := increment x u.pos k fn bs w (rotation tr x u)
  dsimp only [fn,bs,w] at result
  rw [value.1,value.2.2] at result
  exact result

end
end BeeKEMVariants.Dynamic.D1ReadWire
