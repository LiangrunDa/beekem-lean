module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireLink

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

theorem Delivery.loaded (d : Delivery p tr X f) (le : n ≤ Q) (sched : Schedule tr x order n)
    (pos : 0 < Q) (k : ℕ) (group : Word) (tags : Meta.Tags M) (auth : Meta.Auth M) :
    let r := current p tr X f x order n pos k group tags auth
    r.value.isSome = true → r.value = some (state tr W x order n pos k) := by
  have h := d.history p tr le sched pos k group tags auth
  exact fun ok ↦ (h.2.2.2.1 (h.2.2.1.mp ok)).1

def LiveReceipt (X : Embedding.Draws S z (Q*(M+1))) (f : Codec.Field code)
    (x : Fin M) (order : Fin Q → List ℕ) (u : Fin Q) (i k : ℕ)
    (group : Word) (tags : Meta.Tags M) (auth : Meta.Auth M) :=
  let n := u.val + 1
  let prev := current p tr X f x order u.val u.pos k group tags auth
  let next := current p tr X f x order n u.pos k group tags auth
  let w := emitted p tr X code group tags u i
  let run := continueAt p prev.value x k f auth group w
  let pass := valid x (front tr W code group tags u i) auth
  Link prev next run ∧ ∀ ans, run = some ans → ∃ q r,
    Origin tr n i q ∧ Report p tr x order u q i k r ∧
    Runs ans pass w.length (state tr W x order u.val u.pos k)
      (state tr W x order n u.pos k) r ∧
    Cost (due ans.ticks pass (invoice tr W x order u i k r)) w.length
      ((tr.base n).book i).n (forked tr q ((tr.base n).state.hist.event i))

theorem Delivery.live (d : Delivery p tr X f)
    (hit : (tr.idx u).plan (tr.cmd u) = .receive x i)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x)
    (sched : Schedule tr x order (u.val+1)) (k : ℕ)
    (group : Word) (tags : Meta.Tags M) (auth : Meta.Auth M) :
    LiveReceipt p tr X f x order u i k group tags auth := by
  have prior : Schedule tr x order u.val := fun q lt ↦ sched _ (lt.trans u.val.lt_succ_self)
  have old := d.loaded p tr u.isLt.le prior u.pos k group tags auth
  have new := d.loaded p tr u.isLt sched u.pos k group tags auth
  have inc := d.incremental p tr hit past sched k group tags auth
  obtain ⟨q,r,ans,born,rep,answer,_,runs,cost⟩ := d.next hit past sched k group tags auth
  have orig := (d.prepared u.isLt.le prior u.pos k group tags).original
  dsimp only at answer
  rw [orig,continueAt,Option.map_some,Option.some.injEq] at answer
  subst ans
  let prev := current p tr X f x order u.val u.pos k group tags auth
  let next := current p tr X f x order (u.val+1) u.pos k group tags auth
  let w := emitted p tr X code group tags u i
  let run := continueAt p prev.value x k f auth group w
  have missing (h : prev.value = none) : run = none := by
    dsimp only [run,continueAt]
    rw [h]
    rfl
  refine ⟨link prev next (run := run) old new inc ?_ missing runs rfl,?_⟩
  · intro h
    dsimp only [run,continueAt]
    rw [h]
    rfl
  intro answer choice
  have ok : prev.value.isSome = true := by
    have called : run.isSome = true := by rw [show run = some answer from choice]; rfl
    simpa only [run,continueAt,Option.isSome_map] using called
  change run = some answer at choice
  dsimp only [run,continueAt] at choice
  rw [old ok,Option.map_some,Option.some.injEq] at choice
  subst answer
  exact ⟨q,r,born,rep,runs,cost⟩

end BeeKEMVariants.Dynamic.D1ReadWire
