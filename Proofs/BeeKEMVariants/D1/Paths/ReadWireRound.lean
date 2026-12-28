module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireTotal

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

def continueAt (s : Option (Station Q M Word (P z).SK Word)) (x : Fin M) (k : ℕ)
    (f : Codec.Field code) (auth : Meta.Auth M) (group w : Word) :=
  s.map fun before ↦ serve before x f (bits z) auth group w p.program z (message S z) k

def Transition (X : Embedding.Draws S z (Q*(M+1))) (f : Codec.Field code)
    (x : Fin M) (order : Fin Q → List ℕ) (u : Fin Q) (i k : ℕ)
    (group : Word) (tags : Meta.Tags M) (auth : Meta.Auth M) :=
  let n := u.val+1
  let read := original x f (bits z)
  let installed := fun n ↦ load x u.pos k read (inputs p tr X code group tags x order n)
  let w := emitted p tr X code group tags u i
  let v := front tr W code group tags u i
  let pass := valid x v auth
  ∃ q r ans, Origin tr n i q ∧ Report p tr x order u q i k r ∧
    continueAt p (installed u.val) x k f auth group w = some ans ∧
    (if pass then ans.output.map Prod.fst else installed u.val) =
      installed (if pass then n else u.val) ∧
    Runs ans pass w.length (state tr W x order u.val u.pos k)
      (state tr W x order n u.pos k) r ∧
    Cost (due ans.ticks pass (invoice tr W x order u i k r)) w.length
      ((tr.base n).book i).n (forked tr q ((tr.base n).state.hist.event i))

theorem transition (all : Published p tr X f)
    (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (hit : (tr.idx u).plan (tr.cmd u) = .receive x i)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x)
    (sched : Schedule tr x order (u.val+1)) (k : ℕ)
    (group : Word) (tags : Meta.Tags M) (auth : Meta.Auth M) :
    Transition p tr X f x order u i k group tags auth := by
  have prior : Schedule tr x order u.val := fun q lt ↦ sched _ (lt.trans u.val.lt_succ_self)
  have old := (prepare p tr all ordinary honest u.isLt.le prior u.pos k group tags).original
  have next := (prepare p tr all ordinary honest u.isLt sched u.pos k group tags).original
  have seen := (arrival tr hit).seen
  obtain ⟨q,born,_⟩ := all _ i u.isLt seen
  have parsed := sourced p tr all seen group tags
  obtain ⟨r',rep,work,_,cost⟩ :=
    complete p tr ordinary honest hit past sched born parsed k auth
  let ans := serve (state tr W x order u.val u.pos k) x f (bits z) auth group
    (emitted p tr X code group tags u i) p.program z (message S z) k
  refine ⟨q,r',ans,born,rep,?_,?_,work,cost⟩
  · dsimp only [continueAt]
    rw [old]
    rfl
  have out : ans.output = _ := work.output
  rw [out]
  split
  · exact next.symm
  rfl

end BeeKEMVariants.Dynamic.D1ReadWire
