module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireReport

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

def FrameAt (X : Embedding.Draws S z (Q*(M+1))) (f : Codec.Field code)
    (n i : ℕ) (q : Fin Q) (group tag : Word) :=
  let a := (tr.base n).state.hist.event i
  let out := Meta.submit p tr X q a code group tag
  let v := Meta.message tr W q a code group tag
  Meta.Publication (S := S) tr W q a code group tag out ∧
    ∀ fallback : Fin Q, Parsed f (bits z) v out.value (expected tr W n i fallback)

def Published (X : Embedding.Draws S z (Q*(M+1))) (f : Codec.Field code) :=
  ∀ (n i : ℕ), n ≤ Q → i ∈ (tr.base n).state.hist.seen →
    ∃ q, Origin tr n i q ∧ ∀ group tag, FrameAt p tr X f n i q group tag

theorem published (f : Codec.Field code)
    (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (raw : code.raw = id) (ok : ∀ v : Seed S z, code.ok (W.pk z (generate S z v).1))
    (pos : 0 < code.width + bits z) :
    Published p tr X f := by
  intro n i le mem
  obtain ⟨q,born⟩ := origin (tr := tr) le mem
  refine ⟨q,born,?_⟩
  intro group tag
  exact ⟨Meta.deliver p tr ordinary honest born.pub raw ok group tag,
    fun d ↦ actual p tr f ordinary honest raw ok pos born d group tag⟩

def Hot (X : Embedding.Draws S z (Q*(M+1))) (f : Codec.Field code)
    (x : Fin M) (i : ℕ) (u : Fin Q) :=
  let n := u.val+1
  Prefix p tr (chronological tr) n u.pos ∧
    ∃ q, Origin tr n i q ∧ ∀ group tag,
      let a := (tr.base n).state.hist.event i
      let w := (Meta.submit p tr X q a code group tag).value
      let v := Meta.message tr W q a code group tag
      FrameAt p tr X f n i q group tag ∧
        (∀ k auth, Complete p tr x (chronological tr x) u q i k f v w auth) ∧
        ∀ order, Schedule tr x order n → ∀ k auth,
          Complete p tr x order u q i k f v w auth

theorem hot {f : Codec.Field code} (all : Published p tr X f)
    (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (hit : (tr.idx u).plan (tr.cmd u) = .receive x i)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x) :
    Hot p tr X f x i u := by
  obtain ⟨q,born,get⟩ := all _ i u.isLt (arrival tr hit).seen
  refine ⟨assembled p tr ordinary honest u.isLt (canonical_schedule tr _) u.pos,
    q,born,?_⟩
  intro group tag
  have ready := get group tag
  have parse := ready.2 u
  exact ⟨ready,complete p tr ordinary honest hit past (scheduled tr x _) born parse,
    fun _ sched ↦ complete p tr ordinary honest hit past sched born parse⟩

end BeeKEMVariants.Dynamic.D1ReadWire
