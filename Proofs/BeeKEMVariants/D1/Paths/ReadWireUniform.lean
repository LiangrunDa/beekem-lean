module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireRound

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

open Cslib Turing.MultiTapeTM

structure Delivery (X : Embedding.Draws S z (Q*(M+1))) (f : Codec.Field code) : Prop where
  publications : Published p tr X f
  prepared : ∀ {n : ℕ} {x : Fin M} {order : Fin Q → List ℕ}, n ≤ Q →
    Schedule tr x order n → ∀ pos k group tags,
      Prepared p tr X f group tags x order n pos k
  decoding : ∀ {n : ℕ} {x : Fin M} {order : Fin Q → List ℕ}, n ≤ Q →
    Schedule tr x order n → ∀ group tags,
      let frames := delivered p tr X code group tags x order n
      DecodeCost x f (bits z) group frames ∧
        frames.length = ((tr.base n).state.hist.inbox x).card
  arrived : ∀ {x : Fin M} {i : ℕ} {u : Fin Q},
    (tr.idx u).plan (tr.cmd u) = .receive x i →
    (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x →
    Hot p tr X f x i u
  next : ∀ {x : Fin M} {i : ℕ} {u : Fin Q} {order : Fin Q → List ℕ},
    (tr.idx u).plan (tr.cmd u) = .receive x i →
    (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x →
    Schedule tr x order (u.val+1) → ∀ k group tags auth,
      Transition p tr X f x order u i k group tags auth

theorem delivery (f : Codec.Field code)
    (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (raw : code.raw = id) (ok : ∀ v : Seed S z, code.ok (W.pk z (generate S z v).1))
    (pos : 0 < code.width + bits z) :
    Delivery p tr X f := by
  have all := published p tr f ordinary honest raw ok pos
  exact ⟨all,fun le sched ↦ prepare p tr all ordinary honest le sched,
    fun le sched ↦ history_cost p tr all le sched,
    fun hit past ↦ hot p tr all ordinary honest hit past,
    fun hit past sched ↦ transition p tr all ordinary honest hit past sched⟩

theorem uniform (p : Frontier.Inputs S W m t r) :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧
      (∀ z (seed : Seed S z), (W.pk z (generate S z seed).1).length ≤ cap z) ∧
      ∀ {Q M z : ℕ} {A : Type} (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
        {X : Embedding.Draws S z (Q*(M+1))},
        tr.π = Embedding.primitive S z → tr.lane = Recover.lane S z X →
        Delivery p tr X (Codec.paddedField (cap z)) := by
  obtain ⟨cap,time,all⟩ := public_width p
  refine ⟨cap,time,all,?_⟩
  intro Q M z A tr X ordinary honest
  have pos : 0 < (padded id (cap z)).width + bits z := by
    change 0 < cap z+1+bits z
    omega
  exact delivery p tr _ ordinary honest rfl (all z) pos

end BeeKEMVariants.Dynamic.D1ReadWire
