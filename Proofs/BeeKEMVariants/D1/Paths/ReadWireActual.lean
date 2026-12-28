module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireCodec

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire

variable {M b : ℕ} {c : Code Word} {f : Codec.Field c} {v : Meta.Frame (Fin M)}
  {w : Word} {xs : Patch Word Word} {out : Named M Word Word}

def valid (x : Fin M) (v : Meta.Frame (Fin M)) (auth : Meta.Auth M) :=
  auth v.info.header.name.1 (Meta.signed x v) v.auth

structure Parsed (f : Codec.Field c) (b : ℕ) (v : Meta.Frame (Fin M)) (w : Word)
    (out : Named M Word Word) : Prop where
  slice : ∀ (x : Fin M) (rest : Word), ∃ ticks ≤ 8000*w.length+24,
    readPrefix x f b (w++rest) = (some out,Meta.signed x v,v.auth,rest,ticks)
  verified : ∀ (x : Fin M) (auth : Meta.Auth M),
    let r := read x f b auth v.group w
    r.message = (if valid x v auth then some out else none) ∧
      r.ticks ≤ 8000*w.length+24 ∧ r.checks = 1

theorem parsed (service : Codec.Service f b v xs w (8000*w.length))
    (payload : extract v.info xs = some out) (fit : v.fits)
    (encoded : ∀ x : Fin M, w = Meta.encode x v) :
    Parsed f b v w out := by
  refine ⟨prefix_eq service payload,?_⟩
  intro x auth
  unfold valid
  cases pass : auth v.info.header.name.1 (Meta.signed x v) v.auth with
  | true => exact accept_eq service payload x auth pass
  | false => exact screen_fail fit x auth pass (encoded x)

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

theorem actual (f : Codec.Field code)
    (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (raw : code.raw = id) (ok : ∀ v : Seed S z, code.ok (W.pk z (generate S z v).1))
    (pos : 0 < code.width + bits z)
    (born : Origin tr n i q) (fallback : Fin Q) (group tag : Word) :
    let a := (tr.base n).state.hist.event i
    let v := Meta.message tr W q a code group tag
    let w := (Meta.submit p tr X q a code group tag).value
    Parsed f (bits z) v w (expected tr W n i fallback) := by
  intro a v w
  have service := Codec.submit_linear f p tr ordinary honest born.pub raw ok pos group tag
  refine parsed service ?_ (Meta.message_fits tr honest born.pub ok group tag) ?_
  · rw [transmit_eq p tr ordinary honest born.pub]
    exact extracted (W.pk z) List.ofFn born _ fallback
  intro x
  exact (Meta.submit_eq p tr ordinary honest born.pub code group tag).trans
    (Meta.anchor_irrelevant tr.anchor x v).1

end
end BeeKEMVariants.Dynamic.D1ReadWire
