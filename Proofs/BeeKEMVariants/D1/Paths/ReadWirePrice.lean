module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireOpen

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire

variable {α β γ A : Type} {Q M n i j k l : ℕ} {x : Fin M} {q : Fin Q}
  {e f : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}
  {order : Fin Q → List ℕ}

def expense (before after : Station Q M Word β Word) (x : Fin M)
    (msg : Named M Word Word) (r : Meter) : ℕ :=
  if h : before.size < Q then
    let loc := after.device.names.resolve ⟨before.size,h⟩
    before.device.records.charge x (msg.parse loc) r
  else 0

end BeeKEMVariants.Dynamic.D1ReadWire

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

def state (W : Wire P) (x : Fin M) (order : Fin Q → List ℕ) (n : ℕ) (pos : 0 < Q) (k : ℕ) :=
  station (W.pk z) List.ofFn (home tr x order n pos k)

def expected (W : Wire P) (n i : ℕ) (fallback : Fin Q) :=
  shown (W.pk z) List.ofFn (named tr n i fallback)

theorem word_price (W : Wire P) (hit : (tr.idx u).plan (tr.cmd u) = .receive x i)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x)
    (sched : Schedule tr x order (u.val+1)) (k : ℕ) (v : Meter) :
    expense (state tr W x order u.val u.pos k) (state tr W x order (u.val+1) u.pos k)
        x (expected tr W (u.val+1) i u) v = firstPrice tr x order u i k v := by
  let e := allocation tr x order (u.val+1) u.pos
  have atSlot := slot_number (q := u) sched (one_item tr hit past sched)
  rw [tr.old] at atSlot
  have lt : (state tr W x order u.val u.pos k).size < Q := by
    change ((tr.base u.val).state.hist.inbox x).card < Q
    rw [← atSlot]
    exact (e i).isLt
  let fallback : Fin Q := ⟨_,lt⟩
  have saved := online_index u.isLt sched u.pos k
  have parse (f : Fin Q) := resolve_item u.isLt (arrival tr hit).accepted saved u f
  rw [expense,dite_eq_left lt]
  let msg := named tr (u.val+1) i u
  let loc := (online tr x order (u.val+1) u.pos k).names.resolve fallback
  let old := (online tr x order u.val u.pos k).records
  change (archive (W.pk z) List.ofFn old).charge x
    (mapped (W.pk z) List.ofFn (msg.parse loc)) v = _
  rw [charge_eq]
  have same : msg.parse loc = item tr e (u.val+1) i := parse fallback
  rw [same,firstPrice]
  dsimp only [home]
  rw [parse u]

end BeeKEMVariants.Dynamic.D1ReadWire
