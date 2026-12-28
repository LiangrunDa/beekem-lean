module

public import Proofs.BeeKEMVariants.D1.Paths.AccessPrice

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} {e : ℕ → Fin Q}
open D1Traverse

def Station.process (s : Station Q M (P z).PK (P z).SK (Bits (bits z)))
    (x : Fin M) (msg : Named M (P z).PK (Bits (bits z)))
    (W : Wire P) (C : Local) (encode : (P z).SK → Word) (k : ℕ) :=
  (s.receive x msg).map fun next ↦
    (next,next.device.inspect (z := z) W C encode msg.label k)

noncomputable section
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {h : D1Traverse.Arrays Q M (P z).PK (Bits (bits z))}
  {hdr : D1Reset.Header Q M}
variable {order : Fin Q → List ℕ} {u : Fin Q}

def firstPrice (x : Fin M) (order : Fin Q → List ℕ) (u : Fin Q) (i k : ℕ) (v : Meter) :=
  let d := (home tr x order (u.val+1) u.pos k).device.names
  let msg := named tr (u.val+1) i u
  (home tr x order u.val u.pos k).device.records.charge x (msg.parse (d.resolve u)) v

theorem price (hit : (tr.idx u).plan (tr.cmd u) = .receive x i)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x)
    (sched : Schedule tr x order (u.val+1))
    (born : Origin tr (u.val+1) i q) (k : ℕ)
    {out : Option Run} {v : Meter} (count : Billed ((tr.base (u.val+1)).book i).n out v) :
    Fee (firstPrice tr x order u i k v) ((tr.base (u.val+1)).book i).n
      (D1Wire.forked tr q ((tr.base (u.val+1)).state.hist.event i)) := by
  have arr := arrival tr hit
  let e := allocation tr x order (u.val+1) u.pos
  let old := (tr.base u.val).state.hist.inbox x
  have stored := prior_records (q := u) sched k
  have unique : Address.Distinct e (insert i old) := by
    have eq : (tr.base (u.val+1)).state.hist.inbox x = insert i old := by
      rw [arr.hot past,tr.old]
    have sub := (tr.base (u.val+1)).state.hist.sub x
    rw [eq] at sub
    have dist := distinct u.isLt sched u.pos
    exact fun _ hj _ hl ↦ dist _ (sub hj) _ (sub hl)
  have included : (tr.base (u.val+1)).state.hist.dag.past i ⊆ old := by
    rw [arr.next]
    unfold old
    rw [← tr.old]
    exact past
  have build := born.build stored unique (allocation_zero tr x order (u.val+1) u.pos) included
  have parsed := resolve_item u.isLt arr.accepted (online_index u.isLt sched u.pos k) u u
  rw [firstPrice]
  dsimp only [home]
  rw [parsed]
  exact born.fee build count

end
end BeeKEMVariants.Dynamic.D1Access
