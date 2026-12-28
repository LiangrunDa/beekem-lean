module

public import Proofs.BeeKEMVariants.D1.Paths.AccessPaid

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} {e : ℕ → Fin Q}
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {h : D1Traverse.Arrays Q M (P z).PK (Bits (bits z))}
  {hdr : D1Reset.Header Q M}
variable {s : Site Q M (P z).PK (Bits (bits z))}
open D1Traverse
variable {order : Fin Q → List ℕ}

variable {u : Fin Q} {v' : Meter}

def execute (x : Fin M) (order : Fin Q → List ℕ) (u : Fin Q) (i k : ℕ) :=
  (home tr x order u.val u.pos k).process (z := z) x
    (named tr (u.val+1) i u) W p.program (message S z) k

structure Report (x : Fin M) (order : Fin Q → List ℕ) (u q : Fin Q)
    (i k : ℕ) (r : Meter) : Prop where
  performed : execute p tr x order u i k = some (home tr x order (u.val+1) u.pos k,some r)
  cost : Billed ((tr.base (u.val+1)).book i).n r.out r
  result : Outcome p tr (allocation tr x order (u.val+1) u.pos) (u.val+1) i x k r.out
  first : Fee (firstPrice tr x order u i k r) ((tr.base (u.val+1)).book i).n
    (D1Wire.forked tr q ((tr.base (u.val+1)).state.hist.event i))
  space : Space (home tr x order (u.val+1) u.pos k).device k
    (D1Ring.personal tr (u.val+1) x).card

theorem run_report (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (hit : (tr.idx u).plan (tr.cmd u) = .receive x i)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x)
    (sched : Schedule tr x order (u.val+1))
    (born : Origin tr (u.val+1) i q) (k : ℕ) :
    ∃ r, Report p tr x order u q i k r := by
  have ok := checked p tr ordinary honest u.isLt sched (arrival tr hit).accepted k
  obtain ⟨r,eq,cost⟩ := ok.billed
  refine ⟨r,?_,?_,?_,price tr hit past sched born k cost,ok.space⟩
  · rw [execute,Station.process,commit tr hit past sched k,Option.map_some]
    exact congrArg (fun m ↦ some (home tr x order (u.val+1) u.pos k,m)) eq
  · rw [cost.output]
    exact cost
  rw [cost.output]
  exact ok.answer

theorem report (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (hit : (tr.idx u).plan (tr.cmd u) = .receive x i)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x) :
    Prefix p tr (chronological tr) (u.val+1) u.pos ∧
      ∃ q, Origin tr (u.val+1) i q ∧ ∀ k, ∃ r, Report p tr x (chronological tr x) u q i k r := by
  obtain ⟨q,born⟩ := origin (tr := tr) u.isLt (arrival tr hit).seen
  exact ⟨assembled p tr ordinary honest u.isLt (canonical_schedule tr _) u.pos,
    q,born,run_report p tr ordinary honest hit past (scheduled tr x _) born⟩

end BeeKEMVariants.Dynamic.D1Access
