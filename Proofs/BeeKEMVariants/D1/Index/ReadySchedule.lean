module

public import Proofs.BeeKEMVariants.D1.Index.ReadyScheduleFields

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

structure Certificate (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k)
    (result : Batch (User d k)) : Prop where
  literal : result.out = preprocess d k ++ write d k y ++ [positive d k y f]
  accepted : Accepted (Ledger.init (population d k).root) result.out
  ready : Ledger.plan (beforeQuery d k y) (positive d k y f) =
    .receive (recipient d k) (number (w := 2*d) (row f (y ∘ f)))
  agree : ∀ z, Ledger.plan (beforeQuery d k z) (positive d k y f) =
    .receive (recipient d k) (number (w := 2*d) (row f (y ∘ f))) ↔ ∀ j, z (f j) = y (f j)
  fields : Short (maxField d k) result.out
  size : result.out.length ≤ 3+13*d+(13+k)*columns d k
  events : (execute (population d k) result.out).hist.seen.card = 1+8*d+7*columns d k
  small : ∀ init, List.IsPrefix init result.out → Small (execute (population d k) init).hist
  preparation : (warm d k).frames ≤ budget d k
  input : (feed d k y).frames = 2*d+2
  query : (askAt d k f (y ∘ f)).frames = 3*k+5
  total : result.frames ≤ totalBudget d k

theorem certificate (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) :
    Certificate d k y f (generate d k y f) := by
  obtain ⟨accepted,ready⟩ := yes d k y f
  obtain ⟨_,_,size,count,small⟩ := lengths d k y f (y ∘ f)
  have eq := generate_eq d k y f
  refine ⟨eq,?_,ready,fun z ↦ positive_iff d k y z f,?_,?_,?_,?_,warm_bound d k,
    (feed_spec d k y).2.2,(askAt_spec d k f (y ∘ f)).2,generate_bound d k y f⟩
  · rwa [eq]
  · rw [eq]
    exact bounded d k y f (y ∘ f)
  · rw [eq]
    exact size
  · rw [eq]
    exact count
  rw [eq]
  exact small

end BeeKEMVariants.Dynamic.D1ReadySchedule
