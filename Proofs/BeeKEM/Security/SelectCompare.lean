module

public import Proofs.BeeKEM.Security.SelectPrefix
public import Proofs.BeeKEM.Security.SelectBook

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (M : Mask m q) (hh : 0 < h) (fill : P.SK) {K : Keys P}
    (u : User m) (op : Nat) (t : Tree (User m) P) {x : Draw P m q h}

theorem compare (v : Valid K x) (perfect : t.Perfect)
    (good : 0 < op ∧ op ≤ q+1 ∧ t.depth < h)
    (inPool : ∀ l < t.depth, ∀ p ∈ layerPeers t u
      (tape hh (recoinAll M.allow x) (Repeated.slot q op)) l,
      p ∈ List.ofFn (prior (Repeated.slot q op) (table (recoinAll M.allow x)))) :
    let Q := check M (table x)
    let real := (t.plan K u (tape hh (recoinAll M.allow x) (Repeated.slot q op))).path
    let shadow := (Plain.clip q h (stage M hh fill x 0)).patch u op t
    (Gate.Pass Q op real → real = shadow) ∧ (¬ Gate.Pass Q op real → ¬ Gate.Pass Q op shadow) := by
  intro Q real shadow
  unfold real shadow
  have valid : Valid K (recoinAll M.allow x) := v
  rw [← Varying.patch_eq hh fill u op t valid perfect good.2.2.le inPool]
  simp only [Varying.clip, Wide.stage, Wide.machine, Wide.packet, Plain.clip, Plain.width,
    ite_eq_left good, stage, machine, packet, List.reverse_reverse, recoinAll_table]
  let i := Repeated.slot q op
  let ps := targets (table x) i u t
  let f := fun l : Fin h ↦ actual M x fill i (ps l) l
  let g := fun l : Fin h ↦ offered M hh x fill i (ps l) l
  have mem (l : Fin h) (lt : l.val < t.depth) :
      ∀ p ∈ ps l, p ∈ List.ofFn (prior i (table x)) := by
    have same : ps l = layerPeers t u (tape hh (recoinAll M.allow x) i) l.val :=
      targets_eq hh i u t (recoinAll M.allow x) l
    rw [same]
    exact inPool _ lt
  apply compare_prefix (f := f) (g := g)
  · intro l lt
    exact (actual_keys M x fill i (ps l) l (mem l lt)).trans
      (offered_keys M hh x fill i (ps l) l).symm
  · intro l lt ok
    unfold f at ok
    rw [actual_keys M x fill i (ps l) l (mem l lt)] at ok
    exact act_eq M hh x fill i (ps l) l (mem l lt) ok

end Proofs.BeeKEM.Security.Live.Wide.Select
