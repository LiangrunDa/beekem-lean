module

public import Proofs.BeeKEMVariants.D1.Index.ReadyScheduleBoot

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}
    {qs ps : List (Request U)} {p : Population U w r}

theorem old_round (main : Main g o) (new : Fresh g x) :
    ∃ h, Steps o g h 4 (previous o x (g.count o o)) ∧ h.count o o = g.count o o + 2 ∧ Main h o ∧ Pure g (g.inbox o) h (h.inbox o) ∧
      Old h (h.inbox o) o x (g.rank+2) ∧ h.index o x 2 = some (g.rank+2) ∧
       ∀ z, z ≠ o → z ≠ x → Still g h z := by
  have ne : o ≠ x := fun eq ↦ new.absent main.sub (main.inside _ (by simp [eq]))
  obtain ⟨t,H,put⟩ := enrol o main rfl (Finset.mem_singleton_self o) new (by simp) (Ne.symm ne)
  let f := t.publish (.update x)
  have tick : Publish o t (.update x) (.update x) := by
    apply Policy.update_iff.mpr
    rw [put.newcomer]
    exact put.front.inside _ (Finset.mem_insert_self ..)
  have next : Steps o t f 1 [.update x] := .publish tick
  have box : f.inbox o = H := (t.publish_other (.update x) ne).trans put.sponsor
  have front : Front f (f.inbox o) {x,o} := by rw [box]; exact put.front.rotate x
  obtain ⟨h,cut,inc,ext,last,_,quiet⟩ := leave front (by simp) (by simp) ne
  have chain : Pure t H f (f.inbox o) := by rw [box]; exact .same next.later _
  have one : t.count o x = 1 := by
    rw [put.count,ite_eq_right (Ne.symm ne),ite_eq_left rfl,fresh_count new (Ne.symm ne)]
  have idx : f.index o x 2 = some t.rank := by
    have hit : f.index o x (t.count o x + 1) = some t.rank := t.index_publish_new o (.update x)
    rwa [one] at hit
  have fixed : t.rank = g.rank + 2 := put.run.trace.rank
  rw [← fixed]
  refine ⟨h,(put.run.trans next).trans cut,?_,?_,put.mono.trans (chain.trans ext),?_,
    cut.later.index_stable idx,?_⟩
  · rw [inc,same_count next.later (box.trans put.sponsor.symm),put.count,
      ite_eq_left rfl,ite_eq_right ne]
  · simpa [Main,Ne.symm ne,ne] using last
  · apply Old.pure _ ext
    rw [box]
    have past : f.dag.past t.rank = H := (t.publish_past _).trans put.newcomer
    refine ⟨Finset.mem_insert_self ..,t.publish_event _,fun bad ↦ t.fresh (put.front.sub bad),
      past.le,?_⟩
    rw [DAG.atEvent,past]
    exact put.front.toScene.updated put.newcomer
  intro z zo zx
  exact ((put.still z zo zx).trans (Still.publish _ _ (.update x) zx (by nofun))).trans
    (quiet z zo zx)

end BeeKEMVariants.Dynamic.D1ReadySchedule
