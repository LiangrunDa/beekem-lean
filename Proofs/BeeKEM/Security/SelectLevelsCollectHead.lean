module

public import Proofs.BeeKEM.Security.SelectLevelsCollectAge

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable {x : U} {p : P.PK} {e : Entry U P} {D : Data U Ω P n}
    {s t : Live.State U Ω P} {i l : Nat}

theorem newest {N : Network U P} {a : View}
    (issue : (N.msg i).fresh = some (x,p)) (has : i ∈ a) (last : ∀ j ∈ a, j ≤ i) :
    (N.issued a x).Nonempty ∧ p ∈ N.archive a x (.last 1) := by
  have src : N.Origin a x p (i+1) := .inr ⟨i,has,le_rfl,issue⟩
  obtain ⟨u,mem,_⟩ := Network.issued_origin src (Finset.Subset.refl _)
  refine ⟨⟨u,mem⟩,Network.archived_last src (Finset.Subset.refl _) ?_⟩
  have empty : (N.issued a x).filter (i+1 < ·) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨old,lt⟩ := Finset.mem_filter.mp hj
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp old).1 with rfl|hit
    · exact Nat.not_lt_zero _ lt
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hit
    exact lt.not_ge (Nat.succ_le_succ (last _ hv))
  simp [empty]

theorem fresh (post : Commit D s (.update x) t i l e) :
    ∃ p, e.msg.fresh = some (x,p) ∧ ((D.sample t).net.msg e.id).fresh = some (x,p) := by
  obtain ⟨g,a,legal,_,_,_,eq,rfl,rfl,rfl,rfl⟩ := post
  cases a with
  | update y τ =>
    obtain rfl := Request.update.inj eq
    have h : ((g.network (.update x τ)).msg g.rank).fresh = some (x,τ.key 0) := by
      rw [g.msg_new]
      simp [Action.send,Message.fresh]
    exact ⟨_,h,h⟩
  | _ => contradiction

theorem head_of_mem {X : Type} {l : List X} {p : X} (len : l.length ≤ 1) (mem : p ∈ l) :
    l.head? = some p := by
  rcases l with _|⟨a,_|⟨b,t⟩⟩
  · contradiction
  · simp only [List.mem_singleton] at mem
    exact congrArg some mem.symm
  · simp at len

theorem head (post : Commit D s (.update x) t i l e) (src : D.Sourced t)
    (pos : 0 < k) (key : e.msg.fresh = some (x,p)) :
    (D.snapshot t k x).held.head? = some (p,(D.keys t.seed).sk p) := by
  obtain ⟨r,h,issue⟩ := fresh post
  obtain rfl := (Prod.mk.inj (Option.some.inj (h.symm.trans key))).2
  obtain ⟨_,view⟩ := immediate post
  have has : e.id ∈ t.inbox x := view.symm ▸ Finset.mem_insert_self _ _
  have last : ∀ j ∈ t.inbox x, j ≤ e.id := by
    rw [view]
    intro j hj
    exact (Finset.mem_insert.mp hj).elim (fun eq ↦ eq.le) fun before ↦
      ((D.sample t).net.dag.ranked before).le
  obtain ⟨nonempty,mem⟩ := newest issue has last
  have single : (D.snapshot t 1 x).held.head? = some (r,(D.keys t.seed).sk r) := by
    apply head_of_mem (D.snapshot_bound t 1 x)
    rw [← src.keys]
    rcases t with ⟨seed,_|g⟩
    · exact (Finset.notMem_empty _ has).elim
    rw [D.snapshot_wallet _ _ _ g rfl nonempty,Network.wallet]
    exact List.mem_map.mpr ⟨_,mem,rfl⟩
  rw [Narrow.snapshot D _ _ (show 1 ≤ k from pos)] at single
  simpa only [List.head?_take,one_ne_zero,ite_false] using single

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
