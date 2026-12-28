module

public import Proofs.BeeKEM.Security.CommonPackRotationSeed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation

open Live.Wave Live.Growing

variable {U : Type} [DecidableEq U] {P : Suite} {e : Nat} {us : List U}
    {g : Public.Group U P} {count : U → Nat} {spent : Finset (U × Nat)} {r : Row U}

def send (I : Public.Inputs U P) (g : Public.Group U P) (us : List U) (r : Row U) :=
  posted g r.author (Round.message I g r.author) (us.erase r.author)

namespace Sync

variable (h : Sync us count e g spent) (mem : r.author ∈ us) (I : Public.Inputs U P)
include h mem

local notation "p" => Round.post I g r.author

theorem full : (p).net.dag.atEvent g.rank = (p).seen :=
  congrArg (insert g.rank) ((show (p).net.dag.past g.rank = g.inbox r.author from
    parents_new _ _ _).trans (h.same _ mem))

theorem active (x : U) (hx : x ∈ us) :
    ((p).net.materialize (p).seen).Member x := by
  have pastNew : (p).net.dag.past g.rank = g.seen :=
    (parents_new _ _ _).trans (h.same _ mem)
  have eq : (p).net.msg g.rank = Round.message I g r.author := ite_eq_left rfl
  have old : (p).net.materialize g.seen = g.net.materialize g.seen :=
    (g.unchanged r.author (Round.message I g r.author)).materialize
  rw [← h.full mem I,Network.at_event,eq,pastNew,old]
  exact (Syntax.apply_member _ _ _).mpr ⟨.inl (h.member x hx),fun h ↦ h⟩

theorem ready (x : U) (hx : x ∈ us.erase r.author) :
    (p).ready x g.rank = true := by
  obtain ⟨ne,inside⟩ := h.distinct.mem_erase_iff.mp hx
  have held : (p).inbox x = g.seen := (show (p).inbox x = g.inbox x from ite_eq_right ne).trans
    (h.same x inside)
  have merged : (p).merge x g.rank x = (p).seen := by
    rw [Public.Group.merge,ite_eq_left rfl,h.full mem I,Finset.union_eq_right.mpr ((p).sub _)]
  have fresh : g.rank ∉ (p).inbox x := by rw [held]; exact nextId_fresh _
  have parents : (p).net.dag.past g.rank ⊆ (p).inbox x := by
    rw [held]
    exact (show (p).net.dag.past g.rank = g.inbox r.author from parents_new _ _ _) ▸ g.sub _
  rw [Public.Group.ready,merged,Option.isSome_iff_exists.mpr (h.active mem I x inside),
    decide_eq_true fresh,decide_eq_true parents]
  rfl

theorem next : Sync us (r.bump count) (e+1) (send I g us r) (r.used spent count) := by
  unfold send
  refine ⟨h.toLine.next (h.same _ mem) _ _,h.distinct,?_,?_,?_,?_⟩
  · intro x hx
    rw [posted.net,posted.seen]
    exact h.active mem I x hx
  · intro x hx
    rw [posted.inbox,posted.seen]
    dsimp only
    by_cases own : x = r.author
    · subst x
      have skip : r.author ∉ us.erase r.author := fun bad ↦ (h.distinct.mem_erase_iff.mp bad).1 rfl
      rw [ite_eq_right skip]
      change g.advance r.author r.author = _
      rw [Public.Group.advance,ite_eq_left rfl,h.same _ mem]
    · have inside : x ∈ us.erase r.author := h.distinct.mem_erase_iff.mpr ⟨own,hx⟩
      rw [ite_eq_left inside]
      change (p).inbox x ∪ (p).net.dag.atEvent g.rank = (p).seen
      rw [h.full mem I,Finset.union_eq_right.mpr ((p).sub _)]
  · intro x
    rw [posted.count,Row.bump]
    split
    · subst x
      rw [Public.Group.count_new,h.counts]
    · rw [other_count ‹_›,h.counts]
  · intro x c seen
    have prev (old : (x,c) ∈ spent) : c ≤ r.bump count x := by
      have le := h.covered _ _ old
      rw [Row.bump]
      split <;> omega
    rw [Row.used] at seen
    split at seen
    · rcases Finset.mem_insert.mp seen with eq | old
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        rw [Row.bump,ite_eq_left rfl]
      exact prev old
    exact prev seen

theorem run (k : Nat) :
    Run I k (some g,spent) (r.request us count)
      (some (send I g us r),r.used spent count) (r.log us count e) := by
  have self : (g.tree r.author).Member r.author := by
    rw [Public.Group.tree,h.same _ mem]
    exact h.member _ mem
  let c := count r.author + 1
  have number : g.count r.author + 1 = c := congrArg Nat.succ (h.counts _)
  have free : (r.author,c) ∉ spent := fun seen ↦ Nat.not_succ_le_self _ (h.covered _ _ seen)
  have pre : Run I k (some g,spent) (if r.leaked then [.compromise r.author] else [])
      (some g,spent) (if r.leaked then [.compromise r.author (past e)] else []) := by
    split
    · rw [← h.seen,← h.same _ mem]
      exact Run.one rfl rfl
    exact Run.nil ..
  have mid : Run I k (some g,spent)
      (if r.asked then Growing.request r.author c else [.update r.author])
      (some (p),r.used spent count)
      (if r.asked then receipt r.author c e else [.update r.author e]) := by
    rw [← h.rank,Row.used]
    split
    · exact Growing.query I k spent self number free
    exact Growing.update I k spent self
  have idx : (p).index r.author c = some g.rank := number ▸ g.index_new r.author _
  have post := spread.run I k (r.used spent count)
    (show g.rank ∈ (p).seen from Finset.mem_insert_self _ _) idx
    (h.distinct.erase _) (h.ready mem I)
  exact pre.append (mid.append post)

end Sync

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation
