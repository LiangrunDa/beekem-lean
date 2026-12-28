module

public import Proofs.BeeKEM.Security.PhaseLearningSteadyRoster
public import Proofs.BeeKEM.Security.PhaseIntegral

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open IdealSecret Wide Wide.Select Wide.Select.Common.Pack

variable {m q : Nat} {s i j : Wide.Slot q} {t v : Transcript (User m)}
    {b : User m}

structure Steady (q : Nat) (t v : Transcript (User m)) : Prop where
  paired : Journey.Paired 1 t v
  left : Ground t
  right : Ground v
  needed : ∀ i : Wide.Slot q, Needed t i ↔ Needed v i
  before : ∀ i : Wide.Slot q, Needed t i → Quiet t i

namespace Steady

theorem of_counts (paired : Journey.Paired 1 t v) (left : Ground t) (right : Ground v)
    (h : challengeCount t.log ≤ 1) (g : challengeCount v.log ≤ 1) : Steady q t v := by
  have transfer {x y : Transcript (User m)} (p : Journey.Paired 1 x y)
      (l : Ground x) (r : Ground y) (short : challengeCount x.log ≤ 1) (a : Wide.Slot q) :
      Needed x a → Needed y a := by
    rintro ⟨⟨u,c,on,ask⟩,up⟩
    have eq := p.equal (s := a) (p.quiet short ask)
    exact ⟨⟨u,c,on,p.transfer short ask⟩, eq.published l r up⟩
  refine ⟨paired,left,right,fun a ↦ ⟨transfer paired left right h a,
    transfer paired.symm right left g a⟩,?_⟩
  rintro a ⟨⟨u,c,on,ask⟩,up⟩
  exact paired.quiet h ask

variable (h : Steady q t v)
include h

theorem symm : Steady q v t := by
  refine ⟨h.paired.symm,h.right,h.left,fun a ↦ (h.needed a).symm,?_⟩
  intro a hit
  have yes := h.before a ((h.needed a).mpr hit)
  rw [Quiet,← (h.paired.equal yes).log]
  exact yes

theorem equal_at (quiet : Quiet t s ∨ Quiet v s) : EqualAt t v s :=
  quiet.elim h.paired.equal (fun hq ↦ (h.paired.symm.equal hq).symm)

theorem through_of_no (quiet : Quiet t s ∨ Quiet v s) :
    throughRow s t.log = throughRow s v.log := (h.equal_at quiet).log

theorem initial_iff (quiet : Quiet t s ∨ Quiet v s) :
    RosterInitial t.dag t.log s b ↔ RosterInitial v.dag v.log s b :=
  ⟨(h.equal_at quiet).initial h.left h.right,(h.equal_at quiet).symm.initial h.right h.left⟩

theorem row_iff (quiet : Quiet t s ∨ Quiet v s) :
    RosterRow t.dag t.log s j ↔ RosterRow v.dag v.log s j :=
  ⟨(h.equal_at quiet).row h.left h.right,(h.equal_at quiet).symm.row h.right h.left⟩

theorem path (quiet : Quiet t i) (p : RosterDepends t.dag t.log i j) :
    Quiet t j ∧ RosterDepends v.dag v.log i j := by
  induction p with
  | refl => exact ⟨quiet,.refl⟩
  | tail _ edge ih =>
    exact ⟨h.paired.earlier ih.1 edge.lt.le,ih.2.tail ((h.row_iff (.inl ih.1)).mp edge)⟩

theorem marked (on : (least q t).row s = true) : Quiet t s ∧ (least q v).row s = true := by
  obtain ⟨a,ask,more⟩ := Learning.row_iff.mp on
  obtain ⟨empty,path⟩ := h.path (h.before _ ask) (rosterLeast_row.mp more)
  exact ⟨empty,Learning.row_iff.mpr ⟨a,(h.needed a).mp ask,rosterLeast_row.mpr path⟩⟩

theorem clear (on : (least q t).row s = true) : Quiet t s := (h.marked on).1

theorem through_of_mark (on : (least q t).row s = true) :
    throughRow s t.log = throughRow s v.log := h.through_of_no (.inl (h.clear on))

theorem registered (on : (least q t).initial b = true) : (least q v).initial b = true := by
  obtain ⟨a,ask,more⟩ := Learning.initial_iff.mp on
  obtain ⟨d,p,src⟩ := rosterLeast_initial.mp more
  obtain ⟨quiet,path⟩ := h.path (h.before _ ask) p
  exact Learning.initial_iff.mpr ⟨a,(h.needed a).mp ask,rosterLeast_initial.mpr
    ⟨d,path,(h.initial_iff (.inl quiet)).mp src⟩⟩

theorem least_eq : least q t = least q v :=
  congrArg₂ Mask.mk (funext fun _ ↦ Bool.eq_iff_iff.mpr ⟨h.registered,h.symm.registered⟩)
    (funext fun _ ↦ Bool.eq_iff_iff.mpr ⟨fun yes ↦ (h.marked yes).2,
      fun yes ↦ (h.symm.marked yes).2⟩)

end Steady

variable {Ω : Type} {P : Suite} {n : Nat}
    (D : Data (User m) Ω P n) (f : Transform Ω n)
    (A : Phase.Player (User m) P n) (k : Nat) (w : Nat → Bool)
    (x : Ω) (y z : Nat → Bits n)

theorem steady (budget : (D.derived f).game.HybridBudget A k 1) :
    Steady q (Public.visible ((D.derived f).game.run A k w (x,y)))
      (Public.visible ((D.derived f).game.run A k w (x,z))) :=
  Steady.of_counts (Journey.paired_derived k w y z D f x A)
    (Ground.derived D f A k w (x,y)) (Ground.derived D f A k w (x,z))
    (budget w (x,y)) (budget w (x,z))

theorem steady_player {lo hi : Nat} (p : Fin lo → Bits n) (width : hi-lo ≤ 1) :
    Steady q (Public.visible ((D.derived f).game.run (player k hi p A) k w (x,y)))
      (Public.visible ((D.derived f).game.run (player k hi p A) k w (x,z))) :=
  steady D f _ k w x y z fun a ω ↦ (budget _ k hi p A k a ω).trans width

theorem steady_stage {Q N : Nat} (J : Partition Q N) (d : Seed n N Q)
    (thin : ∀ i, J.right i - J.left i ≤ 1) :
    Steady q (Public.visible ((D.derived f).game.run (stage J k d A) k w (x,y)))
      (Public.visible ((D.derived f).game.run (stage J k d A) k w (x,z))) :=
  steady_player D f A k w x y z _ (thin (ticket n N Q d).1)

theorem steady_single {r : Nat} (d : Seed n (r+1) (r+1)) :
    Steady q (Public.visible ((D.derived f).game.run
      (stage (Partition.singles r) k d A) k w (x,y)))
      (Public.visible ((D.derived f).game.run
        (stage (Partition.singles r) k d A) k w (x,z))) :=
  steady_stage D f A k w x y z (Partition.singles r) d
    (fun i ↦ by simp [Partition.right,Partition.left,Partition.singles])

end Proofs.BeeKEM.Security.Live.Phase.Learning
