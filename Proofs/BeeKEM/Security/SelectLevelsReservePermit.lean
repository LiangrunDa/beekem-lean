module

public import Proofs.BeeKEM.Security.SelectLevelsReserveTip

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Finset

variable {g : DAG} {qs : List (Query (User m))} {c e : Nat} {x : User m}

def Permitted (g : DAG) (qs : List (Query (User m))) (c : Nat) (x : User m) (e : Nat) :=
  FSU g 1 qs c x e ∨ PCS g qs c x e ∨ CFS g 1 qs c x e

theorem permitted_iff (log : Timing.EntryLog g qs) (pos : 0 < e)
    (up : Query.update x e ∈ qs) :
    Permitted g qs c x e ↔ e ≠ tip g qs c x := by
  rw [Ne,eq_tip pos up]
  constructor
  · rintro (fs|⟨d,rot,early,seen⟩|⟨_,_,_,_,_,together⟩) last
    · exact g.not_past c (before_of_before_at fs.before last.1)
    · exact (g.ranked early).not_ge (last.2 d seen rot)
    exact (mem_insert.mp last.1).elim (Ne.symm together.1) together.2.2
  intro missing
  by_cases prior : e ∈ g.atEvent c
  · have later : ∃ d ∈ g.atEvent c, Query.update x d ∈ qs ∧ e < d := by
      by_contra no
      exact missing ⟨prior,fun d h r ↦ le_of_not_gt fun lt ↦ no ⟨d,h,r,lt⟩⟩
    obtain ⟨d,seen,rot,lt⟩ := later
    have before := (log.ordered x e d pos (pos.trans lt) up rot).resolve_right
      (fun h ↦ lt.not_ge ((mem_insert.mp h).elim Eq.le (fun h ↦ (g.ranked h).le)))
    exact .inr (.inl ⟨d,rot,(mem_insert.mp before).resolve_left lt.ne,seen⟩)
  have chain : UpdateChain g qs x (fun _ : Fin 1 ↦ e) :=
    ⟨fun _ ↦ up,fun {i j} h ↦ (lt_irrefl _ ((Subsingleton.elim i j) ▸ h : i < i)).elim⟩
  by_cases past : c ∈ g.past e
  · exact .inl ⟨Nat.zero_lt_one,_,chain,past,mem_insert_self _ _⟩
  have together : Concurrent g c e := ⟨fun eq ↦ prior (eq ▸ mem_insert_self _ _),past,
    fun h ↦ prior (mem_insert_of_mem h)⟩
  exact .inr (.inr ⟨Nat.zero_lt_one,_,chain,mem_insert_self _ _,together,together⟩)

theorem immediate_iff (log : Timing.EntryLog g qs) (pos : 0 < e)
    (up : Query.update x e ∈ qs) :
    (∀ o ∈ ctou g qs (g.atEvent e), Permitted g qs c x o) ↔ e ≠ tip g qs c x := by
  rw [← permitted_iff log pos up]
  constructor
  · intro all
    have head : Head g (g.atEvent e) e :=
      ⟨mem_insert_self _ _,fun j mem late ↦ g.not_past e (before_of_before_at late mem)⟩
    exact all _ ⟨_,head,(latestAt_update head.1 ⟨x,up⟩).mpr rfl⟩
  intro yes o seen
  rwa [Collect.latest up seen]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
