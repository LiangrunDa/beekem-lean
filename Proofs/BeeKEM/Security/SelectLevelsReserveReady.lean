module

public import Proofs.BeeKEM.Security.SelectLevelsReserveProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}
variable {α : Type} [Policy U α]

variable {D : Data U Ω P n} {f : Transform Ω n} {k c : Nat}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Veil.Player U P n}
    {v u : Frame U Ω P n} {pre tail : List (Frame U Ω P n)}
    {x : U} {p : P.PK}

variable {d : α} {l : List P.PK}

def Saved (d : α) (p : P.PK) (v : Frame U Ω P n) :=
  ∃ x, probe d v.request v.answer.reply = some (x,p)

theorem advance_iff :
    p ∈ advance d l v.request v.answer.reply ↔ p ∈ l ∨ Saved d p v := by
  unfold advance Saved
  cases probe d v.request v.answer.reply with
  | none => simp
  | some pair =>
    rcases pair with ⟨x,y⟩
    simp [or_comm,eq_comm]

theorem saved (mem : v ∈ journal (D.derived f).game k ω w A) {i : Nat}
    (up : v.log = .update x i) (pos : 0 < i) (free : ¬ skip d x i)
    (eq : p = (D.tape ω.1 x i).key 0) : Saved d p v := by
  obtain ⟨y,got⟩ := (Uncached.collected_iff (c := 0) (p := p) mem).mpr ⟨x,i,up,pos,eq⟩
  have req := (Collect.trigger got).1
  rw [Frame.log,req] at up
  obtain ⟨rfl,rfl⟩ := Query.update.inj up
  have act := actual_probe (D := D) (f := f) (k := k) (ω := ω) (st := v.before)
    d v.request v.bit y p
  dsimp only at act
  unfold journal at mem
  dsimp only at mem
  rw [← frame_eq mem] at act
  exact ⟨y,act.mpr ⟨got,free⟩⟩

def Ready (d : α) (l : List P.PK) (vs : List (Frame U Ω P n)) :=
  ∀ pre v tail, vs = pre ++ v :: tail →
    ∀ p ∈ FirstKey.offered v.request v.answer.reply, p ∈ l ∨ ∃ u ∈ pre, Saved d p u

theorem ready_of (registered : ∀ x, D.initial ω.1 x ∈ l)
    (ok : Covers d k ((D.derived f).game.run A k w ω)) :
    Ready d l (journal (D.derived f).game k ω w A) := by
  let t := (D.derived f).game.run A k w ω
  have log := Timing.actual_derived D k ω w A f
  have time := D.timeline_derived k ω w f A
  intro pre v tail part p has
  obtain ⟨x,s,rec,held⟩ := (Uncached.offered_iff part).mp has
  have cut : t.log = pre.map Frame.log ++ .compromise x s :: tail.map Frame.log := by
    unfold t
    rw [← journal_log,part,List.map_append,List.map_cons,rec]
  have leak : Query.compromise x s ∈ t.log := cut.symm ▸ List.mem_append_right _ List.mem_cons_self
  rcases held with ⟨_,rfl⟩|⟨i,seen,up,kept,eq⟩
  · exact .inl (registered x)
  have pos := log.positive _ _ leak i seen
  have free := ok x s leak i seen up kept
  obtain ⟨_,clock⟩ := time _ _ _ _ cut
  have issued : Query.update x i ∈ pre.map Frame.log := by
    change Query.update x i ∈ t.log at up
    rw [cut,List.mem_append,List.mem_cons] at up
    exact up.resolve_right fun h ↦ (clock.inside i seen).not_ge
      (clock.later x i (h.resolve_left (fun eq ↦ nomatch eq)) pos).1
  obtain ⟨u,mem,hit⟩ := List.mem_map.mp issued
  exact .inr ⟨u,mem,saved (part.symm ▸ List.mem_append_left _ mem) hit pos free eq⟩

theorem ready {d : U → Nat} (registered : ∀ x, D.initial ω.1 x ∈ l)
    (ok : let t := (D.derived f).game.run A k w ω
      BeePred t.dag k t.log ∧ Timing.Asked t.log c ∧ tip t.dag t.log c = d) :
    Ready d l (journal (D.derived f).game k ω w A) := by
  apply ready_of registered
  rw [← ok.2.2]
  exact covers_tip (Timing.actual_derived D k ω w A f) ok.1 ok.2.1

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
