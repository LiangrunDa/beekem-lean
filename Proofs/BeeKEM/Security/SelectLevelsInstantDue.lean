module

public import Proofs.BeeKEM.Security.SelectLevelsInstantAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Reserve (Policy skip)

variable (p : Rule U) (D : Data U Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (st : Backend U Ω P) (b : Bool) (r : Request U) (x : U)

theorem probe_iff (pk : P.PK) :
    let a := (D.derived f).game.call 1 ω st r (resulting r b)
    Reserve.probe p r a.reply = some (x,pk) ↔
      r = .update x ∧ 0 < a.op ∧ p x a.op = false ∧ pk = (D.tape st.1.1.seed x a.op).key 0 := by
  dsimp only
  apply (Reserve.actual_probe (D := D) (f := f) (ω := ω) (k := 1) (st := st) p r b x pk).trans
  cases r with
  | update y =>
    let a := (D.transition 1 st.1.1 (.update y)).answer
    change (Collect.probe (n := n) 0 (.update y) (.inl a.reply) = some (x,pk) ∧
      ¬ p x a.op = true) ↔ Request.update y = .update x ∧ 0 < a.op ∧
        p x a.op = false ∧ pk = (D.tape st.1.1.seed x a.op).key 0
    rw [Uncached.probe_update D 0 1 st.1.1 y]
    by_cases h : 0 < a.op
    · rw [ite_eq_left h]
      by_cases eq : y = x
      · subst y
        simp only [Option.some.injEq,Prod.mk.injEq,true_and,h,Bool.not_eq_true]
        exact ⟨fun ⟨eq,bit⟩ ↦ ⟨bit,eq.symm⟩,fun ⟨bit,eq⟩ ↦ ⟨eq.symm,bit⟩⟩
      simp [eq]
    rw [ite_eq_right h]
    simp [h]
  | _ => simp [Collect.probe]

theorem pending_iff :
    let a := (D.derived f).game.call 1 ω st r (resulting r b)
    pending p r a.reply = some x ↔ r = .update x ∧ 0 < a.op ∧ p x a.op = false := by
  intro a
  rw [pending,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨u,pk⟩,eq,rfl⟩
    exact ((probe_iff p D f ω st b r u pk).mp eq).imp_right fun h ↦ ⟨h.1,h.2.1⟩
  rintro ⟨t,h,skip⟩
  exact ⟨⟨x,(D.tape st.1.1.seed x a.op).key 0⟩,
    (probe_iff p D f ω st b r x _).mpr ⟨t,h,skip,rfl⟩,rfl⟩

theorem after_update (w : Nat → Bool) (j : Nat) (s : Strategy U (Response U P n)) :
    let G := (D.derived f).game
    let a := G.call 1 ω st r (resulting r b)
    pending p r a.reply = some x →
      a.state.1.1.inbox x = (G.execute 1 ω w j a.state s).dag.atEvent a.op := by
  dsimp only
  intro due
  obtain ⟨rfl,u,e,got,_⟩ := triggered due
  have post := commit_call (D := D) (f := f) (ω := ω) (st := st) (k := 1) (.update x) b got
  obtain ⟨mem,eq⟩ := Collect.immediate post
  rw [post.serial.2.1,Collect.preserved D f 1 ω w _ j s mem]
  exact eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant
