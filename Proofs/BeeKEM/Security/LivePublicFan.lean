module

public import Proofs.BeeKEM.Security.ReadTreeFan
public import Proofs.BeeKEM.Security.WideExportFresh

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

open MeasureTheory IdealSecret
open scoped ENNReal

variable {U Ω T : Type} {P : Suite} {n j d : Nat}

abbrev Play (U : Type) (P : Suite) (n : Nat) :=
  Strategy U (Controller.Reply n (Reply U P))

def Fan : Play U P n → Nat → Prop
  | .stop _, d => 1 ≤ d
  | .ask r next, d => ∀ y, ∃ b ≤ d,
      (∀ u c z, r = .challenge u c → y = .inr (some z) →
        ∃ a : Nat, a*b ≤ d ∧
          1 ≤ a * uniform n {w | next (.inr (some w)) = next (.inr (some z))}) ∧
      Fan (next y) b

def Branching (A : Game.Player U (Controller.Reply n (Reply U P))) (d : Nat) : Prop :=
  ∀ y, Fan (A y) d

variable (out : Root U P → Bits n)

theorem reading_fan (r : Request U) (a : Frame U P)
    (next : Controller.Reply n (Reply U P) → Play U P n)
    (rest : Play U P n → Program U P n T)
    (limit : Fan (.ask r next) d)
    (tail : ∀ y b, Fan (next y) b → ((rest (next y)).fill out).Fan (uniform n) b) :
    ((reading r j a fun y ↦ rest (next y)).fill out).Fan (uniform n) d := by
  have old (y) : ((rest (next y)).fill out).Fan (uniform n) d := by
    obtain ⟨b,le,_,ok⟩ := limit y
    exact (tail y b ok).mono le
  cases eq : a.reply with
  | inl => simp only [reading, eq]; exact old _
  | inr v =>
    cases v with
    | none => simp only [reading, eq]; exact old _
    | some p =>
      cases r with
      | challenge u c =>
        simp only [reading, eq, Program.fill, ReadTree.Fan]
        intro z
        obtain ⟨b,_,cost,ok⟩ := limit (.inr (some z))
        obtain ⟨a,le,many⟩ := cost u c z rfl rfl
        refine ⟨a,b,le,many.trans (mul_le_mul_right (measure_mono ?_) _),tail _ b ok⟩
        intro w eq'
        exact congrArg (fun x ↦ (rest x).fill out) eq'
      | _ =>
        simp only [reading, eq, Program.fill, ReadTree.Fan]
        exact old _

variable [DecidableEq U] (I : Inputs U P) (k : Nat)

theorem Inputs.script_fan {s : State U P} {save : Transcript U → T}
    {a : Play U P n} (limit : Fan a d) :
    ((I.script k s j save a).fill out).Fan (uniform n) d := by
  induction a generalizing d s j save with
  | stop => exact limit
  | ask r next ih =>
    rw [script]
    exact reading_fan out _ _ _ _ limit fun y _ h ↦ ih y h

theorem Inputs.tree_fan {A : Game.Player U (Controller.Reply n (Reply U P))}
    (limit : Branching A d) : ((I.tree A k).fill out).Fan (uniform n) d :=
  I.script_fan out k (limit _)

end Proofs.BeeKEM.Security.Live.Public
