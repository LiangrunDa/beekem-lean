module

public import Proofs.BeeKEM.Security.SelectLevelsAdvancePadding

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Instant (Exact Strict PrivateTips)
open Collect (Bag)

abbrev Packet (U : Type) (P : Suite) (n : Nat) := Response U P n × Bag P
abbrev Player (U : Type) (P : Suite) (n : Nat) := Game.Player U (Packet U P n)

def clean (r : Request U) := Veil.send (Veil.quiet U) 0 r

theorem ordinary (r : Request U) (x : U) : clean r ≠ .compromise x := by
  cases r <;> simp [clean,Veil.send,Veil.quiet]

theorem clean_eq {r : Request U} (no : ∀ x, r ≠ .compromise x) : clean r = r := by
  cases r with
  | compromise x => exact (no x rfl).elim
  | _ => rfl

section
variable (p : Instant.Rule U) (sk : P.PK → P.SK)

def payment (r : Request U) (y : Response U P n) : Bag P :=
  (Reserve.probe p r y).toList.map fun a ↦ (a.2,sk a.2)

theorem single (r : Request U) (y : Response U P n) : (payment p sk r y).length ≤ 1 := by
  unfold payment
  cases Reserve.probe p r y <;> simp

def deliver : Strategy U (Packet U P n) → Strategy U (Response U P n)
  | .stop b => .stop b
  | .ask r next => .ask (clean r) fun y ↦ deliver (next (y,payment p sk (clean r) y))

def Closed {Y : Type} : Strategy U Y → Prop
  | .stop _ => True
  | .ask r next => (∀ x, r ≠ .compromise x) ∧ ∀ y, Closed (next y)

theorem closed (s : Strategy U (Packet U P n)) : Closed (deliver p sk s) := by
  induction s with
  | stop => trivial
  | ask r next ih => exact ⟨ordinary r,fun _ ↦ ih _⟩

theorem bounded {s : Strategy U (Packet U P n)} (bound : s.Within q) :
    (deliver p sk s).Within q := by
  induction s generalizing q with
  | stop => trivial
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q => exact fun _ ↦ ih _ (bound _)

theorem log_closed {V Y W : Type} (G : Game U W V Y) (k : Nat) (w : Nat → Bool)
    (ω : W) (j : Nat) (st : V) {s : Strategy U Y} (ok : Closed s)
    (x : U) (v : View) :
    Query.compromise x v ∉ (G.execute k ω w j st s).log := by
  induction s generalizing j st with
  | stop => exact List.not_mem_nil
  | ask r next ih =>
    rw [Game.execute,Transcript.record]
    intro hit
    rcases List.mem_cons.mp hit with here|later
    · exact ok.1 x (Instant.record_leak.mp here).1
    exact ih _ _ _ (ok.2 _) later

end

variable (D : Data (User m) Ω P n) (f : Transform Ω n) (p : Instant.Rule (User m))
    (A : Player (User m) P n) (seed : Ω)

def feed : Veil.Player (User m) P n :=
  fun y ↦ deliver p (D.keys seed).sk (A (y,(Instant.initial D seed).reverse))

def run (w : Nat → Bool) (ω : Coins Ω (Bits n)) :=
  (D.derived f).game.run (feed D p A ω.1) 1 w ω

theorem no_reads (w : Nat → Bool) (ω : Coins Ω (Bits n)) (x : User m) (v : View) :
    Query.compromise x v ∉ (run D f p A w ω).log :=
  log_closed (D.derived f).game 1 w ω 0 _ (closed _ _ _) x v

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt
