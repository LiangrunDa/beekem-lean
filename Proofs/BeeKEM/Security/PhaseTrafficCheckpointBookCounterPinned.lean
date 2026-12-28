module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Pinned

section One

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

open Private.Window
open Agreement.Observe.Windows (latest_pre)

def End (b : Fin (q+2)) (qs : List (Query (User m))) : Prop :=
  (b = 0 ∧ ¬∃ i : Wide.Slot q, Targets (Common.all m) qs i) ∨
    ∃ hi : Wide.Slot q, b = hi.succ ∧ Recovery.Fixed.Anchor hi qs

theorem last {K : Suite} {Ω : Type} {n : Nat} {col : Fin (q+2)}
    (D : Data (User m) Ω K n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player K n m) (a : Nat)
    (ok : Schedule F early (Public.visible ((D.derived f).game.run A k w ω)))
    (keep : End col ((D.derived f).game.run A k w ω).log) :
    Between F a (table q early) col
      (Last.front a (Public.visible ((D.derived f).game.run A k w ω))) := by
  let t := Public.visible ((D.derived f).game.run A k w ω)
  let B := Agreement.Observe.Windows.Only.player a A
  let v := Public.visible ((D.derived f).game.run B k w ω)
  have eq : v = Last.front a t := Last.front_eq D f k ω w A a
  have sub : v.log <+: t.log := by rw [eq]; exact latest_pre a t.log
  have safe : BeePred v.dag a v.log := eq.symm ▸ Last.front_safe a t
  rw [← eq]
  rcases keep with ⟨rfl,empty⟩ | ⟨hi,rfl,anchor⟩
  · refine of_valid ?_
    change ValidMask (Common.all m) a v _
    rw [blank]
    exact Common.Interval.valid_of_empty fun ⟨i,hit⟩ ↦ empty ⟨i,target_later sub hit⟩
  have vr := Learning.Replayed.derived D f B k w ω.1 ω.2
  have earlier := ok.shorten vr (Learning.Replayed.derived D f A k w ω.1 ω.2)
    (Timing.actual_derived D k ω w A f) (Opening.chronology D f A k w ω) sub
  have hiMax : Common.Interval.Latest (Common.all m) v.log hi := by
    rw [eq]
    exact anchor.latest a
  exact earlier.latest vr (Truth.derived D f B k w ω).log safe hiMax

end One

open Private.Window
open Sampling (Setup)
open Private (Original Tagged rawPlayer flexPlayer count protocol)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat}
    {σ : Nat → Type} {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q} {A : Original P bits m σ r}
    {T : Tagged P bits m q σ r}

variable {L : Nat → Nat}

abbrev Ends (q L : Nat → Nat) := Nat → ∀ z, Nat → Fin (L z) → Tick (Fin (q z+2))

def Limit (V : Ends q L) : Prop :=
  ∃ p, PolyBound p ∧ ∀ j z k s, 1 ≤ k → (V j z k s).steps ≤ p z

variable (E : Options.Choices m L) (V : Ends q L) {F : Flags m q} (R : Programs F)

def direct (j z k : Nat) : Online (m z) (q z) (L z) where
  initial s := (Options.rules q E j z k s).initial (V j z k s).value
  read s := (Options.rules q E j z k s).read (V j z k s).value

def command (j z k : Nat) : Routine (direct E V j z k) where
  initial s x :=
    let p := Options.compiled q E j z k s
    let u := V j z k s
    let a := p.value.initial u.value x
    ⟨a.value,p.steps+u.steps+a.steps+3⟩
  read s i xs :=
    let p := Options.compiled q E j z k s
    let u := V j z k s
    let a := p.value.read u.value i xs
    ⟨a.value,p.steps+u.steps+a.steps+3⟩
  initial_value s x := (Options.compiled q E j z k s).value.initial_value (V j z k s).value x
  read_value s i xs := (Options.compiled q E j z k s).value.read_value (V j z k s).value i xs

def book (pos : ∀ z, 0 < L z) : Book m q L (fun _ ↦ 2) where
  positive := pos
  rows := direct E V
  field := F
  routine j z k := ⟨command E V j z k,1⟩
  read := R

variable {E V R} {pos : ∀ z, 0 < L z}

theorem fast (pm : PolyBound m) (budget : Options.Budget E) (ends : Limit V) (run : Timely R) :
    (book E V R pos).Fast := by
  obtain ⟨a,pa,entry⟩ := Options.ready q pm budget
  obtain ⟨u,pu,stop⟩ := ends
  obtain ⟨p,pp,fit⟩ := run
  refine ⟨p,_,pp,((pa.add pu).add pa).add (PolyBound.const 3),?_⟩
  intro j z k hk
  refine ⟨show 1 ≤ a z + u z + a z + 3 by omega,(fit j z k hk).1,?_,(fit j z k hk).2⟩
  constructor
  · intro s x
    obtain ⟨init,prog⟩ := entry j z k s hk
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add init (stop j z k s hk)) (prog.initial (V j z k s).value x)) 3
  intro s i xs length view
  obtain ⟨init,prog⟩ := entry j z k s hk
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add init (stop j z k s hk)) (prog.read (V j z k s).value i xs length view)) 3

theorem all
    (good : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) ω,
      let t := Learning.Joint.run k (protocol S hh m q z) (f z) (X j.val z) ω false
      ∃ s, Between (F j.val z k) k (Options.rules q E j.val z k s)
        (V j.val z k s).value (Last.front k t)) :
    (book E V R pos).All hh S f r X := by
  intro z k hk le j ω
  obtain ⟨s,selected⟩ := good z k hk le j ω
  exact ⟨s,selected.initial,selected.row,selected.wallet⟩

end Pinned

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
