module

public import Proofs.BeeKEM.Security.LiveAgreementObserveRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe

open Cost (Tick)
open IdealSecret SingleChallenge Wide.Select.Common.Pack

variable {U Ω R : Type} {P : Suite} {n k j q : Nat}

variable [DecidableEq U]

abbrev Probe (U : Type) := DAG → List (Query U) → Tick Bool

def look (check : Probe U) (v : State U) (r : Request U) : Tick Bool :=
  let y := step v r
  let a := check y.value.dag y.value.log
  ⟨a.value,a.steps + Cost.scanBound y.value.logRev.length 4 + 6 + y.steps⟩

def protect (check : Probe U) : Live.Monitor.Policy U R (State U) where
  boot _ := ⟨start,2⟩
  allow := look check
  step v r _ := step v r

theorem protect_tracks (R : Type) (check : Probe U) : Tracks (protect (R := R) check) :=
  ⟨fun _ ↦ rfl,fun _ _ _ ↦ rfl⟩

theorem Tracks.sized {F : Live.Monitor.Policy U R (State U)} (ok : Tracks F)
    {v : State U} {i : Nat} (h : F.Seen i v) : Sized v i := by
  induction h with
  | start => rw [ok.init]; exact sized_start
  | after _ _ _ ih => rw [ok.step]; exact ih.step _

variable {check : Probe U} {u : Nat}

def protectCharge (q u : Nat) := charge q u + 15

theorem protect_within (R : Type)
    (fast : ∀ g qs, qs.length ≤ q → Cost.ViewBound qs q → (check g qs).steps ≤ u) :
    (protect (R := R) check).Within q (protectCharge q u) := by
  constructor
  · intro _
    change 2 ≤ protectCharge q u
    unfold protectCharge
    omega
  · intro i s seen lt r
    have h := ((protect_tracks R check).sized seen).step r
    have len : (step s r).value.logRev.length ≤ q := by
      simpa only [State.log,List.length_reverse] using h.length.trans_le lt
    have price := fast (step s r).value.dag _ (h.length.trans_le lt) (fun x t mem ↦ (h.views x t mem).trans lt)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add price
      (Cost.scan_mono len (le_refl 4))) (by decide : 6 ≤ 15)) (le_refl 15)
  intro _ _ _ _ _ _ _
  exact Nat.le_add_left _ _

theorem protect_poly {q u : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u) :
    PolyBound (fun z ↦ protectCharge (q z) (u z)) :=
  (charge_poly pq pu).add (PolyBound.const 15)

theorem protect_pred (R : Type) (d q : Nat) :
    (protect (R := R) (fun g (qs : List (Query U)) ↦ Cost.check g d qs)).Within q
      (protectCharge q (Cost.checkBound q q)) :=
  protect_within R fun _ _ len views ↦ Cost.check_steps len views

open List

variable {D : Data U Ω P n} {f : Transform Ω n} {G : Machine U Ω P n}
  {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Game.Player U (Response U P n)}
  {st : Backend U Ω P} {a : Strategy U (Response U P n)} {v : State U}
  {pre tail : List (Frame U Ω P n)}

def Approved (check : Probe U) (v : State U) (fs : List (Frame U Ω P n)) : Prop :=
  ∀ pre, pre <+: fs → pre ≠ [] →
    let x := (run v (pre.map Frame.request)).value
    (check x.dag x.log).value = true

theorem approved_nil :
    Approved (Ω := Ω) (P := P) (n := n) check v [] := by
  intro pre sub ne
  exact (ne (List.prefix_nil.mp sub)).elim

theorem approved_cons {p : Frame U Ω P n} :
    Approved check v (p :: tail) ↔ (look check v p.request).value = true ∧
      Approved check (step v p.request).value tail := by
  constructor
  · intro h
    refine ⟨h [p] (List.singleton_prefix_cons_iff.mpr rfl) (List.cons_ne_nil _ _),?_⟩
    exact fun pre sub _ ↦ h (p :: pre) (List.cons_prefix_cons.mpr ⟨rfl,sub⟩) (List.cons_ne_nil _ _)
  rintro ⟨go,h⟩ pre sub ne
  obtain ⟨rest,rfl,sub'⟩ := (List.prefix_cons_iff.mp sub).resolve_left ne
  by_cases e : rest = []
  · subst rest
    exact go
  exact h rest sub' e

theorem approved_guard (b : Bool) :
    Approved check v (frames G k ω w j st ((protect check).guard b v a)) := by
  induction a generalizing st j v with
  | stop => exact approved_nil
  | ask r next ih =>
    rw [Live.Monitor.Policy.guard]
    split
    · rename_i go
      rw [frames,approved_cons]
      exact ⟨go,ih _⟩
    exact approved_nil

theorem equal_guard (b : Bool) (ok : Approved check v (frames G k ω w j st a)) :
    G.execute k ω w j st ((protect check).guard b v a) = G.execute k ω w j st a := by
  induction a generalizing st j v with
  | stop => rfl
  | ask r next ih =>
    rw [frames,approved_cons] at ok
    have go : ((protect (R := Response U P n) check).allow v r).value = true := ok.1
    rw [Live.Monitor.Policy.guard,ite_eq_left go,Game.execute,Game.execute]
    exact congrArg (fun t : Transcript U ↦ t.record r (G.call k ω st r (resulting r (w j))))
      (ih _ ok.2)

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Game.Player U (Response U P n))
    (check : Probe U) (b : Bool)

theorem approved_iff :
    Approved check start (journal (D.derived f).game k ω w A) ↔
      ∀ front, front <+: ((D.derived f).game.run A k w ω).log → front ≠ [] →
        (check (replay front) front).value = true := by
  rw [← journal_log]
  constructor
  · intro ok front sub ne
    obtain ⟨before,partOf,rfl⟩ := List.prefix_map_iff.mp sub
    have tested := ok before partOf (by rintro rfl; exact ne rfl)
    obtain ⟨after,part⟩ := partOf
    obtain ⟨logEq,graphEq⟩ := replay_prefix part.symm
    dsimp only at tested
    rwa [graphEq,logEq] at tested
  intro ok before sub ne
  have tested := ok (before.map Frame.log) (List.prefix_map_iff.mpr ⟨before,sub,rfl⟩)
    (fun eq ↦ ne (List.map_eq_nil_iff.mp eq))
  obtain ⟨after,part⟩ := sub
  obtain ⟨logEq,graphEq⟩ := replay_prefix part.symm
  dsimp only
  rwa [graphEq,logEq]

theorem protect_prefix :
    ∀ front, front <+: ((D.derived f).game.run ((protect check).apply b A) k w ω).log →
      front ≠ [] → (check (replay front) front).value = true := by
  apply (approved_iff D f k ω w _ check).mp
  exact approved_guard (G := (D.derived f).game) (k := k) (ω := ω) (w := w)
    (j := 0) (st := ((D.derived f).game.init k ω).1) (v := start)
    (a := A ((D.derived f).game.init k ω).2) b

theorem protect_run (empty : (check (start (U := U)).dag []).value = true) :
    let t := (D.derived f).game.run ((protect check).apply b A) k w ω
    (check t.dag t.log).value = true := by
  dsimp only
  rw [replay_derived D k ω w _ f]
  by_cases e : ((D.derived f).game.run ((protect check).apply b A) k w ω).log = []
  · rw [e]
    exact empty
  exact protect_prefix D f k ω w A check b _ (List.prefix_refl _) e

theorem protect_iff :
    (D.derived f).game.run ((protect check).apply b A) k w ω =
        (D.derived f).game.run A k w ω ↔
      ∀ front, front <+: ((D.derived f).game.run A k w ω).log → front ≠ [] →
        (check (replay front) front).value = true := by
  constructor
  · intro h
    rw [← h]
    exact protect_prefix D f k ω w A check b
  intro h
  exact equal_guard (G := (D.derived f).game) (k := k) (ω := ω) (w := w)
    (j := 0) (st := ((D.derived f).game.init k ω).1) (v := start)
    (a := A ((D.derived f).game.init k ω).2) b ((approved_iff D f k ω w A check).mpr h)

end Observe

end Proofs.BeeKEM.Security.Live.Agreement
