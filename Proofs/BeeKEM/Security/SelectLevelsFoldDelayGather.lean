module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayRoute

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
open Target (Choice ViewState Required advance)

variable {P : Suite} {n m q : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {i : Choice m q} {w : ViewState (User m)}
    {a b : Strategy (User m) R} {r s : Request (User m)}

variable {A : Strategy (User m) (Response (User m) P n)}
    {g : Veil.Cache (User m) P} {p : Rule (User m)} {l : Collect.Bag P}
    {x : User m} {e : Nat}

variable (p : Rule (User m)) (fill : P.SK)

theorem gather_bound (ok : A.Within d) (l : Collect.Bag P) :
    (Reserve.gather p fill l A).Within (2*d) := by
  induction A generalizing d l with
  | stop => trivial
  | ask r next ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [Reserve.gather,Nat.mul_succ]
      intro y
      dsimp only
      split
      · exact (ih _ (ok _) l).mono (Nat.le_succ _)
      exact fun _ ↦ ih _ (ok _) _

theorem gather_quiet (ok : Quiet A) (l : Collect.Bag P) :
    Quiet (Reserve.gather p fill l A) := by
  induction A generalizing l with
  | stop => trivial
  | ask r next ih =>
    rw [Quiet] at ok
    rw [Reserve.gather,Quiet]
    refine ⟨ok.1,fun y ↦ ?_⟩
    dsimp only
    split
    · exact ih _ (ok.2 _) l
    exact ⟨fun _ _ eq ↦ (nomatch eq),fun _ ↦ ih _ (ok.2 _) _⟩

def start (m j : Nat) := m+1+2*j

def lift (i : Choice m q) : Choice m (Reserve.big m q) :=
  (i.1,Fin.castLE (Nat.succ_le_succ (Reserve.le_big m q)) i.2.1,
    Fin.castLE (Nat.succ_le_succ (Reserve.le_big m q)) i.2.2.1,
    ⟨start m i.2.2.2.val,by
      have := i.2.2.2.isLt
      unfold start Reserve.big
      omega⟩)

theorem paid_suffix (i : Choice m q) (j d : Nat) (le : j+(d+1) ≤ q+1)
    (eq : j = i.2.2.2.val) :
    2*d ≤ Reserve.big m q - (lift i).2.2.2.val := by
  simp only [lift,start,Reserve.big]
  omega

theorem available (old : Required i j w r) :
    Required (lift i) (lift i).2.2.2.val w r := by
  intro x c eq
  obtain ⟨on,fst,snd,third,_⟩ := old x c eq
  exact ⟨on,fst,snd,third,rfl⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay
