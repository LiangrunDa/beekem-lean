module

public import Proofs.BeeKEM.Security.SelectLevelsEndFilterActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.EndFilter

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
variable {U Y σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

def priced (F : Test U) (q u : Nat) :=
  ∀ t : Transcript U, t.log.length ≤ q → Cost.ViewBound t.log q → (F t).steps ≤ u

def price (q u v : Nat) := u + u + v + Cost.scanBound q 4 + 24

theorem price_poly {q u v : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u)
    (pv : PolyBound v) : PolyBound (fun z ↦ price (q z) (u z) (v z)) :=
  (((pu.add pu).add pv).add (Cost.scan_poly pq (PolyBound.const 4))).add (PolyBound.const 24)

variable {F : Test U} {C : Actor U Y σ}

theorem within (orig : C.Within q u) (budget : priced F q v) :
    (machine F C).Within q (price q u v) := by
  constructor
  · intro y
    have pay := orig.boot y
    change (C.boot y).steps + 4 ≤ _
    unfold price
    omega
  · intro i st seen le
    obtain ⟨old,size⟩ := reached seen
    have pay := orig.move i st.2 old le
    change (C.move st.2).steps + (output F st.1 (C.move st.2).value).steps + 3 ≤ _
    unfold price
    cases (C.move st.2).value with
    | inl b =>
      have len := size.length.trans_le le
      have views : Cost.ViewBound st.1.log q := fun x t mem ↦ (size.views x t mem).trans le
      have endCost := budget (snapshot st.1 b) len views
      have rev : st.1.logRev.length ≤ q := by simpa [Observe.State.log] using len
      have scan := Cost.scan_mono rev (le_refl 4)
      rw [output]
      dsimp only
      omega
    | inr => simp only [output]; omega
  intro i st req seen lt ask y
  have old := (reached seen).1
  have move := orig.move i st.2 old lt.le
  have resume := orig.resume i st.2 req old lt (sent ask) y
  change (C.move st.2).steps + (next st.1 (C.move st.2).value).steps +
    (C.resume st.2 y).steps + 6 ≤ _
  rw [sent ask,next]
  simp only [price,Observe.step]
  omega

def marked (F : Test (User m)) (A : Actor.Tagged P m n q σ) :
    Actor.Tagged P m n q (Observe.State (User m) × σ) :=
  fun ids ↦ ⟨machine F (A ids).value,(A ids).steps+2⟩

theorem select (F : Test (User m)) (A : Actor.Tagged P m n q σ) (ids : Slot q → P.PK) :
    Actor.select (marked F A) ids = wrap F (Actor.select A ids) :=
  realizes F (A ids).value _

theorem fits {A : Actor.Tagged P m n q σ} {F : Test (User m)} (orig : Actor.Fits A u)
    (budget : priced F (q+1) v) :
    Actor.Fits (marked F A) (price (q+1) u v) := by
  intro ids
  obtain ⟨left,right⟩ := orig ids
  refine ⟨?_,within right budget⟩
  change (A ids).steps + 2 ≤ _
  unfold price
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.EndFilter
