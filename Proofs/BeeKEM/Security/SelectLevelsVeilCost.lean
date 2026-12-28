module

public import Proofs.BeeKEM.Security.SelectLevelsVeilActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

def Paid (p : Plan U) (v : Nat) := ∀ d x, (p d x).steps ≤ v ∧ (p d x).value ≤ v

theorem quiet_paid (U : Type) : Paid (quiet U) 1 := fun _ _ ↦ ⟨le_rfl,Nat.zero_le _⟩

def price (q u v : Nat) := u + u + v + Cost.scanBound v 6 + Cost.scanBound q 12 + 40

theorem price_poly {q u v : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u)
    (pv : PolyBound v) : PolyBound (fun z ↦ price (q z) (u z) (v z)) :=
  (((((pu.add pu).add pv).add (Cost.scan_poly pv (PolyBound.const 6))).add
    (Cost.scan_poly pq (PolyBound.const 12))).add (PolyBound.const 40))

variable {p : Plan U} {C : Actor U (Response U P n) σ}

omit [DecidableEq U] in
theorem charge_le (paid : Paid p v) (d : Nat) (a : Bool ⊕ Request U) :
    charge p d a ≤ v + Cost.scanBound v 6 + 1 := by
  rcases a with _|r
  · exact Nat.succ_pos _
  cases r with
  | compromise x =>
    exact (Nat.add_le_add (paid d x).1 (Cost.scan_mono (paid d x).2 le_rfl)).trans (Nat.le_succ _)
  | _ => exact Nat.succ_pos _

theorem within (old : C.Within q u) (paid : Paid p v) :
    (machine p C).Within q (price q u v) := by
  constructor
  · intro y
    have t := old.boot y
    change (C.boot y).steps + 5 ≤ _
    unfold price
    omega
  · intro i st seen le
    have t := old.move i st.2.2 (reached seen).1 le
    have h := charge_le paid st.1 (C.move st.2.2).value
    simp only [machine,price]
    omega
  intro i st req seen lt ask y
  obtain ⟨r,go,_⟩ := sent ask
  obtain ⟨prior,id⟩ := reached seen
  have t := old.move i st.2.2 prior lt.le
  have b := old.resume i st.2.2 r prior lt go (pair p st.1 st.2.1 y (C.move st.2.2).value).2
  have h := charge_le paid st.1 (C.move st.2.2).value
  have scan := Cost.scan_mono (id.trans_le lt.le) (le_refl 12)
  simp only [machine,price]
  omega

def fee (q u v : Nat) := price q (EndFilter.price q u (Cost.checkBound q q)) v

theorem fee_poly {q u v : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u)
    (pv : PolyBound v) : PolyBound (fun z ↦ fee (q z) (u z) (v z)) :=
  price_poly pq (EndFilter.price_poly pq pu (Cost.check_poly pq pq)) pv

def protectedCode (p : Plan U) (k : Nat) (C : Actor U (Response U P n) σ) :=
  machine p (EndFilter.machine (test k) C)

theorem code (p : Plan U) (k : Nat) (C : Actor U (Response U P n) σ) (q : Nat) :
    (protectedCode p k C).player q = guard p k (C.player q) := by
  rw [protectedCode,realizes,EndFilter.realizes,guard]

theorem bound (old : C.Within q u) (paid : Paid p v) (k : Nat) :
    (protectedCode p k C).Within q (fee q u v) :=
  within (EndFilter.within old fun _ len views ↦ Cost.check_steps len views) paid

def tagged (p : Plan (User m)) (k : Nat) (T : Actor.Tagged P m n q σ) :=
  fun ids ↦ Tick.mk (protectedCode p k (T ids).value) ((T ids).steps+5)

theorem select (p : Plan (User m)) (k : Nat) (T : Actor.Tagged P m n q σ)
    (ids : Slot q → P.PK) :
    Actor.select (tagged p k T) ids = guard p k (Actor.select T ids) :=
  code _ _ _ _

theorem fits {T : Actor.Tagged P m n q σ} {p : Plan (User m)}
    (orig : Actor.Fits T u) (paid : Paid p v) (k : Nat) :
    Actor.Fits (tagged p k T) (fee (q+1) u v) := by
  intro ids
  obtain ⟨s,t⟩ := orig ids
  refine ⟨?_,bound t paid k⟩
  change (T ids).steps+5 ≤ _
  unfold fee price EndFilter.price
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil
