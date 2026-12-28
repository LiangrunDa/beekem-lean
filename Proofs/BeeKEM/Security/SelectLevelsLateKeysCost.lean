module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

def price (q u v : Nat) := u + u + v + v + Cost.scanBound q 12 + 64

theorem price_poly {q u v : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u)
    (pv : PolyBound v) : PolyBound (fun z ↦ price (q z) (u z) (v z)) :=
  ((((pu.add pu).add pv).add pv).add (Cost.scan_poly pq (PolyBound.const 12))).add
    (PolyBound.const 64)

variable {p : Rule U} {C : Actor U (Response U P n) σ}

omit [DecidableEq U] in
theorem charge_le (paid : Priced p q v) {s : Observe.State U} (size : Observe.Sized s d)
    (le : d ≤ q) (a : Bool ⊕ Request U) : charge p s a ≤ v + 1 := by
  rcases a with _|r
  · exact Nat.succ_pos _
  cases r with
  | compromise x => exact (paid s d size le x).step
  | _ => exact Nat.succ_pos _

theorem within (old : C.Within q u) (paid : Priced p q v) :
    (machine p C).Within q (price q u v) := by
  constructor
  · intro y
    have t := old.boot y
    change (C.boot y).steps + 5 ≤ _
    unfold price
    omega
  · intro i st seen le
    have t := old.move i st.2.2 (reached seen).1 le
    have h := charge_le paid (reached seen).2 le (C.move st.2.2).value
    simp only [machine,price]
    omega
  intro i st req seen lt ask y
  obtain ⟨r,go,_⟩ := sent ask
  obtain ⟨prior,size⟩ := reached seen
  have t := old.move i st.2.2 prior lt.le
  have b := old.resume i st.2.2 r prior lt go (pair p st.1 st.2.1 y (C.move st.2.2).value).2
  have h := charge_le paid size lt.le (C.move st.2.2).value
  have rev : st.1.logRev.length ≤ q := by
    simpa only [Observe.State.log,List.length_reverse] using size.length.trans_le lt.le
  have scan := Cost.scan_mono rev (le_refl 12)
  simp only [machine,price]
  omega

def fullFee (q u v : Nat) := price q (EndFilter.price q u (Cost.checkBound q q)) v

theorem fullFee_poly {q u v : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u)
    (pv : PolyBound v) : PolyBound (fun z ↦ fullFee (q z) (u z) (v z)) :=
  price_poly pq (EndFilter.price_poly pq pu (Cost.check_poly pq pq)) pv

def protectedCode (p : Rule U) (k : Nat) (C : Actor U (Response U P n) σ) :=
  machine p (EndFilter.machine (Veil.test k) C)

theorem code (p : Rule U) (k : Nat) (C : Actor U (Response U P n) σ) (q : Nat) :
    (protectedCode p k C).player q = guard p k (C.player q) := by
  rw [protectedCode,realizes,EndFilter.realizes,guard]

theorem bound (old : C.Within q u) (paid : Priced p q v) (k : Nat) :
    (protectedCode p k C).Within q (fullFee q u v) :=
  within (EndFilter.within old fun _ len views ↦ Cost.check_steps len views) paid

def tagged (p : Rule (User m)) (k : Nat) (T : Actor.Tagged P m n q σ) :=
  fun ids ↦ Tick.mk (protectedCode p k (T ids).value) ((T ids).steps+5)

theorem select (p : Rule (User m)) (k : Nat) (T : Actor.Tagged P m n q σ)
    (ids : Slot q → P.PK) :
    Actor.select (tagged p k T) ids = guard p k (Actor.select T ids) :=
  code _ _ _ _

theorem fits {T : Actor.Tagged P m n q σ} {p : Rule (User m)}
    (orig : Actor.Fits T u) (paid : Priced p (q+1) v) (k : Nat) :
    Actor.Fits (tagged p k T) (fullFee (q+1) u v) := by
  intro ids
  obtain ⟨s,t⟩ := orig ids
  refine ⟨?_,bound t paid k⟩
  change (T ids).steps+5 ≤ _
  unfold fullFee price EndFilter.price
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
