module

public import Proofs.BeeKEM.Security.SelectLevelsRedactSim

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Redact

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

abbrev Memory (U : Type) [DecidableEq U] (P : Suite) (n : Nat) (σ : Type) :=
  Response U P n × Veil.Cache U P × σ

variable (fill : P.SK) (k : Nat) (C : Actor U (Response U P n) σ)

def pair (hello : Response U P n) (g : Veil.Cache U P) (y : Response U P n) :
    Bool ⊕ Request U → Veil.Cache U P × Response U P n
  | .inl _ => (g,y)
  | .inr r => (Veil.record g r y,rebuild fill k hello g r y)

def machine : Actor U (Response U P n) (Memory U P n σ) where
  boot y := ⟨(y,none,(C.boot y).value),(C.boot y).steps+5⟩
  move s := C.move s.2.2
  resume s y :=
    let a := C.move s.2.2
    let v := pair fill k s.1 s.2.1 y a.value
    let t := C.resume s.2.2 v.2
    ⟨(s.1,v.1,t.value),a.steps + Cost.scanBound k 16 + t.steps + 32⟩

theorem compile (q : Nat) (hello : Response U P n) (g : Veil.Cache U P) (s : σ) :
    (machine fill k C).compile q (hello,g,s) = extend fill k hello g (C.compile q s) := by
  induction q generalizing g s with
  | zero => rfl
  | succ q ih =>
    rw [Actor.compile,Actor.compile]
    change (match (C.move s).value with
      | .inl b => Strategy.stop b
      | .inr r => Strategy.ask r (fun y ↦ (machine fill k C).compile q
        (hello,(pair fill k hello g y (C.move s).value).1,
          (C.resume s (pair fill k hello g y (C.move s).value).2).value))) = _
    cases (C.move s).value with
    | inl => rfl
    | inr => simp only [pair,ih,extend]

theorem code (q : Nat) : (machine fill k C).player q = overlay fill k (C.player q) :=
  funext fun y ↦ compile fill k C q y none (C.boot y).value

variable {fill k C}

theorem reached {st : Memory U P n σ} (seen : (machine fill k C).Reached d st) :
    C.Reached d st.2.2 := by
  induction seen with
  | start y => exact .start y
  | @after i w req _ go y ih =>
    exact .after ih go (pair fill k w.1 w.2.1 y (C.move w.2.2).value).2

def price (k u : Nat) := u + u + Cost.scanBound k 16 + 32

theorem price_poly {k u : Nat → Nat} (pk : PolyBound k) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (k z) (u z)) :=
  ((pu.add pu).add (Cost.scan_poly pk (PolyBound.const 16))).add (PolyBound.const 32)

theorem within (orig : C.Within q u) (le : k ≤ v) :
    (machine fill k C).Within q (price v u) := by
  constructor
  · intro y
    have b := orig.boot y
    simp only [machine,price]
    omega
  · intro i st seen ge
    have b := orig.move i _ (reached seen) ge
    simp only [machine,price]
    omega
  intro i st req seen lt ask y
  have b := orig.resume i _ req (reached seen) lt ask
    (pair fill k st.1 st.2.1 y (C.move st.2.2).value).2
  have t := orig.move i _ (reached seen) lt.le
  have scan := Cost.scan_mono le (le_refl 16)
  simp only [machine,price]
  omega

def tagged (fill : P.SK) (k : Nat) (T : Actor.Tagged P m n q σ) :=
  fun ids ↦ Tick.mk (machine fill k (T ids).value) ((T ids).steps+5)

theorem select (fill : P.SK) (k : Nat) (T : Actor.Tagged P m n q σ) (ids : Slot q → P.PK) :
    Actor.select (tagged fill k T) ids = overlay fill k (Actor.select T ids) :=
  code _ _ _ _

theorem fits {T : Actor.Tagged P m n q σ} (orig : Actor.Fits T u) (le : k ≤ v) :
    Actor.Fits (tagged fill k T) (price v u) := by
  intro ids
  obtain ⟨s,t⟩ := orig ids
  refine ⟨?_,within t le⟩
  change (T ids).steps+5 ≤ _
  unfold price
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Redact
