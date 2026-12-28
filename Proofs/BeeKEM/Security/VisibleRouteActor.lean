module

public import Proofs.BeeKEM.Security.VisibleRoutePrefix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute

open Agreement
open Veil (Cache blank record)
open Wide.Select.Meter (Actor)
open Cost (Tick scanBound scan_mono scan_poly)
open Cost.Exposed (size issue_size deliver_size)

variable {U σ : Type} [DecidableEq U] {P : Suite} {n m q d u : Nat}

theorem record_size (g : Cache U P) (r : Request U) (y : Response U P n) :
    size (record g r y) ≤ size g + 1 := by
  unfold record
  split
  · exact Nat.zero_le _
  · exact issue_size _ _ _
  · exact (deliver_size _ _ _ _).le.trans (Nat.le_succ _)
  · exact Nat.le_succ _

theorem length_le (g : Cache U P) (x : U) :
    (blank g x).messages.length ≤ size g := by
  cases g with
  | none => exact le_rfl
  | some t =>
    change (t.history x).length ≤ t.seen.card
    rw [Public.Group.history,List.length_map,Finset.length_sort]
    exact Finset.card_le_card (t.sub x)

def inspect (g : Cache U P) (x : U) : Tick Bool :=
  Cost.someOf (blank g x).messages fun e ↦ ⟨e.msg.rotator.isSome,4⟩

theorem inspect_value (g : Cache U P) (x : U) : (inspect g x).value = lit (blank g x) := by
  rw [Bool.eq_iff_iff]
  simp [inspect,lit]

def charge (g : Cache U P) : Bool ⊕ Request U → Nat
  | .inr (.compromise x) => scanBound (size g) 12 + (inspect g x).steps
  | _ => 1

def budget (q : Nat) := scanBound q 12 + scanBound q 4

theorem charge_le {g : Cache U P} (le : size g ≤ q) (a : Bool ⊕ Request U) :
    charge g a ≤ budget q := by
  unfold charge
  split
  · refine Nat.add_le_add (scan_mono le le_rfl) ?_
    exact Cost.someOf_steps ((length_le g _).trans le) (fun _ _ ↦ le_rfl)
  · unfold budget scanBound
    omega

def price (q u : Nat) := u + u + budget q + budget q + scanBound q 12 + 48

theorem price_poly {q u : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (q z) (u z)) := by
  have p := scan_poly pq (PolyBound.const 12)
  have b := p.add (scan_poly pq (PolyBound.const 4))
  exact ((((pu.add pu).add b).add b).add p).add (PolyBound.const 48)

namespace Prefix

variable (a : Nat)

def pair (d : Nat) (g : Cache (User m) P) (y : Response (User m) P n) :
    Bool ⊕ Request (User m) → Cache (User m) P × Response (User m) P n
  | .inl _ => (g,y)
  | .inr r => (record g (send a d g r) y,answer a d g r y)

variable (C : Actor (User m) (Response (User m) P n) σ)

def machine : Actor (User m) (Response (User m) P n) (Veil.State (User m) P σ) where
  boot y :=
    let t := C.boot y
    ⟨(0,none,t.value),t.steps+5⟩
  move s :=
    let step := C.move s.2.2
    ⟨step.value.map id (send a s.1 s.2.1),step.steps + charge s.2.1 step.value + 10⟩
  resume s y :=
    let step := C.move s.2.2
    let v := pair a s.1 s.2.1 y step.value
    let fee := charge s.2.1 step.value
    let t := C.resume s.2.2 v.2
    ⟨(s.1+1,v.1,t.value),step.steps + fee + fee + scanBound s.1 12 + t.steps + 43⟩

theorem compile (q d : Nat) (g : Cache (User m) P) (s : σ) :
    (machine a C).compile q (d,g,s) = route a d g (C.compile q s) := by
  induction q generalizing d g s with
  | zero =>
    simp only [Actor.compile,machine]
    cases (C.move s).value <;> rfl
  | succ q ih =>
    rw [Actor.compile,Actor.compile]
    have move : ((machine a C).move (d,g,s)).value =
        (C.move s).value.map id (send a d g) := rfl
    have resume (y : Response (User m) P n) :
        ((machine a C).resume (d,g,s) y).value =
          (d+1,(pair a d g y (C.move s).value).1,
            (C.resume s (pair a d g y (C.move s).value).2).value) := rfl
    simp only [move,resume]
    cases (C.move s).value with
    | inl => rfl
    | inr => simp only [Sum.map_inr,pair,ih,route]

theorem realizes (q : Nat) : (machine a C).player q = run a (C.player q) :=
  funext fun y ↦ compile a C q 0 none (C.boot y).value

variable {a C} {st : Veil.State (User m) P σ} {r : Request (User m)}

theorem sent (go : ((machine a C).move st).value = .inr r) :
    ∃ t, (C.move st.2.2).value = .inr t ∧ send a st.1 st.2.1 t = r := by
  change (C.move st.2.2).value.map id (send a st.1 st.2.1) = .inr r at go
  cases eq : (C.move st.2.2).value with
  | inl => simp [eq] at go
  | inr t => exact ⟨t,rfl,by simpa [eq] using go⟩

theorem reached (seen : (machine a C).Reached d st) :
    C.Reached d st.2.2 ∧ st.1 = d ∧ size st.2.1 ≤ d := by
  induction seen with
  | start y => exact ⟨.start y,rfl,le_rfl⟩
  | @after i w req _ go y ih =>
    obtain ⟨t,h,_⟩ := sent go
    refine ⟨.after ih.1 h (pair a w.1 w.2.1 y (C.move w.2.2).value).2,congrArg Nat.succ ih.2.1,?_⟩
    simp only [machine,h,pair]
    exact (record_size _ _ _).trans (Nat.succ_le_succ ih.2.2)

variable (a)

theorem within (old : C.Within q u) : (machine a C).Within q (price q u) := by
  constructor
  · intro y
    have t := old.boot y
    change (C.boot y).steps + 5 ≤ _
    unfold price
    omega
  · intro i st seen le
    obtain ⟨prior,_,sz⟩ := reached seen
    have t := old.move i st.2.2 prior le
    have h := charge_le (sz.trans le) (C.move st.2.2).value
    simp only [machine,price]
    omega
  intro i st req seen lt ask y
  obtain ⟨r,go,_⟩ := sent ask
  obtain ⟨prior,eq,sz⟩ := reached seen
  have t := old.move i st.2.2 prior lt.le
  have b := old.resume i st.2.2 r prior lt go (pair a st.1 st.2.1 y (C.move st.2.2).value).2
  have h := charge_le (sz.trans lt.le) (C.move st.2.2).value
  have scan := scan_mono (eq.trans_le lt.le) (le_refl 12)
  simp only [machine,price]
  omega

def tagged (T : Actor.Tagged P m n q σ) :=
  fun ids ↦ Tick.mk (machine a (T ids).value) ((T ids).steps+5)

theorem select (T : Actor.Tagged P m n q σ) (ids : Slot q → P.PK) :
    Actor.select (tagged a T) ids = run a (Actor.select T ids) :=
  realizes a _ _

theorem fits {T : Actor.Tagged P m n q σ} (orig : Actor.Fits T u) :
    Actor.Fits (tagged a T) (price (q+1) u) := by
  intro ids
  obtain ⟨s,t⟩ := orig ids
  refine ⟨?_,within a t⟩
  change (T ids).steps+5 ≤ _
  unfold price
  omega

end Prefix

abbrev machine (C : Actor (User m) (Response (User m) P n) σ) := Prefix.machine 0 C

theorem realizes (C : Actor (User m) (Response (User m) P n) σ) (q : Nat) :
    (machine C).player q = run (C.player q) :=
  (Prefix.realizes 0 C q).trans (Prefix.zero _)

theorem within {C : Actor (User m) (Response (User m) P n) σ} (old : C.Within q u) :
    (machine C).Within q (price q u) :=
  Prefix.within 0 old

abbrev tagged (T : Actor.Tagged P m n q σ) := Prefix.tagged 0 T

theorem select (T : Actor.Tagged P m n q σ) (ids : Slot q → P.PK) :
    Actor.select (tagged T) ids = run (Actor.select T ids) :=
  (Prefix.select 0 T ids).trans (Prefix.zero _)

theorem fits {T : Actor.Tagged P m n q σ} (orig : Actor.Fits T u) :
    Actor.Fits (tagged T) (price (q+1) u) :=
  Prefix.fits 0 orig

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute
