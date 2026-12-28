module

public import Proofs.BeeKEMVariants.D1.Simulation.SensorFold
public import Proofs.BeeKEMVariants.D1.Simulation.SensorRollFinish
public import Proofs.BeeKEMVariants.D1.Machine.PortGuarantee

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Sensor.Entry

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

def z (x : Fold.Input) := x.1.1.1
def k (x : Fold.Input) := x.1.1.2
def j (x : Fold.Input) := x.1.2.1.1
def side (x : Fold.Input) := x.1.2.1.2
def player (x : Fold.Input) := x.1.2.2.1
def ideals (x : Fold.Input) := x.1.2.2.2
def lane (x : Fold.Input) := x.2

def M (_ : Inputs S W m q r) (x : Fold.Input) := D1Bounds.M m (z x)
def Q (_ : Inputs S W m q r) (x : Fold.Input) := D1Bounds.Q q (z x)
def B (_ : Inputs S W m q r) (x : Fold.Input) := D1Bounds.B q m (z x)
def n (_ : Inputs S W m q r) (x : Fold.Input) := bits (z x)

variable (p : Inputs S W m q r)

def slot (x : Fold.Input) := Roll.sessionId (M p x) (j x)
def t (x : Fold.Input) := if side x then slot p x + 1 else slot p x
def ideal (x : Fold.Input) (i : ℕ) :=
  List.ofFn (KeyLaw.readBits (n p x) (Product.part (n p x) i (ideals x)))
def budget (x : Fold.Input) := M p x + 1 + (Q p x + 1) + n p x + (lane x).length

section Time
variable {X : Type} {e : X ↪ Word} {x : X → Fold.Input} {i : X → ℕ}
    (hx : ComputableInPolyTime x e Fold.encoding)
include hx

@[fun_prop] theorem z_time : ComputableInPolyTime (fun u ↦ z (x u)) e encUnary :=
  hx.fst'.fst'.fst'

@[fun_prop] theorem k_time : ComputableInPolyTime (fun u ↦ k (x u)) e encUnary :=
  hx.fst'.fst'.snd'

@[fun_prop] theorem j_time : ComputableInPolyTime (fun u ↦ j (x u)) e encUnary :=
  hx.fst'.snd'.fst'.fst'

@[fun_prop] theorem side_time : ComputableInPolyTime (fun u ↦ side (x u)) e encBool :=
  hx.fst'.snd'.fst'.snd'

@[fun_prop] theorem player_time : ComputableInPolyTime (fun u ↦ player (x u)) e encBits :=
  hx.fst'.snd'.snd'.fst'

@[fun_prop] theorem ideals_time : ComputableInPolyTime (fun u ↦ ideals (x u)) e encBits :=
  hx.fst'.snd'.snd'.snd'

@[fun_prop] theorem lane_time : ComputableInPolyTime (fun u ↦ lane (x u)) e encBits :=
  hx.snd'

@[fun_prop] theorem M_time : ComputableInPolyTime (fun u ↦ M p (x u)) e encUnary :=
  (D1Bounds.M_time p.size.members).comp (z_time hx)

@[fun_prop] theorem Q_time : ComputableInPolyTime (fun u ↦ Q p (x u)) e encUnary :=
  (D1Bounds.Q_time p.size.queries).comp (z_time hx)

@[fun_prop] theorem B_time : ComputableInPolyTime (fun u ↦ B p (x u)) e encUnary :=
  (D1Bounds.B_time p.size.queries p.size.members).comp (z_time hx)

@[fun_prop] theorem n_time : ComputableInPolyTime (fun u ↦ n p (x u)) e encUnary :=
  p.size.secret.comp (z_time hx)

@[fun_prop] theorem slot_time : ComputableInPolyTime (fun u ↦ slot p (x u)) e encUnary :=
  Roll.sessionId_time (M_time p hx) (j_time hx)

@[fun_prop] theorem t_time : ComputableInPolyTime (fun u ↦ t p (x u)) e encUnary :=
  (side_time hx).ite (unary_add' (slot_time p hx) (.const 1)) (slot_time p hx)

@[fun_prop] theorem ideal_time (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun u ↦ ideal p (x u) (i u)) e encBits :=
  KeyLaw.fixed_time (n_time p hx) (Product.part_time (n_time p hx) hi (ideals_time hx))

@[fun_prop] theorem budget_time :
    ComputableInPolyTime (fun u ↦ budget p (x u)) e encUnary :=
  unary_add' (unary_add' (unary_add' (unary_add' (M_time p hx) (.const 1))
    (unary_add' (Q_time p hx) (.const 1))) (n_time p hx))
    ((encoding_length encBits).comp (lane_time hx))

end Time

def input (_ : Inputs S W m q r) (z k : ℕ) (j : Fin (D1Bounds.Q q z)) (s : Bool)
    (player ideals : Word) (d : Env (D1Bounds.B q m z) (MaterialAt P bits z)) : Fold.Input :=
  (((z,k),(j.val,s),player,ideals),D1Exec.laneCode S W z d)

noncomputable def trace (_ : Inputs S W m q r) (a : Fields.Machine.Program)
    (z k : ℕ) (j : Fin (D1Bounds.Q q z)) (s : Bool)
    (player ideals : Word) (d : Env (D1Bounds.B q m z) (MaterialAt P bits z)) :
    D1Port.World P bits z (D1Bounds.Q q z) (D1Bounds.M m z) Fields.Machine.Cell where
  client := D1Port.client S W a z (m z) player
  anchor := Stage.anchorAt m z
  k := k
  π := primitive S z
  t := offset (Birth.session (D1Bounds.M m z) j) s
  ideal i := KeyLaw.readBits (bits z) (Product.part (bits z) i.val ideals)
  lane := d

section Value
variable (a : Fields.Machine.Program) (z₀ k₀ : ℕ) (j₀ : Fin (D1Bounds.Q q z₀))
    (s : Bool) (w u : Word) (d : Env (D1Bounds.B q m z₀) (MaterialAt P bits z₀))

local notation "raw" => input p z₀ k₀ j₀ s w u d
local notation "tr" => trace p a z₀ k₀ j₀ s w u d

@[simp] theorem z_input : z raw = z₀ := rfl

@[simp] theorem k_input : k raw = k₀ := rfl

@[simp] theorem j_input : j raw = j₀.val := rfl

@[simp] theorem side_input : side raw = s := rfl

@[simp] theorem player_input : player raw = w := rfl

@[simp] theorem ideals_input : ideals raw = u := rfl

@[simp] theorem lane_input : lane raw = D1Exec.laneCode S W z₀ d := rfl

@[simp] theorem M_input : M p raw = D1Bounds.M m z₀ := rfl

@[simp] theorem Q_input : Q p raw = D1Bounds.Q q z₀ := rfl

@[simp] theorem B_input : B p raw = D1Bounds.B q m z₀ := rfl

@[simp] theorem n_input : n p raw = bits z₀ := rfl

@[simp] theorem slot_input : slot p raw = (Birth.session (D1Bounds.M m z₀) j₀).val :=
  Roll.sessionId_eq _ _

@[simp] theorem t_input :
    t p raw = offset (Birth.session (D1Bounds.M m z₀) j₀) s := by
  rw [t,side_input,slot_input,offset]

theorem t_trace : t p raw = (tr).t := t_input ..

theorem ideal_input (i : Fin (D1Bounds.B q m z₀)) :
    ideal p raw i.val = List.ofFn ((tr).ideal i) := rfl

theorem budget_input : D1Port.Budget S W z₀ (budget p raw) tr := by
  constructor <;> change _ ≤ D1Bounds.M m z₀ + 1 + (D1Bounds.Q q z₀ + 1) + bits z₀ +
    (D1Exec.laneCode S W z₀ d).length
  · omega
  · omega
  · omega
  change (D1Exec.laneCode S W z₀ d).length ≤ _
  omega

end Value

def session (_ : Inputs S W m q r) (u : Endpoint.Header × ℕ) : Bool :=
  Roll.sessionAt (D1Bounds.M m u.1.1.1) u.2

end BeeKEMVariants.Dynamic.Embedding.Sensor.Entry
