module

public import Proofs.BeeKEMVariants.D1.Simulation.SensorTime

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Sensor

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret Oracle.OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller

open Fields (readBit readBit_ofFn bitTab bitTab_value allBelow allBelow_iff)

open Endpoint (Header Query Reply Engine headerEncoding queryEncoding replyEncoding)

abbrev Observation := (ℕ × ℕ) × Edges × (Word × Word) × Bool × Bool × Bool
def observationEncoding := encProd (encProd encUnary encUnary)
  (encProd edgesEncoding (encProd (encProd encBits encBits)
    (encProd encBool (encProd encBool encBool))))

def root (B target : ℕ) (row early : Word) (live : Bool) : ℕ :=
  if live && disjoint B row early then target+1 else 0

def win (B : ℕ) (row finalMask : Word) (accept marked : Bool) :=
  (accept && marked) && disjoint B row finalMask

def reply (o : Observation) (b : ℕ) (r session : Bool) : Reply :=
  let row := dependencies o.1.1 o.2.1 o.1.2
  let v := o.2.2.2
  ((root o.1.1 o.1.2 row o.2.2.1.1 v.1,win o.1.1 row o.2.2.1.2 v.2.1 v.2.2),
    edge o.2.1 b r,session)

section Timing
variable {X : Type} {e : X ↪ Word} {B b t : X → ℕ} {u v : X → Word}
    {r live accept marked session : X → Bool} {o : X → Observation}

theorem root_time (hB : ComputableInPolyTime B e encUnary)
    (ht : ComputableInPolyTime t e encUnary) (hu : ComputableInPolyTime u e encBits)
    (hv : ComputableInPolyTime v e encBits) (hl : ComputableInPolyTime live e encBool) :
    ComputableInPolyTime (fun x ↦ root (B x) (t x) (u x) (v x) (live x)) e encUnary :=
  (bool_and' hl (disjoint_time hB hu hv)).ite (unary_add' ht (.const 1)) (.const 0)

theorem win_time (hB : ComputableInPolyTime B e encUnary)
    (hu : ComputableInPolyTime u e encBits) (hv : ComputableInPolyTime v e encBits)
    (ha : ComputableInPolyTime accept e encBool) (hm : ComputableInPolyTime marked e encBool) :
    ComputableInPolyTime (fun x ↦ win (B x) (u x) (v x) (accept x) (marked x)) e encBool :=
  bool_and' (bool_and' ha hm) (disjoint_time hB hu hv)

theorem reply_time (ho : ComputableInPolyTime o e observationEncoding)
    (hb : ComputableInPolyTime b e encUnary) (hr : ComputableInPolyTime r e encBool)
    (hs : ComputableInPolyTime session e encBool) :
    ComputableInPolyTime (fun x ↦ reply (o x) (b x) (r x) (session x)) e replyEncoding := by
  have count := ho.fst'.fst'
  have target := ho.fst'.snd'
  have es := ho.snd'.fst'
  have exposed := ho.snd'.snd'.fst'
  have bits := ho.snd'.snd'.snd'
  have row := dependencies_time count es target
  have choose := root_time count target row exposed.fst' bits.fst'
  have score := win_time count row exposed.snd' bits.snd'.fst' bits.snd'.snd'
  exact (choose.prod score).prod ((edge_time es hb hr).prod hs)

end Timing

section Semantics
variable {B : ℕ} {P S W A : Type} (π : Primitive P S W)
    (L : Program B P S W A) (G : Goal B A) (d : Lane B P S W)

theorem root_eq :
    root B G.slot.val (dependencies B (edges (tree π L) d) G.slot.val)
      (mask (prefixAt π L d G.slot.val).exposed) (G.live (prefixAt π L d G.slot.val).value) =
      Loop.tag (Controller.choose π L G d) := by
  have criterion : disjoint B (dependencies B (edges (tree π L) d) G.slot.val)
      (mask (prefixAt π L d G.slot.val).exposed) = true ↔ Controller.clean π L G d G.slot.val :=
    separated_iff (tree π L) d G.slot _
  simp only [root,Bool.and_eq_true,criterion,Controller.choose]
  split <;> rfl

theorem win_eq (accepted marked : Bool)
    (ok : G.win (prefixAt π L d B).value = (accepted && marked)) :
    win B (dependencies B (edges (tree π L) d) G.slot.val)
      (mask (prefixAt π L d B).exposed) accepted marked =
      decide (Controller.win π L G d) := by
  rw [Bool.eq_iff_iff,win,decide_eq_true_eq,Bool.and_eq_true,separated_iff,
    Controller.win,clean,ok]

variable (M : Vault.Actor B P S W A) (cut : ℕ) (I : Fin B → W) (target : Fin B)

def snapshot : Observation :=
  let ctrl := Vault.driver M cut I
  let before := prefixAt π ctrl d target.val
  let after := prefixAt π ctrl d B
  ((B,target.val),edges (tree π ctrl) d,(mask before.exposed,mask after.exposed),
    M.live target before.value.app,M.accept after.value.app,Vault.flag after.value.cells target true)

theorem snapshot_reply (b : Fin B) (r : Bool) :
    let ctrl := Vault.driver M cut I
    let goal := Vault.target M target
    reply (snapshot π d M cut I target) b.val r (D1Exec.isSession (M.role b)) =
      ((Loop.tag (Controller.choose π ctrl goal d),decide (Controller.win π ctrl goal d)),
        Loop.link ((tree π ctrl).edge r b d),D1Exec.isSession (M.role b)) := by
  let ctrl := Vault.driver M cut I
  let goal := Vault.target M target
  exact congrArg₂ Prod.mk
    (congrArg₂ Prod.mk (root_eq π ctrl goal d) (win_eq π ctrl goal d _ _ rfl))
    (congrArg₂ Prod.mk (edge_eq (tree π ctrl) d b r) rfl)

end Semantics

structure Reader where
  collect : Header × Word → Observation
  session : Header × ℕ → Bool
  collect_time : ComputableInPolyTime collect (encProd headerEncoding encBits) observationEncoding
  session_time : ComputableInPolyTime session (encProd headerEncoding encUnary) encBool

def Reader.engine (R : Reader) : Engine where
  run t := reply (R.collect t.1) t.2.1 t.2.2 (R.session (t.1.1,t.2.1))
  time := by
    have t := ComputableInPolyTime.id' (encIn := queryEncoding)
    exact reply_time (R.collect_time.comp t.fst') t.snd'.fst' t.snd'.snd'
      (R.session_time.comp (t.fst'.fst'.prod t.snd'.fst'))

section Adapter
variable {P : ℕ → Suite} {bits : ℕ → ℕ} {A : Type} {S : Setup P bits} {W : Wire P}
    {z B : ℕ} {h : Header} (R : Reader) {M : Vault.Actor B (P z).PK (P z).SK (Bits (bits z)) A}
    {cut : ℕ} {I : Fin B → Bits (bits z)} {target : Fin B}

theorem Reader.exact
    (collect : ∀ d, R.collect (h,D1Exec.laneCode S W z d) =
      snapshot (primitive S z) d M cut I target)
    (role : ∀ b : Fin B, R.session (h,b.val) = D1Exec.isSession (M.role b)) :
    Endpoint.Exact R.engine h S W z (Vault.driver M cut I) (Vault.target M target) := by
  intro d b r
  dsimp only [Reader.engine]
  rw [collect d,role b]
  exact snapshot_reply (primitive S z) d M cut I target b r

end Adapter

end BeeKEMVariants.Dynamic.Embedding.Sensor
