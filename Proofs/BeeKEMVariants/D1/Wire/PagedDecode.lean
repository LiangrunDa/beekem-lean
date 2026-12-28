module

public import Proofs.BeeKEMVariants.D1.Wire.PagedTrace

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

namespace Gate

variable {M b : ℕ} {key : Code Word} {f : Codec.Field key}
    {vs : List (File M)} {x : Fin M} {auth : Meta.Auth M} {group : Word}

structure Intake (M : ℕ) where
  state : State M
  ticks : ℕ
  checks : ℕ

def store (st : State M) : Option (Codec.Delivery M) → Codec.Meter (State M)
  | none => ⟨st,2⟩
  | some (h,_,ps) => step st (⟨[],h,[],[]⟩,ps)

theorem project (st : State M) (v : File M) :
    store st (some (v.1.info,Meta.cachePacket v.1,v.2)) = step st v := rfl

def input (x : Fin M) (f : Codec.Field key) (b : ℕ) (auth : Meta.Auth M) (group : Word)
    (st : State M) : List Word → Intake M
  | [] => ⟨st,1,0⟩
  | w::ws =>
    let t := Codec.receive x f b auth group w
    let r := store st t.val
    let u := input x f b auth group r.val ws
    ⟨u.state,t.ticks+r.ticks+u.ticks+16,t.checks+u.checks⟩

def encoded (x : Fin M) (vs : List (File M)) := vs.map fun v ↦ Meta.encode x v.1

def Prepared (x : Fin M) (f : Codec.Field key) (b : ℕ) (vs : List (File M)) :=
  ∀ v ∈ vs, Codec.Service f b v.1 v.2 (Meta.encode x v.1) (8000*(Meta.encode x v.1).length)

def Confirmed (x : Fin M) (auth : Meta.Auth M) (group : Word) (vs : List (File M)) :=
  ∀ v ∈ vs, v.1.group = group ∧ auth v.1.info.header.name.1 (Meta.signed x v.1) v.1.auth = true

theorem input_spec (st : State M) (ok : Prepared x f b vs)
    (signed : Confirmed x auth group vs) :
    let r := input x f b auth group st (encoded x vs)
    let t := route st vs
    r.state = t.val ∧ r.checks = vs.length ∧ r.ticks ≤ 8010*bits x vs+t.ticks := by
  induction vs generalizing st with
  | nil => exact ⟨rfl,rfl,le_rfl⟩
  | cons v vs ih =>
    obtain ⟨fixed,valid⟩ := signed v List.mem_cons_self
    obtain ⟨_,got,check,bound⟩ := (ok v List.mem_cons_self).authenticated x auth valid
    rw [fixed] at got check bound
    obtain ⟨state,num,time⟩ := ih (step st v).val
      (fun y hy ↦ ok y (List.mem_cons_of_mem _ hy))
      (fun y hy ↦ signed y (List.mem_cons_of_mem _ hy))
    have pos : 0 < (Meta.encode x v.1).length := by
      rw [Meta.length_exact,Meta.contextBits,Meta.width]
      omega
    have price : bits x (v::vs) = (Meta.encode x v.1).length + bits x vs := rfl
    have raw : encoded x (v::vs) = Meta.encode x v.1::encoded x vs := rfl
    simp only [raw,input,got,project,route,check,num,state,true_and,price,List.length_cons]
    exact ⟨by omega,by omega⟩

end Gate

end BeeKEMVariants.Dynamic.D1Wire.Paged
