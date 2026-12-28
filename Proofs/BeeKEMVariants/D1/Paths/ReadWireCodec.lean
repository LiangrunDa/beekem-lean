module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWirePrice

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire

variable {M b : ℕ} {c : Code Word} {f : Codec.Field c} {v : Meta.Frame (Fin M)}
  {w : Word} {xs : Patch Word Word} {out : Named M Word Word}

structure Read (M : ℕ) where
  message : Option (Named M Word Word)
  ticks : ℕ
  checks : ℕ

def inspectTicks (x : Option (Codec.Delivery M)) : ℕ :=
  match x with
  | none => 2
  | some p =>
    match p.1.kind with
    | .inl _ => 5
    | .inr d =>
      match d.edit with
      | .inr _ => 18
      | .inl _ => 24

def read (x : Fin M) (f : Codec.Field c) (b : ℕ) (auth : Meta.Auth M) (group input : Word) :
    Read M :=
  let r := Codec.receive x f b auth group input
  ⟨r.val.bind unpack,r.ticks + inspectTicks r.val,r.checks⟩

def readPrefix (x : Fin M) (f : Codec.Field c) (b : ℕ) (input : Word) :=
  let r := Codec.unpack x f b input
  let p := r.val
  (extract p.1.info p.2.2.1,p.2.1,p.1.auth,p.2.2.2,r.ticks + 24)

theorem inspect_bound (v : Option (Codec.Delivery M)) : inspectTicks v ≤ 24 := by
  unfold inspectTicks
  split <;> try decide
  split <;> try decide
  split <;> decide

theorem prefix_eq (service : Codec.Service f b v xs w (8000*w.length))
    (payload : extract v.info xs = some out) (x : Fin M) (rest : Word) :
    ∃ ticks ≤ 8000*w.length+24,
      readPrefix x f b (w++rest) = (some out,Meta.signed x v,v.auth,rest,ticks) := by
  obtain ⟨value,work⟩ := service.input x rest
  refine ⟨_,Nat.add_le_add_right work 24,?_⟩
  simp only [readPrefix,value,payload]

theorem accept_eq (service : Codec.Service f b v xs w (8000*w.length))
    (payload : extract v.info xs = some out) (x : Fin M) (auth : Meta.Auth M)
    (yes : auth v.info.header.name.1 (Meta.signed x v) v.auth = true) :
    let ans := read x f b auth v.group w
    ans.message = some out ∧ ans.ticks ≤ 8000*w.length+24 ∧ ans.checks = 1 := by
  obtain ⟨_,value,one,work⟩ := service.authenticated x auth yes
  refine ⟨?_,Nat.add_le_add work (inspect_bound _),one⟩
  dsimp only [read]
  rw [value]
  exact payload

theorem screen_fail (fit : v.fits) (x : Fin M) (auth : Meta.Auth M)
    (no : auth v.info.header.name.1 (Meta.signed x v) v.auth = false)
    (wire : w = Meta.encode x v) :
    let ans := read x f b auth v.group w
    ans.message = none ∧ ans.ticks ≤ 8000*w.length+24 ∧ ans.checks = 1 := by
  obtain ⟨screen,work⟩ := Codec.screen_spec x v fit
  have pos : 0 < (Meta.encode x v).length := by
    simp only [Meta.encode,Meta.preamble,Meta.header,List.length_append,List.length_cons]
    omega
  rw [wire]
  simp only [read,Codec.receive,screen,ite_true,no,Bool.false_eq_true,ite_false,
    inspectTicks]
  exact ⟨rfl,by omega,trivial⟩

end BeeKEMVariants.Dynamic.D1ReadWire
