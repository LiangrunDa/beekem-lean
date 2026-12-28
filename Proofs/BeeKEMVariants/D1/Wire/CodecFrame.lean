module

public import Proofs.BeeKEMVariants.D1.Wire.CodecMeta

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM.Security.PPT
open Meta (Frame)

variable {M : ℕ} (anchor : Fin M)

theorem Engine.back_nil {α β : Type} (a : Engine α β) (x : α) :
    (a.get (a.code x)).val = (x,[]) := by simpa using a.back x []

theorem Engine.read_nil {α β : Type} (a : Engine α β) (x : α) :
    (a.get (a.code x)).ticks ≤ a.rate*((a.code x).length+1) := by
  simpa using a.readCost x []

private theorem token_rate {a b : ℕ} {items : List ℕ}
    (x : a ≤ (fields anchor).rate*(items.length+1))
    (y : b ≤ numbers.rate*((numbers.code items).length+1)) :
    a+b+8 ≤ 1080*((numbers.code items).length+1) := by
  have le := x.trans (Nat.mul_le_mul (fields_rate anchor) (Nat.succ_le_succ (token_bound items)))
  change b ≤ 39*((numbers.code items).length+1) at y
  omega

def metadata : Engine (Meta.Record (Fin M)) Bool where
  code x := numbers.code ((fields anchor).code x)
  put x t :=
    let vals := (fields anchor).put x []
    let out := numbers.put vals.val t
    ⟨out.val,vals.ticks+out.ticks+8⟩
  get t :=
    let vals := numbers.get t
    let recd := (fields anchor).get vals.val.1
    ⟨(recd.val.1,vals.val.2),recd.ticks+vals.ticks+8⟩
  rate := 1080
  out x t := by simp only [Engine.out,List.append_nil]
  back x t := by simp only [Engine.back,Engine.back_nil]
  writeCost x t := by
    simp only [Engine.out,List.append_nil]
    exact token_rate anchor ((fields anchor).writeCost x []) (numbers.writeCost _ _)
  readCost x t := by
    simp only [Engine.back]
    exact token_rate anchor ((fields anchor).read_nil x) (numbers.readCost _ _)

def body := group.pair (metadata anchor)

theorem body_code (v : Frame (Fin M)) :
    (body anchor).code (v.group,v.info) = (Meta.headerFormat anchor).put (v.group,v.info) := rfl

theorem body_rate : (body anchor).rate = 1119 := by
  change group.rate + (metadata anchor).rate + 6 = 1119
  rw [show group.rate = 33 from rfl,show (metadata anchor).rate = 1080 from rfl]

def sendBody (v : Frame (Fin M)) (tailBits : Word) : Meter Word :=
  let data := push v.data tailBits
  let header := (body anchor).put (v.group,v.info) data.val
  ⟨true::header.val,data.ticks+header.ticks+8⟩

theorem sendBody_val (v : Frame (Fin M)) (rest : Word) :
    (sendBody anchor v rest).val = Meta.signed anchor v ++ rest := by
  simp only [sendBody,Engine.out,push_val,body_code,Meta.signed,Meta.header,
    List.cons_append,List.append_assoc]

theorem sendBody_cost (v : Frame (Fin M)) (rest : Word) :
    (sendBody anchor v rest).ticks ≤ 1130*(Meta.signed anchor v).length := by
  have h := (body anchor).writeCost (v.group,v.info) (push v.data rest).val
  rw [body_rate,body_code] at h
  simp only [sendBody,push_cost,Meta.signed,Meta.header,List.length_append,List.length_cons]
  omega

def send (v : Frame (Fin M)) (rest : Word) : Meter Word :=
  let a := push v.auth rest
  let text := sendBody anchor v a.val
  let n := size v.auth
  let w := binary.put n.val text.val
  ⟨w.val,a.ticks+text.ticks+n.ticks+w.ticks+12⟩

theorem send_val (v : Frame (Fin M)) (rest : Word) :
    (send anchor v rest).val = Meta.encode anchor v ++ rest := by
  simp only [send,Engine.out,size_val,push_val,sendBody_val,Meta.encode_eq,List.append_assoc]
  rfl

theorem send_cost (v : Frame (Fin M)) (rest : Word) :
    (send anchor v rest).ticks ≤ 1200*((Meta.encode anchor v).length+1) := by
  have text := sendBody_cost anchor v (push v.auth rest).val
  have num := binary.writeCost v.auth.length (sendBody anchor v (push v.auth rest).val).val
  change _ ≤ 5*((Meta.binary.put v.auth.length).length+1) at num
  simp only [send,size_val,size_cost,push_cost,Meta.encode_eq,List.length_append]
  omega

def read (u : Word) : Meter (Frame (Fin M) × Word) :=
  let n := binary.get u
  let h := (body anchor).get n.val.2.tail
  let d := pull h.val.1.2.payload h.val.2
  let a := pull n.val.1 d.val.2
  ⟨(⟨h.val.1.1,h.val.1.2,d.val.1,a.val.1⟩,a.val.2),n.ticks+h.ticks+d.ticks+a.ticks+16⟩

theorem shape (v : Frame (Fin M)) (rest : Word) :
    Meta.encode anchor v ++ rest = binary.code v.auth.length ++
      true :: ((body anchor).code (v.group,v.info) ++ (v.data ++ (v.auth ++ rest))) := by
  simp only [Meta.encode_eq,Meta.signed,Meta.header,List.cons_append,List.append_assoc]
  rfl

theorem read_val (v : Frame (Fin M)) (fit : v.fits) (rest : Word) :
    (read anchor (Meta.encode anchor v ++ rest)).val = (v,rest) := by
  have len : v.info.payload = v.data.length := fit.symm
  simp only [read,shape,Engine.back,List.tail_cons,len,pull_val]

theorem read_cost (v : Frame (Fin M)) (fit : v.fits) (rest : Word) :
    (read anchor (Meta.encode anchor v ++ rest)).ticks ≤
      1200*((Meta.encode anchor v).length+1) := by
  have len : v.info.payload = v.data.length := fit.symm
  have n := binary.readCost v.auth.length
    (true :: ((body anchor).code (v.group,v.info) ++ (v.data ++ (v.auth ++ rest))))
  have h := (body anchor).readCost (v.group,v.info) (v.data ++ (v.auth ++ rest))
  have whole := congrArg List.length (shape anchor v rest)
  simp only [List.length_append,List.length_cons] at whole
  rw [body_rate] at h
  have rate : binary.rate = 5 := rfl
  rw [rate] at n
  simp only [read,shape,Engine.back,List.tail_cons,len,pull_val,pull_cost]
  omega

end BeeKEMVariants.Dynamic.D1Wire.Codec
