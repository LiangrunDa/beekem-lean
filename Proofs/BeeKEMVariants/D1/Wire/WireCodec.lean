module

public import Proofs.BeeKEMVariants.D1.Wire.WireFields

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire

open Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret PPT
open Controller Stage

variable {P W : Type} {p b M : ℕ}

structure Code (α : Type) where
  raw : α → Word
  width : ℕ
  write : α → Word
  read : Word → Word × Word
  ok : α → Prop
  size : ∀ x, ok x → (write x).length = width
  undo : ∀ x, ok x → ∀ tail, read (write x ++ tail) = (raw x,tail)

def fixed {α : Type} (f : α → Word) (n : ℕ) : Code α where
  raw := f
  width := n
  write := f
  read u := (u.take n,u.drop n)
  ok x := (f x).length = n
  size _ h := h
  undo _ h _ := Prod.ext (List.take_left' h) (List.drop_left' h)

def padded {α : Type} (f : α → Word) (p : ℕ) : Code α where
  raw := f
  width := p+1
  write x := List.replicate (p-(f x).length) false ++ true :: f x
  read u := (((u.take (p+1)).dropWhile (!·)).tail,u.drop (p+1))
  ok x := (f x).length ≤ p
  size x h := by simp only [List.length_append,List.length_replicate,List.length_cons]; omega
  undo x h t := by
    have len : (List.replicate (p-(f x).length) false ++ true :: f x).length = p+1 := by
      simp only [List.length_append,List.length_replicate,List.length_cons]
      omega
    rw [List.take_left' len,List.drop_left' len]
    simp

def words (b : ℕ) : Code (Bits b) := fixed List.ofFn b

theorem words_ok (v : Bits b) : (words b).ok v := List.length_ofFn

variable (k : Code P) (w : Code W)

def render (f : P → Word) (g : W → Word) (u : Packet P W) : Packet Word Word where
  recipient := u.recipient.map f
  boxes s := (u.boxes s).map (Prod.map f g)

def represent (f : P → Word) (g : W → Word) (xs : Patch P W) : Patch Word Word :=
  xs.map fun v ↦ (v.1,render f g v.2)

theorem represent_injective {f : P → Word} {g : W → Word} (hf : Function.Injective f)
    (hg : Function.Injective g) : Function.Injective (represent f g) := by
  have all : Function.Injective (render f g) := by
    rintro ⟨p,a⟩ ⟨q,c⟩ eq
    obtain ⟨r,s⟩ := Packet.mk.inj eq
    have same : p = q := by
      cases p <;> cases q <;> simp_all only [Option.map_none,Option.map_some,
        Option.some.injEq,hf.eq_iff,reduceCtorEq]
    have boxes : a = c := by
      funext j
      have h := congrFun s j
      dsimp only at h
      cases he : a j <;> cases hd : c j <;>
        simp [he,hd,Prod.map,hf.eq_iff,hg.eq_iff,Prod.ext_iff] at h ⊢
      exact h
    rw [same,boxes]
  apply List.map_injective_iff.mpr
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  obtain ⟨e,r⟩ := Prod.mk.inj eq
  exact Prod.ext e (all r)

def encodeBox (x : P × W) : Word := k.write x.1 ++ w.write x.2

def writePacket (u : Packet P W) : Word :=
  (u.recipient.elim [] k.write) ++
  ((u.boxes false).elim [] (encodeBox k w)) ++
  ((u.boxes true).elim [] (encodeBox k w))

def write (xs : Patch P W) : Word :=
  xs.flatMap fun x ↦ writePacket k w x.2

def readBox (u : Word) : (Word × Word) × Word :=
  let (p,v) := k.read u
  let (x,t) := w.read v
  ((p,x),t)

def readRow (u : Word) : Packet Word Word × Word :=
  let (p,v) := k.read u
  let (l,y) := readBox k w v
  let (r,t) := readBox k w y
  (parentPacket p l r,t)

def readRows (M : ℕ) : List ℕ → Word → Patch Word Word × Word
  | [],u => ([],u)
  | i::is,u =>
    let (x,v) := readRow k w u
    let (ys,t) := readRows M is v
    ((M-i,x)::ys,t)

def read (M : ℕ) (d : Finset ℕ) (live : Bool) (u : Word) : Patch Word Word × Word :=
  if live then
    let (top,v) := readBox k w u
    let (ys,y) := readRows k w M (d.sort (· ≤ ·)) v
    let (pk,t) := k.read y
    ((M,sessionPacket top)::(ys ++ [(0,memberPacket pk)]),t)
  else readRows k w M (d.sort (· ≤ ·)) u

variable {k w} {c : Content P W}

structure Valid (k : Code P) (w : Code W) (c : Content P W) : Prop where
  personal : k.ok c.personal
  key : ∀ i, k.ok (c.key i)
  box : ∀ i s, k.ok (c.box i s).1 ∧ w.ok (c.box i s).2
  top : k.ok c.top.1 ∧ w.ok c.top.2

private theorem read_box {x : P × W} (h : k.ok x.1 ∧ w.ok x.2) (t : Word) :
    readBox k w (encodeBox k w x ++ t) = (Prod.map k.raw w.raw x,t) := by
  simp only [readBox,encodeBox,List.append_assoc,k.undo _ h.1,w.undo _ h.2]
  rfl

private theorem read_row (h : Valid k w c) (M i : ℕ) (t : Word) :
    readRow k w (writePacket k w (c.row M i).2 ++ t) =
      (render k.raw w.raw (c.row M i).2,t) := by
  simp only [Content.row,parentPacket,writePacket,Option.elim_some,Bool.false_eq_true,
    ite_true,ite_false,List.append_assoc,readRow,k.undo _ (h.key i)]
  rw [read_box (h.box i false),read_box (h.box i true)]
  congr 2
  funext s
  cases s <;> rfl

private theorem read_rows (h : Valid k w c) (M : ℕ) (is : List ℕ) (t : Word) :
    readRows k w M is (write k w (is.map (c.row M)) ++ t) =
      (represent k.raw w.raw (is.map (c.row M)),t) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change readRows k w M (i::is)
      ((writePacket k w (c.row M i).2 ++ write k w (is.map (c.row M))) ++ t) = _
    simp only [readRows,List.append_assoc,read_row h,ih]
    rfl

theorem read_write (h : Valid k w c) (M : ℕ) (d : Finset ℕ) (live : Bool) (t : Word) :
    read k w M d live (write k w (c.patch M d live) ++ t) =
      (represent k.raw w.raw (c.patch M d live),t) := by
  cases live
  · simpa [read,Content.patch] using read_rows h M (d.sort (· ≤ ·)) t
  let xs := (d.sort (· ≤ ·)).map (c.row M)
  have e : write k w (c.patch M d true) =
      encodeBox k w c.top ++ (write k w xs ++ k.write c.personal) := by
    simp [Content.patch,write,xs,writePacket,sessionPacket,memberPacket]
  rw [e,read,ite_eq_left rfl,List.append_assoc,read_box h.top,List.append_assoc]
  dsimp only [xs]
  simp only [read_rows h,k.undo _ h.personal]
  simp [Content.patch,represent,render,sessionPacket,memberPacket]
  funext s
  cases s <;> rfl

private theorem write_rows (h : Valid k w c) (M : ℕ) (is : List ℕ) :
    (write k w (is.map (c.row M))).length = is.length * (3*k.width + 2*w.width) := by
  induction is with
  | nil => simp [write]
  | cons i is ih =>
    change (writePacket k w (c.row M i).2 ++ write k w (is.map (c.row M))).length = _
    rw [List.length_append,ih,List.length_cons,Nat.succ_mul is.length _]
    simp only [Content.row,parentPacket,writePacket,Option.elim_some,Bool.false_eq_true,
      ite_true,ite_false,encodeBox,List.length_append,k.size _ (h.key i),
      k.size _ (h.box i false).1,k.size _ (h.box i true).1,
      w.size _ (h.box i false).2,w.size _ (h.box i true).2]
    omega

def payload (p b a : ℕ) (live : Bool) :=
  a * (3*p + 2*b) + live.toNat * (2*p+b)

theorem write_length (h : Valid k w c) (M : ℕ) (d : Finset ℕ) (live : Bool) :
    (write k w (c.patch M d live)).length = payload k.width w.width d.card live := by
  have rows := write_rows h M (d.sort (· ≤ ·))
  rw [Finset.length_sort] at rows
  cases live
  · simpa [Content.patch,payload] using rows
  have e : write k w (c.patch M d true) =
      encodeBox k w c.top ++ (write k w ((d.sort (· ≤ ·)).map (c.row M)) ++
        k.write c.personal) := by
    simp [Content.patch,write,writePacket,sessionPacket,memberPacket]
  rw [e,List.length_append,List.length_append,rows,encodeBox,List.length_append,
    k.size _ h.top.1,w.size _ h.top.2,k.size _ h.personal]
  simp only [payload,Bool.toNat_true,one_mul]
  omega

end BeeKEMVariants.Dynamic.D1Wire
