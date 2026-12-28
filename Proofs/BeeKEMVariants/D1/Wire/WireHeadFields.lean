module

public import Proofs.BeeKEMVariants.D1.Wire.WireHeadCodec
public import Proofs.BeeKEMVariants.D1.Transport.Name

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Meta
open Proofs.BeeKEM.Variants.C1.Head
open LocalName

variable {M : ℕ} (anchor : Fin M)

inductive Operation (U : Type) where
  | join (removed threshold : ℕ)
  | update
  | grant (target : U) (joined removed byIssuer : ℕ)
  | remove (target : U)

abbrev Edit (U : Type) := Stage.Change ⊕ List (Name U)

structure Main (U : Type) where
  op : Operation U
  prior : ℕ
  structural : ℕ
  leaves : ℕ
  edit : Edit U
  payloadBits : ℕ

structure Record (U : Type) where
  header : LocalName.Header U
  kind : Unit ⊕ Main U

def Record.payload {U : Type} (h : Record U) := h.kind.elim (fun _ ↦ 0) Main.payloadBits

def slotCount {U : Type} (e : Edit U) := e.elim (fun _ ↦ 0) List.length

def user : Format (Fin M) ℕ :=
  uint.map Fin.val (fun i ↦ if h : i < M then ⟨i,h⟩ else anchor)
    (by intro x; simp only [dite_eq_left x.isLt])

def address := (user anchor).pair uint
def reference := (address anchor).alt uint

def empty : Format Unit ℕ := ⟨fun _ ↦ [],fun xs ↦ ((),xs),fun _ _ ↦ rfl⟩

@[simp] theorem address_len (x : Name (Fin M)) : ((address anchor).put x).length = 2 := rfl

theorem ref_len (x : Ref (Fin M)) : ((reference anchor).put x).length ≤ 3 := by
  cases x
  · exact Nat.le_refl 3
  exact Nat.le_succ 2

def heads : Format (LocalName.Header (Fin M)) ℕ :=
  ((address anchor).pair ((reference anchor).many uint
    (by intro x; cases x <;> exact Nat.zero_lt_succ _))).map
      (fun h ↦ (h.name,h.refs)) (fun x ↦ ⟨x.1,x.2⟩) (by intro h; rfl)

def operations : Format (Operation (Fin M)) ℕ :=
  (((uint.pair uint).alt empty).alt
    (((user anchor).pair (uint.pair (uint.pair uint))).alt (user anchor))).map
      (fun op ↦ match op with
        | .join r t => .inl (.inl (r,t))
        | .update => .inl (.inr ())
        | .grant x j r s => .inr (.inl (x,j,r,s))
        | .remove x => .inr (.inr x))
      (fun e ↦ match e with
        | .inl (.inl (r,t)) => .join r t
        | .inl (.inr ()) => .update
        | .inr (.inl (x,j,r,s)) => .grant x j r s
        | .inr (.inr x) => .remove x)
      (by intro op; cases op <;> rfl)

def changes : Format Stage.Change ℕ :=
  ((empty.alt empty).alt (uint.alt uint)).map
    (fun c ↦ match c with
      | .keep => .inl (.inl ())
      | .grow => .inl (.inr ())
      | .replace v => .inr (.inl v)
      | .shrink v => .inr (.inr v))
    (fun e ↦ match e with
      | .inl (.inl ()) => .keep
      | .inl (.inr ()) => .grow
      | .inr (.inl v) => .replace v
      | .inr (.inr v) => .shrink v)
    (by intro c; cases c <;> rfl)

def edits : Format (Edit (Fin M)) ℕ :=
  changes.alt ((address anchor).many uint (fun _ ↦ by rw [address_len]; decide))

def details : Format (Main (Fin M)) ℕ :=
  ((operations anchor).pair (uint.pair (uint.pair (uint.pair
      ((edits anchor).pair uint))))).map
    (fun d ↦ (d.op,d.prior,d.structural,d.leaves,d.edit,d.payloadBits))
    (fun (op,b,c,n,e,k) ↦ ⟨op,b,c,n,e,k⟩) (by intro d; rfl)

def fields : Format (Record (Fin M)) ℕ :=
  ((heads anchor).pair (empty.alt (details anchor))).map
    (fun h ↦ (h.header,h.kind)) (fun p ↦ ⟨p.1,p.2⟩) (by intro h; rfl)

private theorem refs_bound (rs : List (Ref (Fin M))) :
    (rs.flatMap (reference anchor).put).length ≤ 3*rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have := ref_len anchor r
    omega

theorem heads_bound (h : LocalName.Header (Fin M)) :
    ((heads anchor).put h).length ≤ 3 + 3*h.refs.length := by
  change ((address anchor).put h.name ++ h.refs.length ::
    h.refs.flatMap (reference anchor).put).length ≤ _
  rw [List.length_append,address_len,List.length_cons]
  have := refs_bound anchor h.refs
  omega

private theorem entries_len (es : List (Name (Fin M))) :
    (es.flatMap (address anchor).put).length = 2*es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,address_len,ih]
    omega

private theorem operation_bound (o : Operation (Fin M)) :
    ((operations anchor).put o).length ≤ 6 := by
  cases o <;> norm_num [operations,Format.map,Format.alt,Format.pair,empty,user,uint,Format.atom]

theorem edits_bound (e : Edit (Fin M)) :
    ((edits anchor).put e).length ≤ 4 + 2*slotCount e := by
  cases e with
  | inl c =>
    change (changes.put c).length + 1 ≤ 4 + 2*0
    cases c <;> norm_num [changes,Format.map,Format.alt,Format.pair,empty,uint,Format.atom]
  | inr es =>
    change (1 :: es.length :: es.flatMap (address anchor).put).length ≤ 4 + 2*es.length
    rw [List.length_cons,List.length_cons,entries_len]
    omega

theorem details_bound (d : Main (Fin M)) :
    ((details anchor).put d).length ≤ 14 + 2*slotCount d.edit := by
  have h₁ := operation_bound anchor d.op
  have h₂ := edits_bound anchor d.edit
  simp only [details,Format.map,Format.pair,uint,Format.atom,List.length_append,
    List.length_cons,List.length_nil]
  omega

theorem real_fields_bound (h : LocalName.Header (Fin M)) (d : Main (Fin M)) :
    ((fields anchor).put ⟨h,.inr d⟩).length ≤ 18 + 3*h.refs.length + 2*slotCount d.edit := by
  change ((heads anchor).put h ++ 1 :: (details anchor).put d).length ≤ _
  rw [List.length_append,List.length_cons]
  have := heads_bound anchor h
  have := details_bound anchor d
  omega

theorem note_fields_bound (h : LocalName.Header (Fin M)) :
    ((fields anchor).put ⟨h,.inl ()⟩).length ≤ 4 + 3*h.refs.length := by
  change ((heads anchor).put h ++ [0]).length ≤ _
  rw [List.length_append,List.length_singleton]
  have := heads_bound anchor h
  omega

end BeeKEMVariants.Dynamic.D1Wire.Meta
