module

public import Proofs.BeeKEMVariants.D1.Wire.CodecOrder

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM Proofs.BeeKEM.Security.PPT Controller Stage

def parentD : Descriptor := ((some (),some ((),())),some ((),()))
def memberD : Descriptor := ((some (),none),none)
def sessionD : Descriptor := ((none,some ((),())),none)

def offsets (M : ℕ) : List ℕ → Plan → Meter Plan
  | [],t => ⟨t,1⟩
  | i::is,t =>
    let r := offsets M is t
    ⟨(M-i,parentD)::r.val,r.ticks+10⟩

theorem offsets_spec (M : ℕ) (xs : List ℕ) (t : Plan) :
    (offsets M xs t).val = xs.map (fun i ↦ (M-i,parentD)) ++ t ∧
    (offsets M xs t).ticks = 10*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [offsets,ih.1,ih.2,List.map_cons,List.cons_append,List.length_cons,
      true_and]
    omega

def arrange (M : ℕ) (xs : List ℕ) (live : Bool) : Meter Plan :=
  let r := offsets M xs (if live then [(0,memberD)] else [])
  ⟨if live then (M,sessionD)::r.val else r.val, r.ticks+12⟩

theorem arrange_cost (M : ℕ) (xs : List ℕ) (live : Bool) :
    (arrange M xs live).ticks = 10*xs.length+13 := by
  rw [arrange]
  simp only [(offsets_spec ..).2,Nat.add_assoc]

theorem arrange_spec {P W : Type} (M : ℕ) (d : Finset ℕ) (live : Bool)
    (pk : P → Word) (box : W → Word) (c : Content P W) :
    (arrange M (d.sort (· ≤ ·)) live).val =
      (represent pk box (c.patch M d live)).map patternFor := by
  cases live <;>
    simp only [arrange,Bool.false_eq_true,ite_false,ite_true,(offsets_spec ..).1,
      represent,Content.patch,List.nil_append,List.cons_append,List.map_append,
      List.map_map,List.map_nil,List.map_cons,List.append_nil] <;> rfl

variable {M : ℕ}

def plan (h : Meta.Record (Fin M)) : Meter Plan :=
  match h.kind with
  | .inl _ => ⟨[],3⟩
  | .inr d =>
    let a := ordered d.leaves d.edit
    let r := arrange M a.val (d.op.event h.header.name.1).row.isSome
    ⟨r.val,a.ticks+r.ticks+14⟩

def Plans (h : Meta.Record (Fin M)) (xs : Patch Word Word) : Prop :=
  (plan h).val = xs.map patternFor ∧ (plan h).ticks ≤ 50*(xs.length+1)

theorem plans_aux (h : Meta.Record (Fin M)) (aux : h.kind = .inl ()) : Plans h [] := by
  simp only [Plans,plan,aux,List.map_nil,List.length_nil]
  decide

theorem plans_record {Q : ℕ} {α β γ A : Type} (tr : Trace Q M α β γ A)
    {q : Fin Q} {a : Variants.C1.Event (Fin M)} (pub : tr.Posted q a)
    (pk : α → Word) (box : γ → Word) (n : ℕ) :
    Plans (Meta.record tr q a n) (represent pk box (tr.patch q)) := by
  obtain ⟨eq,le⟩ := ordered_spec (admissible_edit tr pub)
  rw [Meta.dirty_eq tr pub] at eq le
  simp only [Plans,plan,Meta.record,Meta.mainData,eq,Meta.author_count tr pub,
    Meta.operation_event,arrange_cost,Finset.length_sort]
  constructor
  · rw [patch_eq tr pub,live_eq tr pub]
    exact arrange_spec ..
  rw [represent,List.length_map,patch_length tr pub]
  omega

end BeeKEMVariants.Dynamic.D1Wire.Codec
