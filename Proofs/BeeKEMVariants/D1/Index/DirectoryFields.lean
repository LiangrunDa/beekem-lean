module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryWire

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Wire

open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire.Meta

variable {M : Nat} (x : Fin M)

def target : Operation (Fin M) → Option (Fin M)
  | .grant y .. | .remove y => some y
  | _ => none

def leaves : D1Wire.Meta.Edit (Fin M) → List (Name (Fin M))
  | .inl _ => []
  | .inr ns => ns

def who (v : Frame (Fin M)) := v.info.kind.elim (fun _ ↦ none) (fun d ↦ target d.op)
def names (v : Frame (Fin M)) := v.info.kind.elim (fun _ ↦ []) (fun d ↦ leaves d.edit)

def personBits : Option (Fin M) → Nat
  | none => 0
  | some y => width y.val

def leafBits (es : List (Name (Fin M))) :=
  (es.map fun e ↦ width e.1.val + width e.2).sum

theorem target_charge (op : Operation (Fin M)) :
    personBits (target op) ≤ mass ((operations x).put op) := by
  cases op with
  | join | update => exact Nat.zero_le _
  | grant y j r b =>
    change width y.val ≤ mass [1,0,y.val,j,r,b]
    rw [mass_cons,mass_cons,mass_cons]
    omega
  | remove y =>
    change width y.val ≤ mass [1,1,y.val]
    rw [mass_cons,mass_cons,mass_cons]
    omega

theorem leaf_charge (es : List (Name (Fin M))) :
    leafBits es = mass (es.flatMap (address x).put) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons,mass_append,← ih]
    change leafBits (e :: es) = mass [e.1.val,e.2] + leafBits es
    rw [mass_cons,mass_cons,leafBits,List.map_cons,List.sum_cons]
    rfl

theorem edit_charge (e : D1Wire.Meta.Edit (Fin M)) : leafBits (leaves e) ≤ mass ((edits x).put e) := by
  cases e with
  | inl => exact Nat.zero_le _
  | inr es =>
    change leafBits es ≤ mass (1 :: es.length :: es.flatMap (address x).put)
    rw [mass_cons,mass_cons,leaf_charge x es]
    omega

theorem detail_charge (d : Main (Fin M)) :
    personBits (target d.op) + leafBits (leaves d.edit) ≤ mass ((details x).put d) := by
  change _ ≤ mass ((operations x).put d.op ++ d.prior :: d.structural :: d.leaves ::
    ((edits x).put d.edit ++ [d.payloadBits]))
  rw [mass_append,mass_cons,mass_cons,mass_cons,mass_append]
  have a := target_charge x d.op
  have b := edit_charge x d.edit
  omega

theorem combined_bits (v : Frame (Fin M)) :
    wireBits (cachePacket v) + personBits (who v) + leafBits (names v) ≤ metadataBits x v.info := by
  apply le_trans _ (meta_mass x v)
  have h := packet_bound x v
  unfold who names
  cases r : v.info with
  | mk header k =>
    rw [r] at h
    dsimp only at h
    cases k with
    | inl =>
      change wireBits _ + 0 + 0 ≤ mass ((heads x).put header ++ [0])
      rw [mass_append]
      omega
    | inr d =>
      change wireBits _ + personBits (target d.op) + leafBits (leaves d.edit) ≤
        mass ((heads x).put header ++ 1 :: (details x).put d)
      rw [mass_append,mass_cons]
      have := detail_charge x d
      omega

def positions (s : Book) : List (Name (Fin M)) → List (Option Handle) × Nat
  | [] => ([],1)
  | e :: es =>
    let place := s.search (.inl e)
    let rest := positions s es
    (place.1 :: rest.1,place.2 + rest.2 + 1)

theorem positions_spec {b : Book} (ok : b.Valid) (es : List (Name (Fin M))) :
    (positions b es).1 = es.map (fun e ↦ b.resolve (.inl e)) ∧
      (positions b es).2 ≤ 13*leafBits es + 1 := by
  induction es with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons e es ih =>
    obtain ⟨hit,cost⟩ := ok.search (.inl e)
    refine ⟨congrArg₂ List.cons hit ih.1,?_⟩
    have one : 1 ≤ width e.1.val := Nat.succ_pos _
    have two : 1 ≤ width e.2 := Nat.succ_pos _
    change _ ≤ 4*(width e.1.val + (1 + width e.2)) + 12 at cost
    have tail := ih.2
    rw [positions,leafBits,List.map_cons,List.sum_cons]
    unfold leafBits at tail
    dsimp only
    omega

theorem positions_stable {b c : Book} (ok : b.Valid) (new : c.Valid) (ext : b.Extends c)
    (es : List (Name (Fin M))) (found : ∀ e ∈ es, ∃ h, b.resolve (.inl e) = some h) :
    (positions c es).1 = (positions b es).1 := by
  rw [(positions_spec ok _).1,(positions_spec new _).1]
  apply List.map_congr_left
  intro e mem
  obtain ⟨h,hit⟩ := found e mem
  exact (ext.address hit).trans hit.symm

end BeeKEMVariants.Dynamic.Directory.Wire
