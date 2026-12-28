module

public import Proofs.BeeKEMVariants.D1.Wire.CodecIntake

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Stage

variable {M Q z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {A : Type} {k : Code Word}

def localMax (M pk b L : ℕ) := 2*M+3+pk+b+8000*(L+M+3)

def wordSize (M pk b L largest : ℕ) := (max largest (localMax M pk b L)).size

structure Fits (x : Fin M) (pk b : ℕ) (v : Meta.Frame (Fin M)) (ω : ℕ) : Prop where
  header : ∀ i ∈ Meta.values x v.info, i < 2^ω
  localWords : ∀ i ≤ localMax M pk b (Meta.encode x v).length, i < 2^ω

theorem word_fit (x : Fin M) (pk b : ℕ) (v : Meta.Frame (Fin M)) {u : ℕ}
    (h : Meta.indexBits x v.info ≤ Meta.width u) :
    Fits x pk b v (wordSize M pk b (Meta.encode x v).length u) := by
  constructor
  · intro i hi
    have le := (Meta.width_le hi).trans h
    unfold Meta.width at le
    apply Nat.size_le.mp
    exact (show i.size ≤ u.size by omega).trans (Nat.size_le_size (le_max_left ..))
  intro i hi
  exact Nat.size_le.mp (Nat.size_le_size (hi.trans (le_max_right ..)))

theorem Fits.actual {x : Fin M} {pk b ω : ℕ} {v : Meta.Frame (Fin M)}
    (ok : Fits x pk b v ω) :
    v.group.length < 2^ω ∧ v.auth.length < 2^ω ∧ v.data.length < 2^ω ∧
    2*M+1 < 2^ω ∧ pk+b < 2^ω ∧ 8000*(Meta.encode x v).length < 2^ω := by
  have h := ok.localWords _ le_rfl
  rw [localMax,Meta.length_exact,Meta.contextBits] at h
  rw [Meta.length_exact,Meta.contextBits]
  omega

theorem main_width (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (pub : tr.Posted q a) (W : Wire P) (k : Code Word) (group auth : Word) :
    let v := Meta.message tr W q a k group auth
    Fits tr.anchor k.width (bits z) v (wordSize M k.width (bits z)
      (Meta.encode tr.anchor v).length (Meta.maxMain M q.val (Meta.keySize tr q a k))) :=
  word_fit _ _ _ _ (Meta.index_upper tr pub _)

theorem note_width {α β γ : Type} (tr : Trace Q M α β γ A) {l : ℕ} (last : l ≤ Q)
    {note : Head.Note (Fin M) Unit} (mem : note ∈ Meta.allPapers tr l)
    (pk b : ℕ) (group auth : Word) :
    let v := Meta.attach (tr.base l).state note group auth
    Fits tr.anchor pk b v (wordSize M pk b
      (Meta.encode tr.anchor v).length (Meta.maxAux M l)) := by
  obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp mem
  exact word_fit _ _ _ _ (Meta.aux_upper tr last hy group auth)

end BeeKEMVariants.Dynamic.D1Wire.Codec
