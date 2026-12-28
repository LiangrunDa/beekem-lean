module

public import Proofs.BeeKEM.Security.RootPlacement
public import Proofs.BeeKEM.Security.Snapshot
public import Proofs.BeeKEM.Security.NetworkDepth

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {P : Suite} {U : Type} {N : Network U P} {ops : Nat → Action U P}
  {s : View} {i j d : Nat} {v : Version P} {p : P.PK}

def broadcasts (N : Network U P) (s : View) : List (Version P) :=
  s.sort.flatMap fun i ↦ (N.msg i).versions

theorem mem_broadcasts : v ∈ broadcasts N s ↔ ∃ i ∈ s, v ∈ (N.msg i).versions := by
  simp [broadcasts]

def Layer (N : Network U P) (i d : Nat) (p : P.PK) : Prop :=
  ∃ v, (N.msg i).versions[d]? = some v ∧ v.pk = p

def IsGroup (N : Network U P) (s : View) (p : P.PK) : Prop :=
  ∃ i ∈ s, Layer N i 0 p

def OtherGroup (N : Network U P) (s : View) (c : Nat) (p : P.PK) : Prop :=
  ∃ i ∈ s, i ≠ c ∧ Layer N i 0 p

theorem Layer.internal (h : Layer N i d p) (hi : i ∈ s) : Internal (broadcasts N s) p := by
  obtain ⟨w, he, hp⟩ := h
  exact ⟨w, mem_broadcasts.mpr ⟨i, hi, List.mem_iff_getElem?.mpr ⟨_, he⟩⟩, hp⟩

theorem internal_iff :
    Internal (broadcasts N s) p ↔ ∃ i ∈ s, ∃ d, Layer N i d p := by
  constructor
  · rintro ⟨v, hv, he⟩
    obtain ⟨i, hi, hm⟩ := mem_broadcasts.mp hv
    obtain ⟨d, hd⟩ := List.mem_iff_getElem?.mp hm
    exact ⟨i, hi, d, v, hd, he⟩
  · rintro ⟨i, hi, d, hd⟩
    exact hd.internal hi

inductive Slot (U : Type) where
  | person (x : U) (n : Nat)
  | layer (i d : Nat)
  | spare (i d : Nat)

variable [DecidableEq U]

def Registered (N : Network U P) (s : View) (p : P.PK) : Prop := ∃ x, HasPersonal N s x p

def IssuedAt (N : Network U P) (ops : Nat → Action U P) (s : View) (p : P.PK) : Slot U → Prop
  | .person x n => n ∈ N.issued s x ∧ N.personal x n = some p
  | .layer i d => i ∈ s ∧ Layer N i d p
  | .spare i d => i ∈ s ∧ ∃ u τ, ops i = .update u τ ∧ 0 < d ∧
      d ≤ (N.materialize (N.dag.past i)).depth ∧ τ.dummy d = p

def Fresh (N : Network U P) (ops : Nat → Action U P) (s : View) : Prop :=
  ∀ p a b, IssuedAt N ops s p a → IssuedAt N ops s p b → a = b

namespace Fresh

theorem personal (h : Fresh N ops s) : DistinctPersonal N s := by
  intro x y i j k hi hj hx hy
  exact Slot.person.inj (h k (.person x i) (.person y j) ⟨hi, hx⟩ ⟨hj, hy⟩)

end Fresh

structure SeparatedKeys (N : Network U P) (ops : Nat → Action U P) (s : View) : Prop where
  owner : ∀ x y i j p, i ∈ N.issued s x → j ∈ N.issued s y →
    N.personal x i = some p → N.personal y j = some p → x = y
  layer : ∀ p i d a, IssuedAt N ops s p (.layer i d) → IssuedAt N ops s p a →
    Slot.layer i d = a
  dummy : ∀ p i d a, IssuedAt N ops s p (.spare i d) → IssuedAt N ops s p a →
    Slot.spare i d = a

theorem Fresh.separated (h : Fresh N ops s) : SeparatedKeys N ops s where
  owner x y i j p hi hj hx hy := (h.personal x y i j p hi hj hx hy).1
  layer p i d := h p (.layer i d)
  dummy p i d := h p (.spare i d)

namespace SeparatedKeys

theorem different (h : SeparatedKeys N ops s) :
    DistinctVersions (Registered N s) (broadcasts N s) where
  separate k hp hi := by
    obtain ⟨x, n, hn, he⟩ := hp
    obtain ⟨i, hi, d, hd⟩ := internal_iff.mp hi
    cases h.layer k i d (.person x n) ⟨hi, hd⟩ ⟨hn, he⟩
  same v hv w hw eq := by
    obtain ⟨i, hi, hvi⟩ := mem_broadcasts.mp hv
    obtain ⟨j, hj, hwj⟩ := mem_broadcasts.mp hw
    obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp hvi
    obtain ⟨b, hb⟩ := List.mem_iff_getElem?.mp hwj
    obtain ⟨rfl, rfl⟩ := Slot.layer.inj
      (h.layer v.pk i a (.layer j b) ⟨hi, v, ha, rfl⟩ ⟨hj, w, hb, eq.symm⟩)
    exact Option.some.inj (ha.symm.trans hb)

theorem spare (h : SeparatedKeys N ops s) (hi : i ∈ s) (u : U) (τ : Tape P)
    (he : ops i = .update u τ) (d : Nat) (pos : 0 < d)
    (hd : d ≤ (N.materialize (N.dag.past i)).depth) :
    ¬ (Registered N s (τ.dummy d) ∨ Internal (broadcasts N s) (τ.dummy d)) := by
  have hr : IssuedAt N ops s (τ.dummy d) (.spare i d) := ⟨hi, u, τ, he, pos, hd, rfl⟩
  rintro (⟨x, n, hn, eq⟩ | h0)
  · cases h.dummy _ i d (.person x n) hr ⟨hn, eq⟩
  · obtain ⟨j, hj, a, ha⟩ := internal_iff.mp h0
    cases h.dummy _ i d (.layer j a) hr ⟨hj, ha⟩

theorem subgroup (h : SeparatedKeys N ops s) (hi : i ∈ s) (v : Version P)
    (hv : v ∈ (N.msg i).versions.tail) : ¬ IsGroup N s v.pk := by
  rintro ⟨j, hj, he⟩
  obtain ⟨d, hd⟩ := List.mem_iff_getElem?.mp hv
  have l : Layer N i (d+1) v.pk := ⟨v, by simpa using hd, rfl⟩
  cases h.layer _ i (d+1) (.layer j 0) ⟨hi, l⟩ ⟨hj, he⟩

end SeparatedKeys

namespace Fresh

theorem different (h : Fresh N ops s) :
    DistinctVersions (Registered N s) (broadcasts N s) :=
  h.separated.different

theorem spare (h : Fresh N ops s) (hi : i ∈ s) (u : U) (τ : Tape P)
    (he : ops i = .update u τ) (d : Nat) (pos : 0 < d)
    (hd : d ≤ (N.materialize (N.dag.past i)).depth) :
    ¬ (Registered N s (τ.dummy d) ∨ Internal (broadcasts N s) (τ.dummy d)) :=
  h.separated.spare hi u τ he d pos hd

theorem subgroup (h : Fresh N ops s) (hi : i ∈ s) (v : Version P)
    (hv : v ∈ (N.msg i).versions.tail) : ¬ IsGroup N s v.pk :=
  h.separated.subgroup hi v hv

theorem others {q : P.PK} (h : Fresh N ops s) (hi : i ∈ s) (he : Layer N i 0 q)
    (hp : OtherGroup N s i p) :
    Internal (broadcasts N s) p ∧ IsGroup N s p ∧ p ≠ q := by
  obtain ⟨j, hj, ne, layer⟩ := hp
  refine ⟨layer.internal hj, ⟨j, hj, layer⟩, ?_⟩
  rintro rfl
  exact ne (Slot.layer.inj (h _ (.layer j 0) (.layer i 0) ⟨hj, layer⟩ ⟨hi, he⟩)).1

end Fresh

theorem registered_creator (N : Network U P) (s : View) : Registered N s N.initial :=
  ⟨N.creator, 0, by simp [Network.issued, Network.personal], by simp [Network.personal]⟩

theorem registered_fresh (hi : i ∈ s) {x : U} (he : (N.msg i).fresh = some (x, p)) :
    Registered N s p := by
  have eq : N.personal x (i+1) = some p := by simp [Network.personal, he]
  exact ⟨x, i+1, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ hi), by simp [eq]⟩, eq⟩

theorem materialize_space (N : Network U P) (s : View) : (N.materialize s).space = true := by
  have fit := materialize_fits N s
  apply (capacity fit.perfect).2.mpr
  rw [fit.height]
  exact Nat.le_pow_clog (by decide) _

theorem head_layer {K : Keys P} {u : U} {τ : Tape P} (hi : i ∈ s)
    (hh : N.Honest K ops s) (up : ops i = .update u τ) :
    let t := N.materialize (N.dag.past i)
    Layer N i 0 (τ.key t.depth) ∧
      (N.materialize (N.dag.atEvent i)).root = some (τ.key t.depth) := by
  obtain ⟨enable, send⟩ := hh i hi
  rw [up] at enable send
  let t := N.materialize (N.dag.past i)
  have mem : t.Member u := enable
  have space : t.space = true := materialize_space _ _
  have pos : 0 < t.depth := by
    obtain ⟨p, hp⟩ := mem
    revert hp space
    cases t <;> simp [Tree.key, Tree.space, Tree.depth]
  have len := Tree.plan_length (K := K) (τ := τ) (materialize_fits N (N.dag.past i)).perfect u
  have top := Tree.plan_top (K := K) (τ := τ) t u
  constructor
  · rw [Layer, send, Action.send, Message.versions]
    change ∃ v, (t.plan K u τ).path.layers[0]? = some v ∧ v.pk = τ.key t.depth
    have h0 : 0 < (t.plan K u τ).path.layers.length := len.symm ▸ pos
    unfold Patch.top at top
    cases e : (t.plan K u τ).path.layers with
    | nil => rw [e] at h0; contradiction
    | cons v vs => exact ⟨v, rfl, by simpa [e] using top⟩
  · rw [Network.at_event, send, Action.apply_send]
    exact Tree.root_update mem

end Proofs.BeeKEM.Security
