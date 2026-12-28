module

public import Proofs.BeeKEM.Security.SelectLevelsEngine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

theorem prefix_pass {Q : Nat → Nat → P.PK → Bool} {op : Nat} {pk : P.PK}
    {d : Nat} {f : Fin h → Version P} :
    Gate.Pass Q op (prefixPatch pk d f) ↔
      ∀ l : Fin h, l.val < d → ∀ p ∈ (f l).boxes.map Prod.fst, Q op l.val p = true := by
  simp only [Gate.Pass, prefixPatch, List.reverse_reverse, List.getElem?_eq_some_iff]
  constructor
  · intro ok l lt
    apply ok l.val (f l)
    exact ⟨by simpa only [List.length_take, List.length_ofFn] using lt_min lt l.isLt,
      by rw [List.getElem_take, List.getElem_ofFn]⟩
  · rintro ok j _ ⟨hj, rfl⟩
    rw [List.getElem_take, List.getElem_ofFn]
    apply ok
    simp only [List.length_take, List.length_ofFn] at hj
    exact (lt_min_iff.mp hj).1

theorem compare_prefix {Q : Nat → Nat → P.PK → Bool} {op : Nat} {pk : P.PK}
    {d : Nat} {f g : Fin h → Version P}
    (keys : ∀ l : Fin h, l.val < d → (f l).boxes.map Prod.fst = (g l).boxes.map Prod.fst)
    (agree : ∀ l : Fin h, l.val < d →
      (∀ p ∈ (f l).boxes.map Prod.fst, Q op l.val p = true) → f l = g l) :
    (Gate.Pass Q op (prefixPatch pk d f) → prefixPatch pk d f = prefixPatch pk d g) ∧
    (¬ Gate.Pass Q op (prefixPatch pk d f) → ¬ Gate.Pass Q op (prefixPatch pk d g)) := by
  simp only [prefix_pass]
  refine ⟨fun ok ↦ ?_, fun bad good ↦ bad (fun l lt ↦ by rw [keys l lt]; exact good l lt)⟩
  unfold prefixPatch
  congr 2
  apply List.ext_getElem
  · simp
  intro j hj hk
  have lt : j < d := by
    rw [List.length_take] at hj
    exact (lt_min_iff.mp hj).1
  rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
  exact agree _ lt (ok _ lt)

variable (M : Profile m q) (hh : 0 < h) (fill : P.SK) {K : Keys P}
    {x : Draw P m q h} (op : Nat) (l : Fin h) (ps : List P.PK)

theorem route_eq (tab : Table P m q h) (p : P.PK) (ok : check M tab op l.val p = true) :
    route M hh (Repeated.slot q op) tab l p = address (Repeated.slot q op) M.mark tab p := by
  unfold route
  apply ite_eq_right
  rintro ⟨active, miss⟩
  obtain ⟨dst, old, allowed, value⟩ := (check_iff M tab op l.val p).mp ok
  exact (search_none _ _ _).mp miss
    ⟨dst, old, by simpa [Profile.allow, not_le.mpr active] using allowed, value⟩

theorem localBox_eq (v : Valid K x) (j : Slot q) (r : Index m q h) :
    localBox (table x) x j l r =
      ciphertext fill (root x j) (cells (table x) x j) 0 l r (allKeys (table x) r) := by
  have sym := K.symmetry (x.1 ((code m q h).symm r)).1 (x.1 (focus j l)).1
  rw [v.1, v.1] at sym
  simp only [localBox, ciphertext, Nat.not_lt_zero, ↓reduceIte, allKeys, table, cells, sym]

def actual (x : Draw P m q h) (j : Slot q) :=
  Batch.Pool.extract (ps.map (recipient j (table x))) (Wide.bulk fill (adjust M x) 0 j l)

def offered (x : Draw P m q h) (j : Slot q) :=
  project M hh j (table x) x l ps (rest M fill 0 (table x) x j l)

theorem actual_keys (j : Slot q) (mem : ∀ p ∈ ps, p ∈ List.ofFn (prior j (table x))) :
    (actual M fill l ps x j).boxes.map Prod.fst = ps := by
  simp only [actual, adjust, Wide.bulk, extract_emit, recoinAll_table, List.map_map, Function.comp_def]
  exact (List.map_congr_left (g := id) fun p hp ↦
    recipient_eq j (table x) (mem p hp)).trans (List.map_id _)

theorem offered_keys (x : Draw P m q h) (j : Slot q) :
    (offered M hh fill l ps x j).boxes.map Prod.fst = ps := by
  simp only [offered, rest, project_emit, List.map_map, Function.comp_def]
  exact List.map_id ps

theorem act_eq (v : Valid K x)
    (mem : ∀ p ∈ ps, p ∈ List.ofFn (prior (Repeated.slot q op) (table x)))
    (ok : ∀ p ∈ ps, check M (table x) op l.val p = true) :
    actual M fill l ps x (Repeated.slot q op) = offered M hh fill l ps x (Repeated.slot q op) := by
  let j := Repeated.slot q op
  unfold actual offered adjust
  rw [extract_recoinAll j (fun _ ↦ M.mark) x fill l ps mem]
  simp only [rest, Wide.bulk, Nat.not_lt_zero, ↓reduceIte, extract_emit, project_emit, List.map_map]
  refine congrArg (Version.mk _ _) (List.map_congr_left ?_)
  intro p hp
  simp only [Function.comp_apply, payload, route_eq M hh op l _ p (ok p hp)]
  split
  · rw [localBox_eq fill l v, address_eq j M.mark _ (mem p hp)]
  · rw [address_eq j M.mark _ (mem p hp)]

theorem compare (u : User m) (t : Tree (User m) P)
    (v : Valid K x) (perfect : t.Perfect) (good : 0 < op ∧ op ≤ q+1 ∧ t.depth < h)
    (inPool : ∀ l < t.depth, ∀ p ∈ layerPeers t u
      (tape hh (adjust M x) (Repeated.slot q op)) l,
      p ∈ List.ofFn (prior (Repeated.slot q op) (table (adjust M x)))) :
    let Q := check M (table x)
    let real := (t.plan K u (tape hh (adjust M x) (Repeated.slot q op))).path
    let shadow := (Plain.clip q h (stage M hh fill x 0)).patch u op t
    (Gate.Pass Q op real → real = shadow) ∧ (¬ Gate.Pass Q op real → ¬ Gate.Pass Q op shadow) := by
  intro Q real shadow
  unfold real shadow
  have valid : Valid K (adjust M x) := v
  rw [← Varying.patch_eq hh fill u op t valid perfect good.2.2.le inPool]
  simp only [Varying.clip, Wide.stage, Wide.machine, Wide.packet, Plain.clip, Plain.width,
    ite_eq_left good, stage, machine, packet, List.reverse_reverse, adjust, recoinAll_table]
  let i := Repeated.slot q op
  let ps := targets (table x) i u t
  let f := fun l : Fin h ↦ actual M fill l (ps l) x i
  let g := fun l : Fin h ↦ offered M hh fill l (ps l) x i
  have mem (l : Fin h) (lt : l.val < t.depth) :
      ∀ p ∈ ps l, p ∈ List.ofFn (prior i (table x)) := by
    have same : ps l = layerPeers t u (tape hh (adjust M x) i) l.val :=
      targets_eq hh i u t (adjust M x) l
    rw [same]
    exact inPool _ lt
  apply compare_prefix (f := f) (g := g)
  · intro l lt
    exact (actual_keys M fill l (ps l) i (mem l lt)).trans
      (offered_keys M hh fill l (ps l) x i).symm
  · intro l lt ok
    unfold f at ok
    rw [actual_keys M fill l (ps l) i (mem l lt)] at ok
    exact act_eq M hh fill op l (ps l) v (mem l lt) ok

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
