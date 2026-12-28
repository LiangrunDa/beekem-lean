import Scratch.BeeKEMPPT.Research.matrix.OriginalMaterial

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

section
variable {P : Suite} {X : Type} {h N : ℕ}

def field (f : Fin h → X) (p : X) (d j : ℕ) : X :=
  if x : j+(h-d) < h then f ⟨j+(h-d),x⟩ else p

def publicLayer (r : Pairs P N) (f : Fin h → P.PK) (p : P.PK)
    (C : Fin N → P.CT) (d j : ℕ) (L : List (Fin N)) : Version P :=
  ⟨field f p d (j+1), field f p d j, L.map (fun k ↦ (pubs r k, C k))⟩

def rebuild (r : Pairs P N) (f : Fin h → P.PK) (p : P.PK)
    (C : Fin N → P.CT) (d : ℕ) (L : Fin d → List (Fin N)) : Patch P :=
  ⟨field f p d 0,(List.ofFn fun j ↦ publicLayer r f p C d j.val (L j)).reverse⟩
end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {m q h : ℕ} (S : Setup P bits) (z : ℕ)
    (hh : 0 < h) (i : Wide.Slot q)
    (w : Trial S z m q h) (a : Front S z m q h) (d : ℕ) (u : Back S z m q h)

def boxes (v : Index m q h → Fin h) :=
  deliver (coin S z) (pool S z a) (line S z u) (pair S z u.1).2 v
    (u.2.2 ∘ channel i (pool S z a) v)

theorem actual_public (ok : d ≤ h) {j : ℕ} (used : j ≤ d) :
    (actual S z hh i w a d u).key j =
    field (pubs (line S z u)) (pair S z u.1).1 d j := by
  have key := fresh_key S z hh i (plant S z i w a d u).1 j
  refine key.symm.trans ?_
  rcases used.eq_or_lt with rfl | small
  · rw [sheet_root S z i w a _ u ok, field, dite_eq_right (by omega)]
  · rw [sheet_member S z i w a d u ok small, field, dite_eq_left (by omega)]
    rfl

theorem actual_secret (ok : d ≤ h) (j : Fin d) :
    (S.K z).sk ((actual S z hh i w a d u).key j.val) =
    (line S z u ⟨j.val+(h-d), by omega⟩).2 := by
  rw [actual_public S z hh i w a d u ok j.isLt.le, field, dite_eq_left (by omega)]
  exact S.pointwise z _

theorem actual_message (ok : d ≤ h) (j : Fin d) :
    (S.K z).sk ((actual S z hh i w a d u).key (j.val+1)) =
    if small : (j.val+(h-d))+1 < h then
      (line S z u ⟨j.val+(h-d)+1,small⟩).2 else (pair S z u.1).2 := by
  rw [actual_public S z hh i w a d u ok j.isLt, field]
  split
  · rw [dite_eq_left (by omega)]
    have eq : j.val+1+(h-d) = j.val+(h-d)+1 := by omega
    simp only [eq]
    exact S.pointwise z _
  · rw [dite_eq_right (by omega)]
    exact S.pointwise z _

theorem actual_box (ok : d ≤ h) (j : Fin d) (v : Index m q h → Fin h) (k : Index m q h)
    (valid : old i ((Wide.code m q h).symm k)) (chosen : v k = ⟨j.val+(h-d), by omega⟩) :
    let τ := actual S z hh i w a d u
    let p := pubs (pool S z a) k
    (P z).enc ((P z).share p ((S.K z).sk (τ.key j.val)))
      ((S.K z).sk (τ.key (j.val+1))) (τ.coins (j.val+1) p) =
    boxes S z i a u v k := by
  dsimp only [boxes, deliver, Function.comp_apply, channel]
  rw [actual_secret S z hh i w a d u ok j, actual_message S z hh i w a d u ok j,
    sheet_coin S z hh i w a d u ok j.isLt k valid, chosen]

variable (actor : User m) (t : Tree (User m) (P z))
    (v : Index m q h → Fin h) (L : Fin d → List (Index m q h))

def peers (a : Front S z m q h) (actor : User m) (t : Tree (User m) (P z))
    (j : Fin h) :=
  Wide.targets (oldTable (pool S z a)) i actor t j

theorem actual_peers (ok : d ≤ h) (j : Fin d) :
    layerPeers t actor (actual S z hh i w a d u) j.val =
    peers S z i a actor t ⟨j.val, by omega⟩ := by
  simp only [layerPeers, peers, Wide.targets, actual, Wide.tape, dummyAt, Nat.add_sub_cancel,
    j.isLt.trans_le ok, ↓reduceDIte]
  rw [Wide.table, sheet_old S z i w a d u (spare i _) (by trivial)]
  rfl

structure Admission (ok : d ≤ h) : Prop where
  names : ∀ j : Fin d, (L j).map (pubs (pool S z a)) =
    peers S z i a actor t ⟨j.val, by omega⟩
  prior : ∀ j k, k ∈ L j → old i ((Wide.code m q h).symm k)
  assigned : ∀ j k, k ∈ L j → v k = ⟨j.val + (h-d), by omega⟩

theorem actual_layer (ok : d ≤ h) (adm : Admission S z i a d actor t v L ok) (j : Fin d) :
    let τ := actual S z hh i w a d u
    Version.wrap (τ.key j.val) ((S.K z).sk (τ.key j.val))
      (τ.key (j.val+1)) ((S.K z).sk (τ.key (j.val+1)))
      (layerPeers t actor τ j.val) (τ.coins (j.val+1)) =
    publicLayer (pool S z a) (pubs (line S z u)) (pair S z u.1).1 (boxes S z i a u v)
      d j.val (L j) := by
  dsimp only [Version.wrap, publicLayer]
  rw [actual_peers S z hh i w a d u actor t ok j, ← adm.names j, List.map_map]
  congr 1
  · exact actual_public S z hh i w a d u ok j.isLt
  · exact actual_public S z hh i w a d u ok j.isLt.le
  · refine List.map_congr_left fun k mem ↦ ?_
    exact congrArg (Prod.mk _) (actual_box S z hh i w a d u ok j v k
      (adm.prior j k mem) (adm.assigned j k mem))

theorem actual_patch (ok : d ≤ h) (perfect : t.Perfect) (depth : t.depth = d)
    (adm : Admission S z i a d actor t v L ok) :
    (t.plan (S.K z) actor (actual S z hh i w a d u)).path =
    rebuild (pool S z a) (pubs (line S z u)) (pair S z u.1).1 (boxes S z i a u v) d L := by
  have parts : ∀ x y : Patch (P z), x.personal = y.personal → x.layers = y.layers → x = y := by
    rintro ⟨p,l⟩ ⟨p',l'⟩ a₁ a₂
    exact congrArg₂ Patch.mk a₁ a₂
  refine parts _ _ ?_ ?_
  · rw [Tree.plan_personal]
    exact actual_public S z hh i w a d u ok (Nat.zero_le _)
  · simp only [rebuild]
    apply List.reverse_inj.mp
    rw [List.reverse_reverse]
    apply List.ext_getElem?
    intro j
    by_cases small : j < d
    · rw [plan_layer perfect _ _ _ (depth.symm ▸ small), List.getElem?_ofFn, dite_eq_left small]
      exact congrArg some (actual_layer S z hh i w a d u actor t v L ok adm ⟨j,small⟩)
    · rw [List.getElem?_eq_none (by simp [Tree.plan_length perfect, depth]; omega),
        List.getElem?_eq_none (by simp; omega)]

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
