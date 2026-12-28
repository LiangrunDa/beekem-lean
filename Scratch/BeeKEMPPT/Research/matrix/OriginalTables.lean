import Scratch.BeeKEMPPT.Research.matrix.OriginalLocal

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {m q h : ℕ}

section
variable {P : Suite} (i : Wide.Slot q) (r : Pairs P (Wide.count m q h))

def overlay (d : ℕ) (f : Fin h → P.PK) (p : P.PK) : Wide.Table P m q h
  | .inr (.inr (j,x)) =>
    if j = i then
      Fin.snoc (α := fun _ : Fin (h+1) ↦ P.PK) f p (turn (h+1) (h-d) x.castSucc)
    else oldTable r (Wide.focus j x)
  | x => oldTable r x

def agrees (j : Wide.Slot q) (x y : Wide.Table P m q h) :=
  ∀ s, old j s → x s = y s

theorem agrees.prior {j : Wide.Slot q} {x y : Wide.Table P m q h} (a : agrees j x y) :
    Wide.prior j x = Wide.prior j y :=
  funext fun _ ↦ a _ (limit_old _ _)

theorem agrees.recipient {j : Wide.Slot q} {x y : Wide.Table P m q h} (a : agrees j x y)
    (p : P.PK) : Wide.recipient j x p = Wide.recipient j y p := by
  simp only [Wide.recipient, Wide.lookup, a.prior]

theorem agrees.dummy {j : Wide.Slot q} {x y : Wide.Table P m q h} (a : agrees j x y)
    (n : ℕ) : dummyAt x j n = dummyAt y j n := by
  unfold dummyAt
  split <;> exact a _ (by trivial)

end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (i : Wide.Slot q) (w : Trial S z m q h) (a : Front S z m q h) (d : ℕ) (u : Back S z m q h)

theorem overlay_eq :
    overlay i (pool S z a) d (pubs (line S z u)) (pair S z u.1).1 =
    Wide.table (sheet S z i w a d u) := by
  funext x
  rcases x with x | ⟨j,l⟩ | ⟨j,l⟩
  · rfl
  · rfl
  by_cases eq : j = i
  · subst j
    simp only [overlay, ↓reduceIte]
    let φ := fun t ↦ (pair S z t).1
    let y := Fin.snoc (α := fun _ : Fin (h+1) ↦ Bits (S.pairs z).length) u.2.1 u.1
    have ext (s : Fin (h+1)) : Fin.snoc (α := fun _ : Fin (h+1) ↦ (P z).PK)
        (pubs (line S z u)) (pair S z u.1).1 s = φ (y s) := by
      induction s using Fin.lastCases with
      | last => simp only [y, Fin.snoc_last]; rfl
      | cast x => simp only [y, Fin.snoc_castSucc]; rfl
    rw [ext]
    have step := congrArg φ (spine_read u d l.castSucc).symm
    refine step.trans ?_
    simp only [atDepth, Fin.val_castSucc, l.isLt, ↓reduceDIte, sheet, world, sample, plant, late,
      Wide.table, atFocus, Function.comp_apply, ↓reduceIte]
    rfl
  · simp only [overlay, eq, ↓reduceIte, oldTable, sheet, world, sample, plant, late, early,
      Wide.table, atFocus, Function.comp_apply, Wide.focus, pool, pubs]

theorem pre_agrees {j : Wide.Slot q} (earlier : j < i) :
    agrees j (oldTable (pool S z a)) (Wide.table (sheet S z i w a d u)) := by
  intro x oldX
  have oldi : old i x := by
    rcases x with _ | ⟨x,l⟩ | ⟨x,l⟩
    · trivial
    · trivial
    · exact lt_trans (show x < j from oldX) earlier
  exact congrArg Prod.fst (sheet_old S z i w a d u x oldi).symm

theorem local_fresh {j : Wide.Slot q} (away : j ≠ i) (n : ℕ) :
    localKeys S z w (pool S z a) j n = fresh S z j (plant S z i w a d u).1 n := by
  by_cases hn : n < h <;>
    simp [localKeys, fresh, hn, plant, late, early, away, atFocus, Wide.focus, pool]

theorem local_key {j : Wide.Slot q} (away : j ≠ i) (n : ℕ) :
    (localKeys S z w (pool S z a) j n).1 =
      (Wide.tape hh (sheet S z i w a d u) j).key n := by
  rw [local_fresh S z i w a d u away]
  exact fresh_key S z hh j _ n

theorem local_secret {j : Wide.Slot q} (away : j ≠ i) (n : ℕ) :
    (localKeys S z w (pool S z a) j n).2 =
      (S.K z).sk ((Wide.tape hh (sheet S z i w a d u) j).key n) := by
  rw [← local_key S z hh i w a d u away n, local_fresh S z i w a d u away]
  exact (fresh_pair S z j _ n).symm

theorem local_tags :
    tags S z i w (pair S z a.1).1 = Wide.Derived.tags (sheet S z i w a d u) := by
  funext j
  by_cases eq : j = i
  · subst j
    simp only [tags, ↓reduceIte, sheet_tag]
  · simp [tags, Wide.Derived.tags, sheet, world, sample, plant, late, early, eq]

theorem local_reply :
    reply S z i w (pool S z a) = other S z hh i (plant S z i w a d u).1 := by
  funext p
  by_cases e : Repeated.slot q p.op = i
  · simp only [reply, other, localRead, e, ↓reduceIte]
  · simp only [reply, other, localRead, e, ↓reduceIte, inputs, Data.publicInputs, board, generate,
      Tree.plan_top, local_key S z hh i w a d u e]
    simp only [plant, late, early, e, ↓reduceIte]
    rfl

theorem local_coin {j : Wide.Slot q} (away : j ≠ i) {tab : Wide.Table (P z) m q h}
    (agree : agrees j tab (Wide.table (sheet S z i w a d u))) :
    (localTape S z hh w (pool S z a) tab j).coins =
      (Wide.tape hh (sheet S z i w a d u) j).coins := by
  funext n p
  by_cases lt : n-1 < h <;>
    simp only [localTape, Wide.tape, lt, ↓reduceDIte, agree.recipient, sheet, world, sample,
      plant, late, early, away, ↓reduceIte, Function.comp_apply]

theorem local_initial (tab : Wide.Table (P z) m q h) (replacement : Option (Patch (P z))) :
    (boardAt S z hh i w (pool S z a) tab replacement).initial =
      (inputs S z hh (plant S z i w a d u).1).initial := rfl

theorem local_patch (x : User m) (op : ℕ) (t : Tree (User m) (P z))
    (away : Repeated.slot q op ≠ i)
    (tab : Wide.Table (P z) m q h) (replacement : Option (Patch (P z)))
    (agree : agrees (Repeated.slot q op) tab (Wide.table (sheet S z i w a d u))) :
    (boardAt S z hh i w (pool S z a) tab replacement).patch x op t =
      (inputs S z hh (plant S z i w a d u).1).patch x op t := by
  let j := Repeated.slot q op
  let τ := Wide.tape hh (sheet S z i w a d u) j
  have dum : (localTape S z hh w (pool S z a) tab j).dummy = τ.dummy :=
    funext fun _ ↦ agree.dummy _
  dsimp only [j] at dum
  simp only [boardAt, away, ↓reduceIte, dum, local_coin S z hh i w a d u away agree]
  exact direct_eq _ (S.K z) τ x t (local_key S z hh i w a d u away)
    (local_secret S z hh i w a d u away)

theorem local_held (x : User m) (ps : List (P z).PK)
    (tab : Wide.Table (P z) m q h) (replacement : Option (Patch (P z)))
    (known : ∀ p ∈ ps, p ∈ List.ofFn (pubs (pool S z a))) :
    (boardAt S z hh i w (pool S z a) tab replacement).compromise x ps =
      (inputs S z hh (plant S z i w a d u).1).compromise x ps := by
  simp only [boardAt, inputs, Data.publicInputs, board, generate]
  refine List.map_congr_left fun p mem ↦ ?_
  rw [lookup_correct (pool S z a) p (S.K z) (fun _ ↦ S.pointwise z _) (known p mem), Option.getD_some]

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
