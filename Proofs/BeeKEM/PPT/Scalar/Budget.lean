module

public import Proofs.BeeKEM.PPT.Scalar.Response
public import Proofs.BeeKEM.PPT.Frontier.TreeReached
public import Proofs.BeeKEM.PPT.Frontier.Engine

@[expose] public section

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

open TreeStack (size_pair size_unary)
open MessageSize (Bounded patchBudget)

def backups (z : ℕ) (ω pairs : Word) :=
  tab (q z+1) fun i ↦ keyAt p z ω pairs i (Varying.height q z)

def limit (z : ℕ) (ω pairs table msg : Word) :=
  pairs.length + table.length + msg.length + (backups p z ω pairs).length

def craft (z i j : ℕ) (ω pairs table peers : Word) :=
  let lo := keyAt p z ω pairs i j
  let hi := keyAt p z ω pairs i (j+1)
  let cells := (Fields.list peers).map (cell p z i j ω table lo hi)
  Fields.pair (left hi) (Fields.pair (left lo) (encList encBits cells))

abbrev Feed := ℕ × ℕ × ℕ × Word × Word × Word × Word
def feedCode : Feed ↪ Word := encProd encUnary (encProd encUnary
  (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))))
def make (x : Feed) := craft p x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2

theorem make_time : ComputableInPolyTime (make p) feedCode encBits := by
  have x := ComputableInPolyTime.id' (encIn:=feedCode)
  have z := x.fst'
  have i := x.snd'.fst'
  have j := x.snd'.snd'.fst'
  have rest := x.snd'.snd'.snd'
  have lo := keyAt_time p z rest.fst' rest.snd'.fst' i j
  have hi := keyAt_time p z rest.fst' rest.snd'.fst' i (unary_add' j (.const 1))
  have b := ComputableInPolyTime.fst feedCode encBits
  have each := cell_time p (z.comp b) (i.comp b) (j.comp b) (rest.fst'.comp b)
    (rest.snd'.snd'.fst'.comp b) (lo.comp b) (hi.comp b) (ComputableInPolyTime.snd feedCode encBits)
  have cells := mapWith each id' ((Decoder.list Decoder.bits).computableInPolyTime.comp rest.snd'.snd'.snd')
  exact pair_time (left_time hi) (pair_time (left_time lo) (cells.of_enc_eq fun _ ↦ rfl))

theorem fits : ∃ f : ℕ → ℕ, ComputableInPolyTime f encUnary encUnary ∧
    ∀ n x, (feedCode x).length ≤ n → (make p x).length ≤ f n := by
  obtain ⟨c,d,bound⟩ := (make_time p).polyBounded_length.exists_le
  refine ⟨fun n ↦ c * (n+1)^d, unary_mul' (.const c)
    ((unary_pow d).comp (unary_add' id' (.const 1))), ?_⟩
  intro n x le
  exact (bound x).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ le) d))

def room (z : ℕ) (ω pairs table msg : Word) :=
  let n := limit p z ω pairs table msg
  let g := listBudget (q z+2) n
  let size := pairBudget z (pairBudget (q z+1) (pairBudget (Varying.height q z)
    (pairBudget ω.length (pairBudget pairs.length (pairBudget table.length g)))))
  (fits p).choose size

def padSize (z : ℕ) (ω pairs table msg : Word) :=
  let n := limit p z ω pairs table msg
  msg.length + pairBudget n (listBudget (Varying.height q z) (room p z ω pairs table msg))

def space (z : ℕ) (ω pairs table msg : Word) :=
  let n := limit p z ω pairs table msg
  let h := padSize p z ω pairs table msg
  let history := ledgerBound (m z) (q z) (messageBudget (m z) (q z) h n) + 3
  let flags := listBudget (m z+1) (listBudget (q z+4) 1)
  pairBudget history flags

def Stable (z : ℕ) (ω pairs table msg : Word) (s : Public.State (User (m z)) (P z)) :=
  Bounded W z (q z) (padSize p z ω pairs table msg) (limit p z ω pairs table msg) s.1

theorem stable_start (z : ℕ) (ω pairs table msg : Word) :
    Stable p z ω pairs table msg (none,∅) := Bounded.empty

theorem stable_size (z : ℕ) (ω pairs table msg : Word)
    (s : Public.State (User (m z)) (P z)) (ok : Stable p z ω pairs table msg s)
    (le : Public.boundary s.1 ≤ q z+2) :
    (stateCode W z (q z) s).length ≤ space p z ω pairs table msg :=
  pairBudget_le (Bounded.length ok le) (usedCode_length (Q:=q z) s.2)

section
variable {A : Type} {enc : A ↪ Word} {z : A → ℕ} {ω pairs table msg : A → Word}
    (hz : ComputableInPolyTime z enc encUnary) (hw : ComputableInPolyTime ω enc encBits)
    (hr : ComputableInPolyTime pairs enc encBits) (ht : ComputableInPolyTime table enc encBits)
    (hm : ComputableInPolyTime msg enc encBits)

include hz hw hr

theorem backups_time :
    ComputableInPolyTime (fun a ↦ backups p (z a) (ω a) (pairs a)) enc encBits := by
  refine tab_time (unary_add' (p.size.queries.comp hz) (.const 1)) ?_
  have b := ComputableInPolyTime.fst enc encUnary
  exact keyAt_time p (hz.comp b) (hw.comp b) (hr.comp b) (ComputableInPolyTime.snd enc encUnary)
    ((p.size.height.comp hz).comp b)

include ht hm

theorem limit_time :
    ComputableInPolyTime (fun a ↦ limit p (z a) (ω a) (pairs a) (table a) (msg a)) enc encUnary :=
  unary_add' (unary_add' (unary_add' (length_bits.comp hr) (length_bits.comp ht)) (length_bits.comp hm))
    (length_bits.comp (backups_time p hz hw hr))

theorem space_time :
    ComputableInPolyTime (fun a ↦ space p (z a) (ω a) (pairs a) (table a) (msg a)) enc encUnary := by
  have m := p.size.members.comp hz
  have q := p.size.queries.comp hz
  have h := p.size.height.comp hz
  have n := limit_time p hz hw hr ht hm
  have pair {u v : A → ℕ} (a : ComputableInPolyTime u enc encUnary)
      (b : ComputableInPolyTime v enc encUnary) :
      ComputableInPolyTime (fun x ↦ pairBudget (u x) (v x)) enc encUnary :=
    unary_add' (unary_add' (unary_mul' (.const 2) a) (.const 1)) b
  have seq {u v : A → ℕ} (a : ComputableInPolyTime u enc encUnary)
      (b : ComputableInPolyTime v enc encUnary) :
      ComputableInPolyTime (fun x ↦ listBudget (u x) (v x)) enc encUnary :=
    unary_mul' a (unary_add' (unary_mul' (.const 2) b) (.const 1))
  have g := seq (unary_add' q (.const 2)) n
  have size := pair hz (pair (unary_add' q (.const 1)) (pair h
    (pair (length_bits.comp hw) (pair (length_bits.comp hr) (pair (length_bits.comp ht) g)))))
  have b := (fits p).choose_spec.1.comp size
  have large := unary_add' (length_bits.comp hm) (pair n (seq h b))
  have history := unary_add' (ledgerBound_time m q (messageBudget_time m q large n)) (.const 3)
  exact pair history (seq (unary_add' m (.const 1)) (seq (unary_add' q (.const 4)) (.const 1)))

end

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

open TreeStack (size_pair size_unary)
open MessageSize (Bounded patchBudget)

theorem craft_length (z : ℕ) (i : Wide.Slot (q z)) (j : Fin (Varying.height q z))
    (ω pairs table msg peers : Word)
    (le : peers.length ≤ listBudget (q z+2) (limit p z ω pairs table msg)) :
    (craft p z i.val j.val ω pairs table peers).length ≤ room p z ω pairs table msg := by
  apply (fits p).choose_spec.2 _ (z,i.val,j.val,ω,pairs,table,peers)
  simp only [feedCode, length_encProd, size_unary, encBits_apply, pairBudget]
  omega

theorem wrapped_length (z : ℕ) (i : Wide.Slot (q z)) (j : Fin (Varying.height q z))
    (ω pairs msg : Word) (T : Wide.Table (P z) (m z) (q z) (Varying.height q z))
    (g : Public.Group (User (m z)) (P z)) (u : User (m z)) (lt : g.rank < q z+2) :
    let table := publicCode W z (allKeys T)
    let N := limit p z ω pairs table msg
    (W.pk z g.net.initial).length ≤ N →
    (∀ k ∈ g.seen, MsgKeys (fun y ↦ (W.pk z y).length ≤ N) (g.net.msg k)) →
    (wrapped p z i.val j.val u.val ω pairs table (treeCode W z (g.tree u))).length ≤
      room p z ω pairs table msg := by
  intro table N init msgs
  apply craft_length p z i j ω pairs table msg
    (targetList (Fields.get table (spareId (m z) (Varying.height q z) i.val j.val))
      (treeSibling u.val j.val (treeCode W z (g.tree u))))
  have spare : Fields.get table (spareId (m z) (Varying.height q z) i.val j.val) =
      W.pk z (T (Wide.spare i j)) := by
    rw [← spare_id, show table = arr (fun v ↦ W.pk z (allKeys T v)) from rfl, get_arr, allKeys,
      Equiv.symm_apply_apply]
  rw [spare, treeSibling_value, TreeStack.keys, targetList_value]
  apply listBudget_le
  · rw [List.length_map]
    exact Wide.Meter.targets_length (Wide.Meter.fits (MessageSize.room g lt) u) T i u j
  intro v hv
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
  rw [Version.targets] at hy
  split at hy
  · obtain rfl := List.mem_singleton.mp hy
    have h := MessageSize.field (fun a ↦ W.pk z (allKeys T a))
      (Wide.code (m z) (q z) (Varying.height q z) (Wide.spare i j))
    rw [allKeys, Equiv.symm_apply_apply] at h
    exact h.trans (show table.length ≤ N by unfold N limit; omega)
  · have src : Provenance g.net g.seen (g.tree u) := materialize_provenance (g.sub u)
    exact MessageSize.resolve init msgs (MessageSize.sibling src u j.val) hy

section
variable (z : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z)))
    (T : Wide.Table (P z) (m z) (q z) (Varying.height q z))
    (msg : Word)
local notation "Ω" => join S z a w
local notation "pool" => poolCode S W z x
local notation "grid" => publicCode W z (allKeys T)
local notation "cap" => limit p z Ω pool grid msg
local notation "depthBound" => padSize p z Ω pool grid msg

theorem old_length (i : Fin (Wide.count (m z) (q z) (Varying.height q z))) :
    (W.pk z (x i).1).length ≤ cap := by
  have key := MessageSize.field (fun k ↦ pairCode S W z (x k)) i
  rw [pairCode, size_pair] at key
  have le : (W.pk z (x i).1).length ≤ (pool).length := by
    unfold poolCode
    omega
  unfold limit
  omega

theorem key_length (i : Wide.Slot (q z)) (j : ℕ) :
    (W.pk z (localKeys S z w x i j).1).length ≤ cap := by
  by_cases small : j < Varying.height q z
  · rw [localKeys, dite_eq_left small]
    exact old_length p z a w x T msg _
  · have eq : backups p z Ω pool = arr (fun b : Wide.Slot (q z) ↦
        pairCode S W z (localKeys S z w x b (Varying.height q z))) :=
      tab_eq fun b ↦ keyAt_value p z a w b x _
    have key := MessageSize.field (fun b : Wide.Slot (q z) ↦
        pairCode S W z (localKeys S z w x b (Varying.height q z))) i
    rw [← eq, pairCode, size_pair, localKeys, dite_eq_right (Nat.lt_irrefl _)] at key
    rw [localKeys, dite_eq_right small]
    unfold limit
    omega

end

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

open TreeStack (size_pair size_unary)
open MessageSize (Bounded patchBudget)

def Short (W : Wire P) (z N B : ℕ) (v : Patch (P z)) : Prop :=
  ((W.pk z v.personal).length ≤ N ∧ ∀ y ∈ v.layers, (W.pk z y.pk).length ≤ N) ∧
    (patchCode W z v).length ≤ B

theorem short_input (W : Wire P) (z N B : ℕ) (v : Patch (P z))
    (small : (patchCode W z v).length ≤ N) (fit : (patchCode W z v).length ≤ B) :
    Short W z N B v := by
  rw [patchCode, size_pair] at small
  refine ⟨⟨by omega,fun y hy ↦ ?_⟩, fit⟩
  have cap := MessageSize.entry (List.mem_map_of_mem (f:=versionCode W z) hy)
  rw [versionCode, size_pair] at cap
  omega

section
variable (z : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z)))
    (T : Wide.Table (P z) (m z) (q z) (Varying.height q z))
    (msg : Word)
local notation "Ω" => join S z a w
local notation "pool" => poolCode S W z x
local notation "grid" => publicCode W z (allKeys T)
local notation "cap" => limit p z Ω pool grid msg
local notation "depthBound" => padSize p z Ω pool grid msg

variable (g : Public.Group (User (m z)) (P z)) (u : User (m z)) (lt : g.rank < q z+2)
    (valid : ∀ k, (S.K z).sk (x k).1 = (x k).2)
include valid lt

theorem normal_short (i : Wide.Slot (q z)) :
    let τ := localTape S z (Varying.positive q z) w x T i
    let path := Record.Original.direct (localKeys S z w x i) τ.dummy τ.coins u (g.tree u)
    (W.pk z g.net.initial).length ≤ cap →
    (∀ k ∈ g.seen, MsgKeys (fun y ↦ (W.pk z y).length ≤ cap) (g.net.msg k)) →
    Short W z cap depthBound path := by
  intro τ path init msgs
  have depth := height z g u lt
  have eq := ordinary_value p z a w i x T valid u (g.tree u) (materialize_fits _ _).perfect depth
  let row := fun j ↦ wrapped p z i.val j u.val Ω pool grid (treeCode W z (g.tree u))
  have own : left (keyAt p z Ω pool i.val 0) = W.pk z path.personal := by
    simpa only [ordinary, patchCode, left_pair] using congrArg left eq
  have layers : ((List.range (g.tree u).depth).map row).reverse =
      path.layers.map (versionCode W z) := by
    apply (encList encBits).injective
    simpa only [ordinary, patchCode, right_pair, treeDepth_value] using congrArg right eq
  rw [keyAt_value, pairCode, left_pair] at own
  have small := key_length p z a w x T msg i 0
  rw [own] at small
  refine ⟨⟨small,fun v hv ↦ ?_⟩,?_⟩
  · have mem := List.mem_map_of_mem (f:=versionCode W z) hv
    rw [← layers, List.mem_reverse] at mem
    obtain ⟨j, _, he⟩ := List.mem_map.mp mem
    have key := congrArg left he
    simp only [row, wrapped, left_pair, keyAt_value, pairCode, versionCode] at key
    rw [← key]
    exact key_length p z a w x T msg i _
  · rw [patchCode, ← layers, padSize]
    refine le_trans ?_ (Nat.le_add_left _ _)
    refine pairBudget_le small (listBudget_le ?_ ?_)
    · simpa using depth
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    exact wrapped_length p z i ⟨j,(List.mem_range.mp hj).trans_le depth⟩ Ω pool msg T g u lt init msgs

omit valid lt in
theorem depth_enough (Q H N : ℕ) : H ≤ patchBudget Q H N := by
  have grow : H ≤ listBudget H (MessageSize.versionBudget Q N) := by
    exact Nat.le_mul_of_pos_right H (Nat.succ_pos _)
  exact grow.trans (Nat.le_add_left _ _)

end

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

open TreeStack (size_pair size_unary)
open MessageSize (Bounded patchBudget)

section
variable (z : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (i : Wide.Slot (q z)) (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z)))
    (T : Wide.Table (P z) (m z) (q z) (Varying.height q z)) (msg : Option (Patch (P z)))
    (valid : ∀ k,(S.K z).sk (x k).1 = (x k).2)
local notation "Ω" => join S z a w
local notation "pool" => poolCode S W z x
local notation "grid" => publicCode W z (allKeys T)
local notation "out" => Option.getD (Option.map (patchCode W z) msg) []
local notation "cap" => limit p z Ω pool grid out
local notation "depthBound" => padSize p z Ω pool grid out
local notation "I" => boardAt S z (Varying.positive q z) i w x T msg

theorem short_initial (u : User (m z)) :
    (W.pk z ((I).initial u)).length ≤ cap :=
  old_length p z a w x T out (Wide.code _ _ _ (Wide.init u))

theorem short_add (u : User (m z)) :
    let b := Message.add u ((I).initial u)
    MsgKeys (fun y ↦ (W.pk z y).length ≤ cap) b ∧
      (msgCode W z b).length ≤ messageBudget (m z) (q z) depthBound cap := by
  have pk := short_initial p z a w i x T msg u
  refine ⟨pk,pairBudget_le ?_ (pairBudget_le (MessageSize.user_short u) (pk.trans ?_))⟩
  · rw [size_unary]
    decide
  unfold patchBudget pairBudget
  omega

include valid

theorem short_update (g : Public.Group (User (m z)) (P z)) (u : User (m z))
    (lt : g.rank < q z+2) (initial : (W.pk z g.net.initial).length ≤ cap)
    (msgs : ∀ j ∈ g.seen, MsgKeys (fun y ↦ (W.pk z y).length ≤ cap) (g.net.msg j)) :
    let b := Message.update u ((I).patch u g.rank (g.tree u)) ((g.tree u).direct u)
    MsgKeys (fun y ↦ (W.pk z y).length ≤ cap) b ∧
      (msgCode W z b).length ≤ messageBudget (m z) (q z) depthBound cap := by
  have normal := normal_short p z a w x T out g u lt valid (Repeated.slot (q z) g.rank) initial msgs
  have size : Short W z cap depthBound ((I).patch u g.rank (g.tree u)) := by
    simp only [boardAt]
    split
    · cases msg with
      | none => exact normal
      | some b =>
        apply short_input
        · simp only [limit, Option.getD_some, Option.map_some]
          omega
        · simp only [padSize, Option.getD_some, Option.map_some]
          omega
    exact normal
  exact ⟨size.1, pairBudget_le (size_unary 2).le (pairBudget_le (MessageSize.user_short u)
    (pairBudget_le (size.2.trans (depth_enough _ _ _))
      (MessageSize.old_short W z (q z) cap g u u lt.le initial msgs)))⟩

theorem bounded_process (k : ℕ) (st : Option (Public.Group (User (m z)) (P z)))
    (req : Request (User (m z))) (prior : Bounded W z (q z) depthBound cap st)
    (lt : Public.boundary st < q z+2) :
    Bounded W z (q z) depthBound cap ((I).process k st req).state := by
  cases st with
  | none =>
    cases req with
    | create u xs =>
      cases xs
      · intro _ eq
        cases eq
        exact ⟨short_initial p z a w i x T msg u,
          fun _ ↦ short_add p z a w i x T msg u⟩
      · exact .empty
    | _ => exact .empty
  | some g =>
    change g.rank < q z+2 at lt
    obtain ⟨initial, msgs⟩ := prior g rfl
    have keys := fun j (_ : j ∈ g.seen) ↦ (msgs j).1
    cases req with
    | add u v =>
      rw [Public.Inputs.process]
      split
      · exact prior.publish u _ (short_add p z a w i x T msg v)
      · exact prior
    | remove u v =>
      rw [Public.Inputs.process]
      split
      · exact prior.publish u _ (remove_good W z (q z) depthBound cap g u v lt.le initial keys)
      · exact prior
    | update u =>
      rw [Public.Inputs.process]
      split
      · exact prior.publish u _ (short_update p z a w i x T msg valid g u lt initial keys)
      · exact prior
    | deliver u c x => exact prior.deliver u c x
    | create _ xs => cases xs <;> exact prior
    | _ => exact prior

theorem stable_step (k : ℕ) (s : Public.State (User (m z)) (P z)) (req : Request (User (m z)))
    (prior : Stable p z Ω pool grid out s) (lt : Public.boundary s.1 < q z+2) :
    Stable p z Ω pool grid out ((I).plain k s req).state := by
  cases req with
  | challenge | reveal => exact prior
  | _ => exact bounded_process p z a w i x T msg valid k s.1 _ prior lt

end
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Dual

open PPT Cslib Turing.MultiTapeTM

abbrev Input := ℕ × ℕ × ℕ × Word × Word × Word × Word × Bool × Word × Word

def encoding : Input ↪ Word :=
  encProd encUnary (encProd encUnary (encProd encUnary (encProd encBits (encProd encBits
    (encProd encBits (encProd encBits (encProd encBool (encProd encBits encBits))))))))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Dual

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Dual

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open Record Record.Original
open TrialTape (join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

variable {τ : ℕ → Type}

structure Spec (S : Setup P bits) (W : Wire P) (T : Phase.Private.Tagged P bits m q τ r)
    (run : Input → Word) : Prop where
  before : ∀ (z k : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (i : Wide.Slot (q z)) (Q : (P z).PK)
    (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z))),
    (∀ j, (S.K z).sk (x j).1 = (x j).2) →
    run (z,k,i.val,join S z a w,W.pk z Q,poolCode S W z x,
      publicCode W z (allKeys (oldTable x)),false,[],List.ofFn (S.pad z)) =
      maybeCode (senderCode W z)
        (Original.pre S z (Varying.positive q z) (localActor T z a) k i w Q x)
  after : ∀ (z k : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (i : Wide.Slot (q z)) (Q : (P z).PK)
    (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z))),
    (∀ j, (S.K z).sk (x j).1 = (x j).2) →
    ∀ (R : Wide.Table (P z) (m z) (q z) (Varying.height q z))
      (msg : Patch (P z)) (y : Bits (bits z)),
    let I := boardAt S z (Varying.positive q z) i w x R (some msg)
    let V := localActor T z a (tags S z i w Q)
    run (z,k,i.val,join S z a w,W.pk z Q,poolCode S W z x,publicCode W z (allKeys R),
      true,patchCode W z msg,List.ofFn y) =
      [Wide.judge k (Original.finish I k i (Position.extend w.2 (S.pad z)) (S.pad z)
        (Original.reply S z i w x) x y false (none,∅) (V (.inl (.ready I.initial))))]

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Dual

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

abbrev Memory := Word × Word × Word × Word
def memCode : Memory ↪ Word := encProd encBits (encProd encBits (encProd encBits encBits))

def first (S : Setup P bits) (run : Dual.Input → Word) (z k i : ℕ) (ω Q pairs : Word) :=
  run (z,k,i,ω,Q,pairs,Assignment.poolPublic pairs,false,[],message S z (S.fill z))

def allocation (M R H i : ℕ) (pairs hit : Word) : List ℕ :=
  let u := (left (right hit)).length
  let t := right (right hit)
  if hasEvent hit then Assignment.plan M R H i u pairs t else List.replicate (len pairs) 0

def second (run : Dual.Input → Word) (M R H z k i : ℕ)
    (ω Q pairs hit f key ct y : Word) : Bool :=
  let u := (left (right hit)).length
  let t := right (right hit)
  let path := Assignment.patch M R H i u pairs t f key ct
  let table := replace M R H i (treeDepth t) (Assignment.poolPublic pairs) f key
  if hasEvent hit then decide (run (z,k,i,ω,Q,pairs,table,true,path,y) = [true]) else false

def phases (S : Setup P bits) (m q : ℕ → ℕ) (run : Dual.Input → Word) : Indexed.Family Memory :=
  fun k i ↦
    { plan := fun ⟨z,ω,Q,pairs⟩ ↦
        let hit := first S run z k i ω Q pairs
        ((ω,Q,pairs,hit),allocation (m z) (q z) (Varying.height q z) i pairs hit)
      run := fun ⟨z,⟨ω,Q,pairs,hit⟩,f,key,ct,y⟩ ↦
        second run (m z) (q z) (Varying.height q z) z k i ω Q pairs hit f key ct y }

section
variable {run : Dual.Input → Word} (fast : ComputableInPolyTime run Dual.encoding encBits)
    {X : Type} {e : X ↪ Word} {z k i : X → ℕ} {ω Q pairs hit f key ct y : X → Word}
    (hz : ComputableInPolyTime z e encUnary) (hk : ComputableInPolyTime k e encUnary)
    (hi : ComputableInPolyTime i e encUnary) (hw : ComputableInPolyTime ω e encBits)
    (hQ : ComputableInPolyTime Q e encBits) (hr : ComputableInPolyTime pairs e encBits)
    (ht : ComputableInPolyTime hit e encBits)

include p hz hi hr

include fast hk hw hQ in
theorem first_time :
    ComputableInPolyTime (fun a ↦ first S run (z a) (k a) (i a) (ω a) (Q a) (pairs a)) e encBits := by
  have table := Assignment.poolPublic_time hr
  have pad := (pad_time p.size p.good).comp hz
  exact fast.comp (hz.prod (hk.prod (hi.prod (hw.prod (hQ.prod (hr.prod (table.prod
    ((ComputableInPolyTime.const false).prod ((ComputableInPolyTime.const []).prod pad)))))))))

include ht in
theorem allocation_time :
    ComputableInPolyTime (fun a ↦ allocation (m (z a)) (q (z a)) (Varying.height q (z a))
      (i a) (pairs a) (hit a)) e (encList encUnary) := by
  have u := length_bits.comp (left_time (right_time ht))
  have t := right_time (right_time ht)
  have yes := Assignment.plan_time (p.size.members.comp hz) (p.size.queries.comp hz)
    (p.size.height.comp hz) hi u t hr
  exact (hasEvent_time ht).ite yes (ComputableInPolyTime.replicate (len_time hr) (.const 0))

include fast hk hw hQ ht in
theorem second_time (hf : ComputableInPolyTime f e encBits)
    (hp : ComputableInPolyTime key e encBits) (hc : ComputableInPolyTime ct e encBits)
    (hy : ComputableInPolyTime y e encBits) :
    ComputableInPolyTime (fun a ↦ second run (m (z a)) (q (z a)) (Varying.height q (z a))
      (z a) (k a) (i a) (ω a) (Q a) (pairs a) (hit a) (f a) (key a) (ct a) (y a)) e encBool := by
  have u := length_bits.comp (left_time (right_time ht))
  have t := right_time (right_time ht)
  have M := p.size.members.comp hz
  have R := p.size.queries.comp hz
  have H := p.size.height.comp hz
  have path := Assignment.patch_time M R H hi u hr t hf hp hc
  have table := replace_time M R H hi (treeDepth_time t) (Assignment.poolPublic_time hr) hf hp
  have yes := fast.comp (hz.prod (hk.prod (hi.prod (hw.prod (hQ.prod (hr.prod (table.prod
    ((ComputableInPolyTime.const true).prod (path.prod hy)))))))))
  exact (hasEvent_time ht).ite (yes.decide_eq' (.const [true])) (.const false)

end

include p in
theorem phases_time {run : Dual.Input → Word} (fast : ComputableInPolyTime run Dual.encoding encBits) :
    Indexed.Time memCode (phases S m q run) := by
  constructor
  · have x := ComputableInPolyTime.id'
      (encIn:=encProd Indexed.indices (encProd encUnary (encProd encBits (encProd encBits encBits))))
    have idx := x.fst'
    have z := x.snd'.fst'
    have t := x.snd'.snd'
    have hit := first_time p fast z idx.fst' idx.snd' t.fst' t.snd'.fst' t.snd'.snd'
    exact (t.fst'.prod (t.snd'.fst'.prod (t.snd'.snd'.prod hit))).prod
      (allocation_time p z idx.snd' t.snd'.snd' hit)
  · have x := ComputableInPolyTime.id'
      (encIn:=encProd Indexed.indices (encProd encUnary (encProd memCode
        (encProd encBits (encProd encBits (encProd encBits encBits))))))
    have idx := x.fst'
    have z := x.snd'.fst'
    have t := x.snd'.snd'.fst'
    have v := x.snd'.snd'.snd'
    exact second_time p fast z idx.fst' idx.snd' t.fst' t.snd'.fst' t.snd'.snd'.fst'
      t.snd'.snd'.snd' v.fst' v.snd'.fst' v.snd'.snd'.fst' v.snd'.snd'.snd'

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

end
