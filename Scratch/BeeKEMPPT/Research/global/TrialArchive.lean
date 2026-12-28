import Scratch.BeeKEMPPT.Research.global.TrialWatch

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

open Assignment (poolPublic poolPublic_value poolPublic_time)
open Select.Meter (approved_value release_value)

def initial (m : ℕ) (pairs : Word) :=
  tab (m+1) fun a ↦ Fields.get (poolPublic pairs) a

def archive (post : Bool) (pki fill pairs : Word) (k : ℕ) (st : Word) (x : ℕ) :=
  let s := left st
  let ps := archivedKeys pki k s x
  let snap := reportWord treeBuilder s x (openArchive fill pairs ps)
  outcome st 0 (inboxView s x)
    (proceed (!(post && !checkArchive pairs ps)) (labelWord 5 snap))

section
variable {M Q h : ℕ} (S : Setup P bits) (W : Wire P) (z : ℕ) (hh : 0 < h)
    (i : Wide.Slot Q) (w : Record.Original.Trial S z M Q h)
    (x : Pairs (P z) (Wide.count M Q h))
    (T : Wide.Table (P z) M Q h) (msg : Option (Patch (P z)))

theorem initial_value :
    initial M (poolCode S W z x) = publicCode W z (boardAt S z hh i w x T msg).initial := by
  rw [initial, old_value]
  apply tab_eq
  intro a
  rw [publicCode, ← init_id h Q a, get_arr, allKeys, Equiv.symm_apply_apply]
  rfl

theorem pool_book :
    poolCode S W z x = bookCode S W z (List.ofFn x) := by
  simp only [poolCode, arr, bookCode, List.map_ofFn, Function.comp_def]

theorem known_eq :
    Select.known (List.ofFn x) = fun y ↦ decide (y ∈ List.ofFn (pubs x)) := by
  funext y
  simp only [Select.known, List.map_ofFn]
  rfl

theorem lookup_eq (y : (P z).PK) :
    Select.lookup (S.fill z) (List.ofFn x) y =
      (Record.Original.lookup x y).getD (S.fill z) := by
  have eq : List.ofFn x = (List.finRange _).map x := by
    apply List.ext_getElem (by simp)
    intro _ _ _
    simp
  rw [Select.lookup, Record.Original.lookup, eq, List.find?_map, Option.map_map]
  rfl

theorem archive_value (k : ℕ) (y : Bits (bits z)) (passed : Bool)
    (s : Public.State (User M) (P z)) (u : User M) (le : Public.boundary s.1 ≤ Q+2) :
    let I := boardAt S z hh i w x T msg
    (passed,archive msg.isSome (publicCode W z I.initial) (message S z (S.fill z))
      (poolCode S W z x) k (stateCode W z Q s) u.val) =
      print S W z Q (step I k i (Position.extend w.2 (S.pad z)) (S.pad z)
        (Record.Original.reply S z i w x) x msg.isSome y passed s (.compromise u)) := by
  intro I
  have retained : I.retained s.1 k u = Select.Levels.Redact.publicKeys I.initial k s.1 u := by
    cases s.1 <;> rfl
  have held : (fun y ↦ (y, Select.lookup (S.fill z) (List.ofFn x) y)) =
      (fun y ↦ (y,(Record.Original.lookup x y).getD (S.fill z))) := by
    funext y
    rw [lookup_eq S z x y]
  simp only [archive, stateCode, left_pair, archivedKeys_value W z Q _ k s.1 u le,
    pool_book, openArchive_value, checkArchive_value, reportWord_value treeBuilder S W z Q _ _ _ le,
    inboxView_value, approved_value, release_value, known_eq, held, step, Record.Original.ready,
    retained]
  rw [← retained]
  generalize (msg.isSome && !(I.retained s.1 k u).all
    (fun y ↦ decide (y ∈ List.ofFn (pubs x)))) = check
  cases check <;> rfl

end

section
variable {A : Type} {enc : A ↪ Word} {m k x : A → ℕ} {post : A → Bool}
    {pairs pki fill st : A → Word}

theorem initial_time (hm : ComputableInPolyTime m enc encUnary) (hp : ComputableInPolyTime pairs enc encBits) :
    ComputableInPolyTime (fun a ↦ initial (m a) (pairs a)) enc encBits := by
  refine tab_time (unary_add' hm (.const 1)) ?_
  exact get_time ((poolPublic_time hp).comp (ComputableInPolyTime.fst enc encUnary))
    (ComputableInPolyTime.snd enc encUnary)

theorem archive_time (hp : ComputableInPolyTime post enc encBool)
    (hi : ComputableInPolyTime pki enc encBits) (hf : ComputableInPolyTime fill enc encBits)
    (hr : ComputableInPolyTime pairs enc encBits) (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime st enc encBits) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ archive (post a) (pki a) (fill a) (pairs a)
      (k a) (st a) (x a)) enc encBits := by
  have s := left_time hs
  have ps := archivedKeys_time hi hk s hx
  have snap := reportWord_time treeBuilder s hx (openArchive_time hf hr ps)
  have ok := bool_not.comp (bool_and' hp (bool_not.comp (checkArchive_time hr ps)))
  exact outcome_time hs (.const 0) (inboxView_time s hx) (proceed_time ok (labelWord_time (.const 5) snap))

end

#print axioms archive_value
#print axioms archive_time
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun
