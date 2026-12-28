module

public import Proofs.BeeKEM.Security.LiveAgreementRoot
public import Proofs.BeeKEM.Security.QueryBudget

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n k i : Nat}
    {x : U} {g : Group U P} {y : Sample U P}

variable {D : Data U Ω P n} {f : Transform Ω n} {G : Machine U Ω P n}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Game.Player U (Response U P n)}
    {st : Backend U Ω P} {j : Nat} {a : Strategy U (Response U P n)}

def freshFor (x : U) (msg : Message U P) : Bool :=
  (msg.fresh.bind fun b ↦ if b.1 = x then some b.2 else none).isSome

def stamp (x : U) : Reply U P → Option Nat
  | .created u _ => if x = u then some 0 else none
  | .published _ e => if freshFor x e.msg then some (e.id+1) else none
  | _ => none

def mark (x : U) : Response U P n → Option Nat
  | .inl m => stamp x m
  | .inr _ => none

def minted (s : State U Ω P) (x : U) : View :=
  s.group.elim ∅ fun g ↦ g.whole.net.issued g.whole.seen x

theorem minted_publish (x : U) (g : Group U P) (a : Action U P)
    (legal : a.Enabled (g.tree a.author)) (c : Nat) :
    let h := g.publish a legal
    h.whole.net.issued h.whole.seen x =
      g.whole.net.issued g.whole.seen x ∪ (stamp x (.published c (h.entry g.rank))).toFinset := by
  let N := g.network a
  change N.issued (insert g.rank g.whole.seen) x = _ ∪
    (if freshFor x (N.msg g.rank) then some (g.rank+1) else none).toFinset
  have old : N.issued g.whole.seen x = g.whole.net.issued g.whole.seen x :=
    (g.unchanged a).issued x
  rw [← old, Network.issued,Network.issued,Finset.image_insert,Finset.insert_comm,
    Finset.filter_insert,show (N.personal x (g.rank+1)).isSome = freshFor x (N.msg g.rank) from rfl]
  split <;> simp

theorem minted_issue (x : U) (D : Data U Ω P n) (seed : Ω) (g : Group U P)
    (r : Request U) (a : Action U P) (src : D.supplied seed g.rank a)
    (made : ∀ b : Answer (State U Ω P) (Reply U P), b.op = g.rank →
      Published g.rank (r.record b) (a.send g.whole.keys (g.tree a.author))) :
    let ans := (D.issue r seed g a src made).answer
    minted ans.state x = minted ⟨seed,some g⟩ x ∪ (stamp x ans.reply).toFinset := by
  unfold Data.issue
  split
  · rename_i permit
    exact minted_publish x g a ((g.permitted_iff a).mp permit).1 _
  exact (Finset.union_empty _).symm

theorem minted_transition (x : U) (D : Data U Ω P n) (k : Nat) (s : State U Ω P) (r : Request U) :
    let ans := (D.transition k s r).answer
    minted ans.state x = minted s x ∪ (stamp x ans.reply).toFinset := by
  rcases s with ⟨seed, _ | g⟩
  · cases r with
    | create u xs =>
      cases xs with
      | nil =>
        change (D.create seed u).whole.net.issued ∅ x =
          ∅ ∪ (if x = u then some 0 else none).toFinset
        by_cases eq : x = u <;>
          simp [Network.issued,Network.personal,Data.create,Group.create,eq]
      | cons => exact (Finset.union_empty _).symm
    | _ => exact (Finset.union_empty _).symm
  cases r with
  | create _ xs => cases xs <;> exact (Finset.union_empty _).symm
  | add u y => rw [Data.transition]; exact minted_issue x D seed g _ _ _ _
  | remove u y => rw [Data.transition]; exact minted_issue x D seed g _ _ _ _
  | update u => rw [Data.transition]; exact minted_issue x D seed g _ _ _ _
  | deliver u c y =>
    rw [Data.transition]
    unfold Data.deliver
    split
    · exact (Finset.union_empty _).symm
    split <;> exact (Finset.union_empty _).symm
  | _ => exact (Finset.union_empty _).symm

theorem minted_call (x : U) (r : Request U) (b : Bool) :
    let ans := (D.derived f).game.call k ω st r (resulting r b)
    minted ans.state.1.1 x = minted st.1.1 x ∪ (mark x ans.reply).toFinset := by
  cases r with
  | challenge u c => cases b <;> exact (Finset.union_empty _).symm
  | reveal _ _ => exact (Finset.union_empty _).symm
  | compromise u => exact minted_transition x D k st.1.1 (.compromise u)
  | _ => exact minted_transition x D k st.1.1 _

def ledger (x : U) (ls : List (Frame U Ω P n)) : View :=
  (ls.filterMap fun p ↦ mark x p.answer.reply).toFinset

theorem ledger_cons (x : U) (p : Frame U Ω P n) (ls : List (Frame U Ω P n)) :
    ledger x (p :: ls) = (mark x p.answer.reply).toFinset ∪ ledger x ls := by
  unfold ledger
  rw [List.filterMap_cons]
  cases eq : mark x p.answer.reply <;> simp

theorem ledger_length (x : U) (ls : List (Frame U Ω P n)) :
    (ledger x ls).card ≤ ls.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

theorem enter_all (x : U) :
    let G := (D.derived f).game
    minted (G.finish k ω w j st a).1.1 x = minted st.1.1 x ∪ ledger x (frames G k ω w j st a) := by
  induction a generalizing st j with
  | stop => exact (Finset.union_empty _).symm
  | ask r next ih =>
    dsimp only [Game.finish,frames]
    rw [ih,ledger_cons,← Finset.union_assoc]
    rw [← show resulting r (w j) = (if r.cost = 0 then none else some (w j)) from rfl,
      minted_call]

theorem entries (x : U) :
    minted ((D.derived f).game.finalState A k w ω).1.1 x =
      ledger x (journal (D.derived f).game k ω w A) := by
  have eq := enter_all (D := D) (f := f) (k := k) (ω := ω) (w := w) (j := 0)
    (st := ((D.derived f).game.init k ω).1) (a := A ((D.derived f).game.init k ω).2) x
  exact eq.trans (Finset.empty_union _)

def localLedger (x : U) (seen : View) (ls : List (Frame U Ω P n)) : View :=
  ledger x ls ∩ insert 0 (seen.image Nat.succ)

theorem trim {s : State U Ω P} {ls : List (Frame U Ω P n)}
    (present : s.group = some g) (x : U) (labels : minted s x = ledger x ls) :
    g.whole.net.issued (g.inbox x) x = localLedger x (g.inbox x) ls := by
  rw [localLedger,← labels,minted,present]
  ext i
  have sub : insert 0 ((g.inbox x).image Nat.succ) ⊆ insert 0 (g.whole.seen.image Nat.succ) :=
    Finset.insert_subset_insert 0 (Finset.image_subset_image (g.sub x))
  rw [Finset.mem_inter]
  constructor
  · intro h
    obtain ⟨mem,fresh⟩ := Finset.mem_filter.mp h
    exact ⟨Finset.mem_filter.mpr ⟨sub mem,fresh⟩,mem⟩
  rintro ⟨old,member⟩
  exact Finset.mem_filter.mpr ⟨member,(Finset.mem_filter.mp old).2⟩

theorem local_entries (present : ((D.derived f).game.finalState A k w ω).1.1.group = some g)
    (x : U) : g.whole.net.issued (g.inbox x) x =
      localLedger x (g.inbox x) (journal (D.derived f).game k ω w A) :=
  trim present x (entries x)

theorem enough {b : Nat} (limit : Game.QueryBound A b)
    (present : ((D.derived f).game.finalState A k w ω).1.1.group = some g)
    (x : U) : (g.whole.net.issued (g.inbox x) x).card ≤ b := by
  rw [local_entries present x,localLedger]
  refine (Finset.card_le_card Finset.inter_subset_left).trans ((ledger_length _ _).trans ?_)
  rw [← List.length_map (f := Frame.log),journal_log]
  exact limit.length _ _ _ _

end Proofs.BeeKEM.Security.Live.Agreement
