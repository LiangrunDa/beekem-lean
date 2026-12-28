module

public import Proofs.BeeKEM.Security.LiveAgreementRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n k i : Nat}
    {x : U} {g : Group U P} {y : Sample U P}

structure Frame (U Ω : Type) [DecidableEq U] (P : Suite) (n : Nat) where
  before : Backend U Ω P
  request : Request U
  bit : Bool
  answer : Answer (Backend U Ω P) (Response U P n)

variable {D : Data U Ω P n} {f : Transform Ω n} {G : Machine U Ω P n}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Game.Player U (Response U P n)}
    {st : Backend U Ω P} {j : Nat} {a : Strategy U (Response U P n)}
    {r : Request U} {b : Bool} {ans : Answer (Backend U Ω P) (Response U P n)}
    {v : Frame U Ω P n}

def Frame.log (v : Frame U Ω P n) := v.request.record v.answer

def frames (G : Machine U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (j : Nat) (st : Backend U Ω P) : Strategy U (Response U P n) → List (Frame U Ω P n)
  | .stop _ => []
  | .ask r next =>
    let ans := G.call k ω st r (resulting r (w j))
    ⟨st,r,w j,ans⟩ :: frames G k ω w (j+r.cost) ans.state (next ans.reply)

def journal (G : Machine U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (A : Game.Player U (Response U P n)) :=
  let init := G.init k ω
  frames G k ω w 0 init.1 (A init.2)

theorem frames_log :
    (frames G k ω w j st a).map Frame.log = (G.execute k ω w j st a).log := by
  induction a generalizing st j with
  | stop => rfl
  | ask r next ih =>
    rw [frames,Game.execute]
    dsimp only [Transcript.record,List.map,Frame.log]
    rw [ih]
    rfl

theorem journal_log : (journal G k ω w A).map Frame.log = (G.run A k w ω).log :=
  frames_log

theorem visit (ok : Follows D f G k ω w y j st a) (mem : v ∈ frames G k ω w j st a) :
    Step D f k ω v.before v.bit v.request y v.answer := by
  induction a generalizing st j with
  | stop => contradiction
  | ask r next ih =>
    rw [frames] at mem
    rw [Follows] at ok
    rcases List.mem_cons.mp mem with eq | tail
    · subst v
      exact ok.1
    exact ih _ ok.2 tail

theorem Sound.visit (ok : Sound D f G k ω w A) (mem : v ∈ journal G k ω w A) :
    Step D f k ω v.before v.bit v.request (D.sample (G.finalState A k w ω).1.1) v.answer :=
  Agreement.visit ok.all mem

theorem Step.ordinary (ok : Step D f k ω st b r y ans) {m : Reply U P}
    (got : ans.reply = .inl m) : Ordinary D y k st.1.1 r ans.state.1.1 m := by
  have resp := ok.answer
  unfold Answered at resp
  split at resp
  · rw [resp.2.1] at got
    contradiction
  · rw [resp.2.1] at got
    contradiction
  · obtain ⟨msg,eq,_,plain⟩ := resp
    obtain rfl := Sum.inl.inj (eq.symm.trans got)
    exact plain

theorem Sound.posted (ok : Sound D f G k ω w A) (mem : v ∈ journal G k ω w A)
    {c : Nat} {e : Entry U P} (got : v.answer.reply = .inl (.published c e)) :
    Posted (D.sample (G.finalState A k w ω).1.1) v.answer.state.1.1 c e :=
  (ok.visit mem).ordinary got

theorem Sound.transferred (ok : Sound D f G k ω w A) (mem : v ∈ journal G k ω w A)
    (got : v.answer.reply = .inl (.delivered i)) :
    ∃ u c x, v.request = .deliver u c x ∧
      Delivered (D.sample (G.finalState A k w ω).1.1) k v.before.1.1 v.answer.state.1.1 u c x i :=
  (ok.visit mem).ordinary got

end Proofs.BeeKEM.Security.Live.Agreement
