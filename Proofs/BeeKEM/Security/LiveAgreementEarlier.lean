module

public import Proofs.BeeKEM.Security.LiveAgreementJournal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n k i : Nat}
    {x : U} {g : Group U P} {y : Sample U P}

variable {D : Data U Ω P n} {f : Transform Ω n} {G : Machine U Ω P n}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Game.Player U (Response U P n)}
    {st : Backend U Ω P} {j : Nat} {a : Strategy U (Response U P n)}

variable {v : Frame U Ω P n} {pre tail : List (Frame U Ω P n)}

def Emitted (i : Nat) (a : Response U P n) : Prop :=
  ∃ c, ∃ e : Entry U P, a = .inl (.published c e) ∧ e.id = i

def Accounted (D : Data U Ω P n) (s z : State U Ω P) (a : Response U P n) : Prop :=
  ∀ i ∈ (D.sample z).seen, i ∈ (D.sample s).seen ∨ Emitted i a

theorem issued (D : Data U Ω P n) (r : Request U) (seed : Ω) (g : Group U P)
    (a : Action U P) (src : D.supplied seed g.rank a)
    (made : ∀ b : Answer (State U Ω P) (Reply U P), b.op = g.rank →
      Published g.rank (r.record b) (a.send g.whole.keys (g.tree a.author))) :
    let ans := (D.issue r seed g a src made).answer
    Accounted D ⟨seed,some g⟩ ans.state (.inl ans.reply) := by
  unfold Data.issue
  split
  · intro _ i hi
    rcases Finset.mem_insert.mp (show i ∈ insert g.rank g.whole.seen from hi) with rfl | old
    · exact .inr ⟨_,_,rfl,rfl⟩
    exact .inl old
  exact fun _ old ↦ .inl old

theorem accounted (D : Data U Ω P n) (k : Nat) (s : State U Ω P) (r : Request U) :
    let ans := (D.transition k s r).answer
    Accounted D s ans.state (.inl ans.reply) := by
  rcases s with ⟨seed, _ | g⟩
  · cases r with
    | create _ xs => cases xs <;> exact fun _ old ↦ .inl old
    | _ => exact fun _ old ↦ .inl old
  cases r with
  | create _ xs => cases xs <;> exact fun _ old ↦ .inl old
  | add u x => rw [Data.transition]; exact issued D _ seed g _ _ _
  | remove u x => rw [Data.transition]; exact issued D _ seed g _ _ _
  | update u => rw [Data.transition]; exact issued D _ seed g _ _ _
  | deliver u c x =>
    rw [Data.transition]
    unfold Data.deliver
    split
    · exact fun _ old ↦ .inl old
    split <;> exact fun _ old ↦ .inl old
  | _ => exact fun _ old ↦ .inl old

theorem call_accounted (r : Request U) (b : Bool) :
    let ans := (D.derived f).game.call k ω st r (resulting r b)
    Accounted D st.1.1 ans.state.1.1 ans.reply := by
  cases r with
  | challenge _ _ => cases b <;> exact fun _ old ↦ .inl old
  | compromise _ => exact fun _ old ↦ .inl old
  | reveal _ _ => exact fun _ old ↦ .inl old
  | _ => exact accounted D k st.1.1 _

theorem before (part : frames (D.derived f).game k ω w j st a = pre ++ v :: tail)
    (seen : i ∈ (D.sample v.before.1.1).seen) :
    i ∈ (D.sample st.1.1).seen ∨ ∃ p ∈ pre, Emitted i p.answer.reply := by
  induction pre generalizing j st a with
  | nil =>
    cases a with
    | stop => contradiction
    | ask r next =>
      rw [frames,List.nil_append] at part
      obtain rfl := (List.cons.inj part).1
      exact .inl seen
  | cons p pre ih =>
    cases a with
    | stop => contradiction
    | ask r next =>
      rw [frames,List.cons_append] at part
      have rest := (List.cons.inj part).2
      obtain rfl := (List.cons.inj part).1
      rcases ih rest with old | ⟨b,mem,hit⟩
      · rcases call_accounted (D := D) (f := f) (k := k) (ω := ω) (st := st)
          r (w j) i old with kept | first
        · exact .inl kept
        exact .inr ⟨_,List.mem_cons_self,first⟩
      exact .inr ⟨b,List.mem_cons_of_mem _ mem,hit⟩

theorem earlier (part : journal (D.derived f).game k ω w A = pre ++ v :: tail)
    (seen : i ∈ (D.sample v.before.1.1).seen) : ∃ p ∈ pre, Emitted i p.answer.reply := by
  rcases before (D := D) (f := f) (k := k) (ω := ω) (w := w) (j := 0)
      (st := ((D.derived f).game.init k ω).1) (a := A ((D.derived f).game.init k ω).2) part seen with
    impossible | sent
  · exact (Finset.notMem_empty i impossible).elim
  exact sent

theorem reached (ok : Follows D f G k ω w y j st a) (mem : v ∈ frames G k ω w j st a) :
    D.Progress st.1.1 v.before.1.1 := by
  induction a generalizing j st with
  | stop => contradiction
  | ask r next ih =>
    rw [frames] at mem
    rw [Follows] at ok
    rcases List.mem_cons.mp mem with eq | tail
    · subst v
      exact Data.Progress.refl _ _
    exact ok.1.progress.trans (ih _ ok.2 tail)

theorem progress {p : Frame U Ω P n} (ok : Follows D f G k ω w y j st a)
    (part : frames G k ω w j st a = pre ++ v :: tail) (mem : p ∈ pre) :
    D.Progress p.answer.state.1.1 v.before.1.1 := by
  induction pre generalizing st j a with
  | nil => contradiction
  | cons head pre ih =>
    cases a with
    | stop => contradiction
    | ask r next =>
      rw [frames,List.cons_append] at part
      rw [Follows] at ok
      have rest := (List.cons.inj part).2
      rcases List.mem_cons.mp mem with first | old
      · subst p
        rw [← (List.cons.inj part).1]
        apply reached ok.2
        rw [rest]
        exact List.mem_append_right _ List.mem_cons_self
      exact ih ok.2 rest old

theorem Sound.progress {p : Frame U Ω P n} (ok : Sound D f G k ω w A)
    (part : journal G k ω w A = pre ++ v :: tail) (mem : p ∈ pre) :
    D.Progress p.answer.state.1.1 v.before.1.1 :=
  Agreement.progress ok.all part mem

end Proofs.BeeKEM.Security.Live.Agreement
