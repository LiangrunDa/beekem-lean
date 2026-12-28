module

public import Proofs.BeeKEM.Security.LiveWaveRoster

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wave

variable {U T : Type} {P : Suite} {n : Nat} [DecidableEq U]
  (I : Public.Inputs U P) (k : Nat)

def record (s : Public.State U P) : List (Request U) → List (Query U)
  | [] => []
  | r :: rs => r.record (I.plain k s r) :: record (I.plain k s r).state rs

def answers (s : Public.State U P) : List (Request U) → List (Response U P n) →
    List (Response U P n)
  | [], h => h
  | r :: rs, h => answers (I.plain k s r).state rs (h ++ [.inl (I.process k s.1 r).reply])

variable (s : Public.State U P) (rs : List (Request U)) (ok : ∀ r ∈ rs, Initial r)

theorem initial_plain {r : Request U} (hr : Initial r) :
    (I.plain k s r).reply = .inl (I.process k s.1 r).reply ∧
    (I.plain k s r).autoWin = false ∧ r.cost = 0 := by
  cases r <;> first | contradiction | exact ⟨rfl, rfl, rfl⟩

include ok

theorem record_kind : ∀ q ∈ record I k s rs, q.isChallenge = false ∧
    ∀ a v, q ≠ .compromise a v := by
  induction rs generalizing s with
  | nil => intro q h; contradiction
  | cons r rs ih =>
    intro q h
    rcases List.mem_cons.mp h with rfl | h
    · have hi := ok r List.mem_cons_self
      cases r <;> first | contradiction | exact ⟨rfl, fun _ _ h ↦ nomatch h⟩
    · exact ih _ (fun _ hr ↦ ok _ (List.mem_cons_of_mem _ hr)) _ h

theorem perform_script (tail : Tail U P n) (hist : List (Response U P n))
    (j : Nat) (save : Transcript U → T) :
    I.script k s j save (perform tail rs hist) =
      I.script k (feed I k s rs) j (fun tr ↦ save {tr with log := record I k s rs ++ tr.log})
        (tail (answers I k s rs hist)) := by
  induction rs generalizing s hist save with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨reply, auto, cost⟩ := initial_plain I k s (ok r List.mem_cons_self)
    rw [perform, Public.Inputs.script]
    simp only [Public.reading, reply, cost, Nat.add_zero]
    rw [ih _ (fun _ hr ↦ ok _ (List.mem_cons_of_mem _ hr))]
    simp only [record, answers, feed, List.foldl_cons, Transcript.record, auto,
      Bool.false_or, List.cons_append]

end Proofs.BeeKEM.Security.Live.Wave
