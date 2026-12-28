module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesAdaptive
public import Proofs.BeeKEM.Security.PhaseRepeatedBlock

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles

open Growing Live.Wave Wide Wide.Select Wide.Select.Common.Pack

variable {m n k r e j o c d : Nat} {P : Suite}
    {a b x y u : User m} {xs work : List (User m)}
    {t w : Row (User m)} {rows : List (Row (User m))}
    {g : DAG} {s : View} {qs pre post : List (Query (User m))}

open IdealSecret

variable {users : List (User m)} {h : Public.Group (User m) P} {C : User m → Nat}
  {used : Finset (User m × Nat)} {msg : Observe P n m}

def secret : Live.Wave.Response (User m) P n → Option (Bits n)
  | .inr z => z
  | _ => none

def received (h : Observe P n m) := h.filterMap secret

def last (h : Observe P n m) : Bits n := (received h).getLast?.getD (fun _ ↦ false)

theorem last_append {tail : Observe P n m} {key : Bits n} (single : received tail = [key]) :
    last (msg ++ tail) = key := by
  rw [last,received,List.filterMap_append,←received,←received,single]
  simp

variable (I : Public.Inputs (User m) P) (k : Nat)
    (out : Public.Root (User m) P → Bits n) (ys : Nat → Bits n) (w : Nat → Bool)

theorem quiet (st : Public.State (User m) P) (j : Nat) {rs : List (Request (User m))}
    (clean : ∀ x ∈ rs, Cycles.Quiet x) :
    received (responses I k out ys w st j rs) = [] := by
  induction rs generalizing st j with
  | nil => rfl
  | cons z zs ih =>
    have no : secret (Public.responseAt out ys w j z (I.plain k st z)) = none := by
      have := clean z List.mem_cons_self
      cases z <;> first | contradiction | rfl
    rw [responses,received,List.filterMap_cons,no]
    exact ih _ _ (fun _ h ↦ clean _ (List.mem_cons_of_mem _ h))

theorem challenge_reply (member : (h.tree x).Member x) (cnt : h.count x+1 = e)
    (free : (x,e) ∉ used) (j : Nat) :
    received (responses I k out ys w (some h,used) j (request x e)) =
      [if w j then out (Round.address h x) else ys j] := by
  have move : (I.plain k (some h,used) (.update x)).state = (some (Round.post I h x),used) :=
    (update I k used member).state
  have value : (Round.post I h x).root x e = some (Round.address h x) := by
    rw [←cnt,Round.lookup]
  simp only [received,request,responses,move]
  simp only [Public.responseAt,Public.Inputs.plain,Public.fetch,Public.read,free,↓reduceIte,
    Option.bind_some,value,Sum.map_inl,Sum.map_inr,Option.map_some,Request.cost,Nat.add_zero]
  rfl

theorem common_reply (good : (a :: b :: xs).Nodup) :
    ∃ p, received (responses I k out ys w (none,∅) 0 (start a b xs)) =
      [if w 0 then out p else ys 0] := by
  obtain ⟨h,done,ready⟩ := prepare I k good
  have clean : ∀ x ∈ sendTo a (base xs + 1) (b :: xs), Cycles.Quiet x := by
    intro x mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    trivial
  have idx : h.count a + 1 = base xs + 1 := congrArg Nat.succ (ready.count.trans ready.rank)
  refine ⟨Round.address h a,?_⟩
  rw [start,responses_split,responses_split,done.state,done.log,setup_count good]
  simp only [received,List.filterMap_append]
  rw [←received,quiet _ _ _ _ _ _ _ (Cycles.setup_quiet _ _ _),
    ←received,challenge_reply _ _ _ _ _ ready.member idx (Finset.notMem_empty _),
    ←received,quiet _ _ _ _ _ _ _ clean]
  rfl

def batch (x : User m) (c r : Nat) := steps x r ++ [.compromise x] ++ request x (c+r+1)

theorem block_reply (ok : Ready users c C h used) (hx : x ∈ users) (j r : Nat) :
    received (responses I k out ys w (some h,used) j (batch x (C x) r)) =
      [if w j then out (Round.address (rotate I h x r) x) else ys j] := by
  obtain ⟨v,steady⟩ := ok.fixed
  let z := rotate I h x r
  have stage : Run I k (some h,used) (steps x r ++ [.compromise x])
      (some z,used) (turns x h.rank r ++ [.compromise x (z.inbox x)]) :=
    (rotate.run I k used steady hx r).append (Run.one rfl rfl)
  have clean : ∀ y ∈ steps x r ++ [.compromise x], Cycles.Quiet y := by
    intro y mem
    simp only [steps,List.mem_append,List.mem_replicate,List.mem_singleton] at mem
    rcases mem with ⟨_,rfl⟩ | rfl <;> trivial
  have size : challengeCount (turns x h.rank r ++ [.compromise x (z.inbox x)]) = 0 := by
    have empty := Cycles.turns_count x h.rank r
    simp only [challengeCount,List.countP_append] at empty ⊢
    rw [empty]
    rfl
  have idx : z.count x+1 = C x+r+1 := by rw [show z = rotate I h x r from rfl,count,ok.count]
  have free : (x,C x+r+1) ∉ used := by
    intro old
    have := ok.asked _ _ old
    omega
  rw [batch,responses_split,stage.state,stage.log,size,Nat.add_zero j]
  simp only [received,List.filterMap_append]
  rw [←received,quiet _ _ _ _ _ _ _ clean,List.nil_append]
  exact challenge_reply _ _ _ _ _ ((rotate.fixed I steady hx r).member hx) idx free _

theorem start_count (good : (a :: b :: xs).Nodup) :
    challengeCount (startLog a b xs) = 1 := by
  simpa only [history,records,List.flatMap_nil,List.append_nil,List.length_nil] using
    count_challenges (rows := []) (r := 0) good

theorem row_count (z : Row (User m)) (r : Nat) : challengeCount (z.entries r) = 1 := by
  have first := Cycles.turns_count z.who z.op r
  simp only [challengeCount,Row.entries,List.countP_append] at first ⊢
  rw [first]
  rfl

theorem perform_append (tail : Tail (User m) P n) (rs extra : List (Request (User m))) :
    perform tail (rs ++ extra) msg = perform (perform tail extra) rs msg := by
  induction rs generalizing msg with
  | nil => rfl
  | cons y rs ih => exact congrArg (Strategy.ask y) (funext fun _ ↦ ih)

theorem perform_trace (tail : Tail (User m) P n) (rs : List (Request (User m)))
    (s : Public.State (User m) P) (j : Nat) :
    Phase.trace I out ys w k j s (perform tail rs msg) =
      Cycles.front (Live.Wave.record I k s rs)
        (Phase.trace I out ys w k (j + challengeCount (Live.Wave.record I k s rs)) (feed I k s rs)
          (tail (msg ++ responses I k out ys w s j rs))) := by
  induction rs generalizing s j msg with
  | nil => simp only [perform,feed,Live.Wave.record,challengeCount_nil,responses,List.append_nil]; rfl
  | cons y rs ih =>
    have auto : (I.plain k s y).autoWin = false := by cases y <;> rfl
    have cost : (if (y.record (I.plain k s y)).isChallenge then 1 else 0) = y.cost := by
      cases y <;> rfl
    rw [perform,Phase.trace]
    dsimp only
    rw [ih]
    simp only [Live.Wave.record,challengeCount_cons,cost,← Nat.add_assoc,feed,List.foldl_cons,List.append_assoc,
      List.nil_append,Transcript.record,auto,Bool.false_or,Cycles.front,responses,List.cons_append]

end LocalCycles
end Proofs.BeeKEM.Security.Live.Phase
