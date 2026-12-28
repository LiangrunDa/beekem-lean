module

public import Proofs.BeeKEM.Security.CostBase
public import Proofs.BeeKEM.Security.SingleChallenge

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost

open SingleChallenge

inductive Op where
  | cpu | init | move | ordinary | challenge | sample | encode | forward | graph | draw
  deriving DecidableEq

abbrev Fees := Op → Nat

def Covered (f : Fees) (u : Nat) : Prop := ∀ a, f a ≤ u

variable {U Ω S R K : Type} (f : Fees) (D : Source U Ω S R K)

def challengeFee := f .challenge + f .sample + f .encode + f .encode + 2 * f .cpu

def serve (k : Nat) (ω : Coins Ω K) (st : S × Nat) :
    Request U → Tick (Offer (S × Nat) R)
  | .challenge x n =>
    let a := D.challenge k ω.1 st.1 x n
    let z := ω.2 st.2
    let real := D.encode a.reply
    let fake := D.encode (a.reply.map (fun _ ↦ z))
    ⟨⟨⟨(a.state, st.2 + 1), real, a.op, a.seen, a.autoWin⟩, fake⟩, challengeFee f⟩
  | r =>
    let a := D.ordinary k ω.1 st.1 r
    ⟨⟨⟨(a.state, st.2), a.reply, a.op, a.seen, a.autoWin⟩, a.reply⟩, f .ordinary⟩

@[simp] theorem serve_value (k : Nat) (ω : Coins Ω K) (st : S × Nat) (r : Request U) :
    (serve f D k ω st r).value = D.offer k ω st r := by
  cases r <;> rfl

@[simp] theorem serve_steps (k : Nat) (ω : Coins Ω K) (st : S × Nat) (r : Request U) :
    (serve f D k ω st r).steps = if r.cost = 0 then f .ordinary else challengeFee f := by
  cases r <;> rfl

def interact (c k i : Nat) (b : Bool) (ω : Coins Ω K) (st : S × Nat) :
    Strategy U R → Tick (Result U)
  | .stop guess => ⟨⟨⟨D.graph st.1, [], guess, false⟩, []⟩, 2 * f .cpu + f .graph⟩
  | .ask r next =>
    let m := route c i st.2 r
    let offers := serve f D k ω st r
    let a := offers.value.dispatch b m
    let tail := interact c k i b ω a.state (next a.reply)
    ⟨tail.value.record r m a,
      tail.steps + (15 * f .cpu + f .move + offers.steps + m.cost * f .forward)⟩

theorem interact_value (c k i : Nat) (b : Bool) (ω : Coins Ω K) (st : S × Nat)
    (a : Strategy U R) :
    (interact f D c k i b ω st a).value = D.execute k ω b st (compile c i st.2 a) := by
  induction a generalizing st with
  | stop => rfl
  | ask r next ih =>
    have adv (m : Route) : ((D.offer k ω st r).dispatch b m).state.2 = st.2 + r.cost := by
      cases m <;> cases b <;> rfl
    simp only [interact, serve_value, ih, adv, compile, Source.execute]

def report (z : Result U) : Nat :=
  let l := z.trace.log.length
  let n := challengeCount z.trace.log
  2 * f .cpu + f .graph + l * (15 * f .cpu + f .move) +
    (l - n) * f .ordinary + n * challengeFee f + z.forwarded.length * f .forward

theorem report_record (z : Result U) (r : Request U) (m : Route) (a : Answer S R) :
    report f (z.record r m a) = report f z +
      (15 * f .cpu + f .move + (if r.cost = 0 then f .ordinary else challengeFee f) +
        m.cost * f .forward) := by
  have fw : (z.record r m a).forwarded.length = z.forwarded.length + m.cost := by
    cases m <;> rfl
  have le : challengeCount z.trace.log ≤ z.trace.log.length := List.countP_le_length
  have cnt : challengeCount (z.record r m a).trace.log = r.cost + challengeCount z.trace.log :=
    z.trace.count r a
  have len : (z.record r m a).trace.log.length = z.trace.log.length + 1 := rfl
  simp only [report, fw, cnt, len]
  by_cases h : r.cost = 0
  · have sub : z.trace.log.length + 1 - challengeCount z.trace.log =
        z.trace.log.length - challengeCount z.trace.log + 1 := by omega
    rw [h, Nat.zero_add, sub, ite_eq_left rfl]
    ring
  · have one : r.cost = 1 := by cases r <;> first | rfl | exact False.elim (h rfl)
    rw [ite_eq_right h, one, Nat.add_comm 1, Nat.add_sub_add_right]
    ring

theorem interact_steps (c k i : Nat) (b : Bool) (ω : Coins Ω K) (st : S × Nat)
    (a : Strategy U R) :
    (interact f D c k i b ω st a).steps = report f (interact f D c k i b ω st a).value := by
  induction a generalizing st with
  | stop => simp [interact, report]
  | ask r next ih => simp only [interact, ih, report_record, serve_steps]

def online (A : Game.Player U R) (c k i : Nat) (b : Bool) (ω : Coins Ω K) : Tick (Result U) :=
  let start := D.init k ω.1
  let z := interact f D c k i b ω (start.1, 0) (A start.2)
  ⟨z.value, 2 * f .cpu + f .init + f .move + z.steps⟩

@[simp] theorem online_value (A : Game.Player U R) (c k i : Nat) (b : Bool) (ω : Coins Ω K) :
    (online f D A c k i b ω).value = D.run A c k i b ω := by
  simp only [online, interact_value, Source.run]

theorem online_report (A : Game.Player U R) (c k i : Nat) (b : Bool) (ω : Coins Ω K) :
    (online f D A c k i b ω).steps =
      2 * f .cpu + f .init + f .move + report f (D.run A c k i b ω) := by
  simp only [online, interact_steps, interact_value, Source.run]

theorem online_forwarded (A : Game.Player U R) (c k i : Nat) (b : Bool) (ω : Coins Ω K) :
    (online f D A c k i b ω).value.forwarded.length ≤ 1 := by
  rw [online_value]
  exact D.forwarded_le_one _ _ _ _ _ _

theorem online_length {q : Nat} {A : Game.Player U R} (hA : Game.QueryBound A q)
    (c k i : Nat) (b : Bool) (ω : Coins Ω K) :
    (online f D A c k i b ω).value.trace.log.length ≤ q := by
  rw [online_value, D.run_eq]
  exact hA.length _ _ _ _

variable {f D} {q u : Nat} {A : Game.Player U R}

theorem report_le {z : Result U} (hf : Covered f u)
    (len : z.trace.log.length ≤ q) (one : z.forwarded.length ≤ 1) :
    report f z ≤ (22 * q + 4) * u := by
  let l := z.trace.log.length
  let n := challengeCount z.trace.log
  have cnt : n ≤ l := List.countP_le_length
  have cheap : f .ordinary ≤ 6 * u := by have := hf .ordinary; omega
  have exp : challengeFee f ≤ 6 * u := by
    have := hf .challenge
    have := hf .sample
    have := hf .encode
    have := hf .cpu
    unfold challengeFee
    omega
  have both := Nat.add_le_add (Nat.mul_le_mul_left (l - n) cheap)
    (Nat.mul_le_mul_left n exp)
  rw [← Nat.add_mul, Nat.sub_add_cancel cnt] at both
  have asks : l * (15 * f .cpu + f .move) ≤ q * (15 * u + u) :=
    Nat.mul_le_mul len (Nat.add_le_add (Nat.mul_le_mul_left _ (hf _)) (hf _))
  have setup := Nat.add_le_add (Nat.mul_le_mul_left 2 (hf .cpu)) (hf .graph)
  have total := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add setup asks)
    (both.trans (Nat.mul_le_mul_right _ len))) (Nat.mul_le_mul one (hf .forward))
  simp only [report, ← Nat.add_assoc] at total ⊢
  exact total.trans_eq (by ring)

def onlineBound (q u : Nat) := (22 * q + 8) * u

theorem online_steps (hA : Game.QueryBound A q) (hf : Covered f u)
    (D : Source U Ω S R K) (c k i : Nat) (b : Bool) (ω : Coins Ω K) :
    (online f D A c k i b ω).steps ≤ onlineBound q u := by
  have len := online_length f D hA c k i b ω
  rw [online_value] at len
  rw [online_report]
  have start := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (hf .cpu))
    (hf .init)) (hf .move)
  exact (Nat.add_le_add start (report_le hf len (D.forwarded_le_one _ _ _ _ _ _))).trans_eq
    (by unfold onlineBound; ring)

theorem online_poly {q u : Nat → Nat} (hq : PolyBound q) (hu : PolyBound u) :
    PolyBound (fun z ↦ onlineBound (q z) (u z)) :=
  (((PolyBound.const 22).mul hq).add (PolyBound.const 8)).mul hu

end Proofs.BeeKEM.Security.Cost
