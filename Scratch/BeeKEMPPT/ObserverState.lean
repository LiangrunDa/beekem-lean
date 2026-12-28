import Scratch.BeeKEMPPT.ConditionalHKR
import Proofs.BeeKEM.Security.VisibleRouteExtend
import Proofs.BeeKEM.PPT.Frontier.SlimFinal

/-! Separation between the privacy of a state and the security of its terminal score.
The old extension preserves every honest successor in the original state space. -/

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.ObserverState

open Cslib Cslib.Crypto Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open VisibleRoute.Coherent
open ConditionalHKR (ReplyMap ReplyFast tape)
open Copies (pairAt)
open Lottery.Retry (mean mean_const)
open scoped NNReal

variable {P : Nat → Suite} {bits m q r h N : Nat → Nat} {S : Setup P bits} {W : Wire P}
  {z M : Nat}

/-- One buffer, with no computation on the stored answer. -/
def buffer : Machine.Program where
  driver := ⟨fun _ ↦ [], fun _ ↦ command requestCode (.inr (.compromise (0 : User 0))), Prod.snd⟩
  fast := ⟨.const [], .const _, .snd _ _⟩
  coefficient := 1
  degree := 1

def actor (S : Setup P bits) (W : Wire P) (z : Nat)
    (start : Agreement.Response (User M) (P z) (bits z) → Word) :=
  Machine.policy buffer M start (responseCode S W z)

def stored (v : Machine.Cell) : Word := modeState id v

def block (w : Word) := right (get (right (right (right (right (right (right (right w))))))) 0)

theorem block_time : ComputableInPolyTime block encBits encBits :=
  right_time (get_time (right_time (right_time (right_time (right_time (right_time
    (right_time (right_time id'))))))) (.const 0))

def opening (a : (P z).PK) (b : (P z).SK) : Agreement.Response (User M) (P z) (bits z) :=
  .inl (.snapshot ⟨∅,0,none,[],[(a,b)]⟩)

theorem field (S : Setup P bits) (W : Wire P) (z : Nat) (a : (P z).PK) (b : (P z).SK)
    (start : Agreement.Response (User M) (P z) (bits z) → Word) (n : Nat) :
    block (stored (((actor S W z start).resume (some (n,[])) (opening (bits := bits)
      (P := P) (z := z) a b)).value)) = message S z b := by
  let y := responseCode S W z (opening (M := M) (P := P) (bits := bits) (z := z) a b)
  have h : y.length ≤ Machine.capacity buffer (max n y.length) := by
    simp only [Machine.capacity,buffer,pow_one,one_mul]
    omega
  change block (stored (Machine.store buffer (max n y.length) y)) = _
  rw [Machine.store,ite_eq_left h]
  simp only [block,stored,modeState,maybeCode,present,id_eq,right_pair,y,
    opening,responseCode,replyCode,labelWord,snapshotCode,localWord,List.map_cons,List.map_nil,
    pairCode,get,list,Decoder.decode_enc,List.getD_cons_zero]

theorem preserved {Ω : Type} (S : Setup P bits) (W : Wire P) (z : Nat)
    (D : Data (User M) Ω (P z) (bits z)) (w : Ω) (start) (n : Nat)
    (A : Meter.Actor (User M) (Agreement.Response (User M) (P z) (bits z)) Machine.Cell)
    (sim : Extension D (actor S W z start) A) :
    block (stored (A.resume (some (n,[]))
      (.inl (.snapshot (D.snapshot ⟨w,none⟩ 1 0)))).value) =
      message S z ((D.keys w).sk (D.initial w 0)) := by
  have go : ((actor S W z start).move (some (n,[]))).value = .inr (.compromise 0) :=
    Machine.parse_command (M := M) (.inr (.compromise 0))
  have eq := sim.agree (fun _ _ x ↦ x) (some (n,[])) ((⟨w,none⟩,∅),0)
    1 (.compromise 0) false (w,fun _ _ ↦ false) (D.empty_sourced w) go
  change A.resume _ (.inl (.snapshot (D.snapshot ⟨w,none⟩ 1 0))) =
    (actor S W z start).resume _ (.inl (.snapshot (D.snapshot ⟨w,none⟩ 1 0))) at eq
  rw [eq]
  exact field S W z _ _ start n

def publicWord (x s : Word) : Word :=
  labelWord 5 (localWord (viewCode ∅) 0 absent (encList encBits [])
    (encList encBits [pair x s]))

theorem publicWord_time {A : Type} {e : A ↪ Word} {x s : A → Word}
    (hx : ComputableInPolyTime x e encBits) (hs : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun a ↦ publicWord (x a) (s a)) e encBits := by
  have one := (cons encBits).comp ((pair_time hx hs).prod (.const []))
  exact labelWord_time (.const 5) (localWord_time (.const (viewCode ∅)) (.const 0)
    (.const absent) (.const (encList encBits [])) (one.of_enc_eq fun _ ↦ rfl))

def trial (p : Inputs S W m q r) (b : Machine.Program) : ReplyMap := fun v ↦
  let y := publicWord v.1.2 (p.program.pair (v.1.1,v.2)).2
  block (present (pair [] (b.driver.resume ([],y))))

theorem trial_time (p : Inputs S W m q r) (b : Machine.Program) : ReplyFast (trial p b) := by
  have arg := ComputableInPolyTime.fst (encProd encUnary encBits) encBits
  have t := ComputableInPolyTime.snd (encProd encUnary encBits) encBits
  have y := publicWord_time arg.snd' (p.good.time.pair.comp (arg.fst'.prod t)).snd'
  exact block_time.comp (present_time (pair_time (.const []) (b.fast.resume.comp
    ((ComputableInPolyTime.const []).prod y))))

theorem of_extension {Ω : Type} (p : Inputs S W m q r) (b : Machine.Program) (z : Nat)
    (D : Data (User M) Ω (P z) (bits z)) (w : Ω)
    (start alt : Agreement.Response (User M) (P z) (bits z) → Word)
    (sim : Extension D (actor S W z start) (Machine.policy b M alt (responseCode S W z)))
    (i : Fin (2 ^ (S.pairs z).length)) :
    trial p b ((z,W.pk z (D.initial w 0)),tape i) = message S z ((D.keys w).sk (D.initial w 0)) := by
  let B := Machine.policy b M alt (responseCode S W z)
  let n := (start (.inr none)).length
  let v := D.snapshot ⟨w,none⟩ 1 0
  have rB : B.Reached 0 (B.boot (.inr none)).value := .start _
  unfold B at rB
  rw [sim.boot] at rB
  have r' : B.Reached 0 (some (n,[])) := by
    have cap : ([] : Word).length ≤ Machine.capacity buffer n := Nat.zero_le _
    change B.Reached 0 (Machine.store buffer n []) at rB
    rwa [Machine.store,ite_eq_left cap] at rB
  have go : (B.move (some (n,[]))).value = .inr (.compromise 0) := by
    unfold B
    rw [sim.move]
    exact Machine.parse_command (M := M) (.inr (.compromise 0))
  let k := (pairAt S z i).2
  have hi := sim.only 1 0 _ r' (by decide) 0 go v [(D.initial w 0,k)] rfl
  have good := preserved S W z D w start n _ sim
  rw [← hi] at good
  let y := publicWord (W.pk z (D.initial w 0)) (message S z k)
  let out := b.driver.resume ([],y)
  have dom : (B.resume (some (n,[])) (.inl (.snapshot {v with held := [(D.initial w 0,k)]}))).value ≠
      none := by
    rw [hi]
    have running : ((actor S W z start).move (some (n,[]))).value = .inr (.compromise 0) :=
      Machine.parse_command (M := M) (.inr (.compromise 0))
    have eq := sim.agree (fun _ _ x ↦ x) (some (n,[])) ((⟨w,none⟩,∅),0)
      1 (.compromise 0) false (w,fun _ _ ↦ false) (D.empty_sourced w) running
    change B.resume _ (.inl (.snapshot v)) = (actor S W z start).resume _ (.inl (.snapshot v)) at eq
    rw [eq]
    let raw := responseCode S W z (.inl (.snapshot v))
    have cap : raw.length ≤ Machine.capacity buffer (max n raw.length) := by
      simp only [Machine.capacity,buffer,pow_one,one_mul]
      omega
    change Machine.store buffer (max n raw.length) raw ≠ none
    rw [Machine.store,ite_eq_left cap]
    simp
  change block (stored (Machine.store b (max n y.length) out)) = _ at good
  change Machine.store b (max n y.length) out ≠ none at dom
  rw [Machine.store] at good dom
  split at good
  · simp only [block,stored,modeState,maybeCode,present,id_eq,right_pair] at good
    unfold trial ConditionalHKR.tape
    rw [p.good.keys z]
    simp only [block,present,right_pair]
    exact good
  · rename_i neg
    exact (dom (ite_eq_right neg)).elim

def constantSeed (S : Setup P bits) (z M Q H : Nat) (i : Fin (2 ^ (S.pairs z).length)) :
    Wide.Draw (P z) M Q H :=
  let a := pairAt S z i
  (fun _ ↦ a,fun _ ↦ ((a.1,a),fun _ ↦
    (fun _ ↦ (S.key z).symm (fun _ ↦ false),fun _ ↦ ((S.coins z).run (fun _ ↦ false)).value)))

abbrev Start (P : Nat → Suite) (bits : Nat → Nat) (z M : Nat) :=
  Agreement.Response (User M) (P z) (bits z) → Word

def realizes (S : Setup P bits) (W : Wire P) (b : Machine.Program)
    (z M Q H : Nat) (hh : 0 < H) (start alt : Start P bits z M) :=
  Extension (Wide.generate M Q H hh (S.K z) (S.e z)) (actor S W z start)
    (Machine.policy b M alt (responseCode S W z))

theorem unit_mass (p : Inputs S W m q r) (b : Machine.Program)
    {Q H : Nat} {hh : 0 < H} {start alt : Start P bits z M}
    (sim : realizes S W b z M Q H hh start alt) :
    ConditionalHKR.matched S W (fun l ↦ (S.pairs l).length) (trial p b) z = 1 := by
  have eq (i j : Fin (2 ^ (S.pairs z).length)) :
      trial p b ((z,W.pk z (pairAt S z i).1),ConditionalHKR.tape j) =
        message S z (pairAt S z i).2 := by
    have step := of_extension p b z _ (constantSeed S z M Q H i) start alt sim j
    change trial p b _ = message S z ((S.K z).sk (pairAt S z i).1) at step
    rw [show (S.K z).sk (pairAt S z i).1 = (pairAt S z i).2 from S.pointwise z _] at step
    exact step
  have pos : 0 < 2 ^ (S.pairs z).length := by positivity
  simp only [ConditionalHKR.matched,eq,ite_true,mean_const pos]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

/-- Under HKR no uniform buffer implementation of this exact extension works
at any sufficiently large positive-width parameter. -/
theorem separation (p : Inputs S W m q r) (hk : HKR S W) (b : Machine.Program) :
    ∀ᶠ z in Filter.atTop, 0 < bits z → ∀ (M Q H : Nat) (hh : 0 < H) (start alt : Start P bits z M),
      ¬realizes S W b z M Q H hh start alt := by
  obtain ⟨ε,small,cover⟩ := ConditionalHKR.public_reply p hk p.size.pairs (trial_time p b)
  obtain ⟨k,bound⟩ := (Cslib.Crypto.negligible_iff ε).mp small 0 1 zero_lt_one
  refine Filter.eventually_atTop.mpr ⟨k,fun z hz pos M Q H hh start alt sim ↦ ?_⟩
  have lt : ε z < 1 := by simpa only [pow_zero,one_mul] using bound z hz
  have ge := cover z pos
  rw [unit_mass p b sim] at ge
  exact (not_le_of_gt (show (ε z : ℝ) < 1 by exact_mod_cast lt)) ge

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ObserverState
