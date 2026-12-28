module

public import Proofs.BeeKEMVariants.D1.Stage.Message
public import Proofs.BeeKEMVariants.D1.Tables.FlatRef
public import Proofs.BeeKEMVariants.D1.Protocol.LogicLookup
public import Proofs.BeeKEMVariants.D1.Simulation.SensorTable

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Link
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open BeeKEMVariants.Dynamic.Embedding

variable {Q M : ℕ} {A : Type} {e : A ↪ Word}

def live (plan : Word) : Bool :=
  decide (D1Logic.kind plan = 2) && D1Logic.rotate (right plan)

def active (M : ℕ) (work plan : Word) (o : ℕ) : Bool :=
  if o = 0 ∨ o = M then live plan else inView (Flat.dirty work) (M-o)

def child (M o : ℕ) (r : Bool) : ℕ :=
  if o = M then 1 else if r then 2*(M-o)+1 else 2*(M-o)

def address (M now : ℕ) (work amended : Word) (o : ℕ) (r : Bool) :=
  D1Logic.Lookup.project M amended now (Flat.read work (child M o r))

def connect (M b a : ℕ) : Sensor.Link :=
  if a < b then
    if a % (M+1) = 0 then (false,a+1)
    else if a % (M+1) = M then Sensor.empty
    else (true,a+1)
  else Sensor.empty

def links (M now : ℕ) (work amended plan : Word) (o : ℕ) (r : Bool) : Sensor.Link :=
  if o = 0 ∨ (o = M ∧ r) then Sensor.empty
  else if active M work plan o then
    connect M (now*(M+1)+o) (address M now work amended o r)
  else Sensor.empty

theorem live_eq (c : Stage.Index Q M) (u : Stage.Command M) :
    live (D1Port.decisionCode (c.plan u)) = c.live u := by
  rw [live, ← D1Logic.decision_eq, Stage.Index.live, Stage.Index.event]
  cases c.plan u with
  | publish a =>
    simp [D1Logic.decision,D1Logic.post,D1Logic.kind,left_pair,right_pair,
      unaryWord_length,D1Logic.rotate_ev]
  | ask b _ => cases b <;> simp [D1Logic.decision]
  | _ => simp [D1Logic.decision,D1Logic.deny]

theorem active_eq (c : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M) (o : ℕ) :
    active M (Flat.encode (c.work q u)) (D1Port.decisionCode (c.plan u)) o =
      c.active q u o := by
  rw [active,live_eq,Flat.dirty_encode,inView_value]
  rfl

theorem project_eq (a : Birth.Symbol Q M) (f : Fin Q → Bool) (q : Fin Q) :
    D1Logic.Lookup.project M (D1Logic.Lookup.table f) q.val (Flat.symbol a) =
      (Birth.project M f q a).val := by
  cases a with
  | inl i =>
    simp [D1Logic.Lookup.project,Flat.symbol,Flat.leaf,left_pair,right_pair,unaryWord_length,
      D1Logic.Lookup.member_eq,Birth.project]
  | inr a =>
    simp [D1Logic.Lookup.project,Flat.symbol,Flat.parent,left_pair,right_pair,unaryWord_length,
      Birth.project]

theorem ref_eq (v : Stage.Version Q M) (f : Fin Q → Bool) (q : Fin Q) {i : ℕ}
    (bound : i < Flat.width M) :
    D1Logic.Lookup.project M (D1Logic.Lookup.table f) q.val (Flat.read (Flat.encode v) i) =
      (Birth.ref (v.addresses f q i)).val := by
  rw [Flat.read_encode _ bound,Stage.Version.addresses,Function.comp_apply]
  cases v.nodes i <;> exact project_eq _ _ _

theorem child_bound (M o : ℕ) (r : Bool) : child M o r < Flat.width M := by
  unfold child Flat.width
  split_ifs <;> omega

theorem address_eq (c : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M) (o : ℕ) (r : Bool) :
    address M q.val (Flat.encode (c.work q u)) (D1Logic.Lookup.table (c.amend q u)) o r =
      (Birth.ref ((c.work q u).addresses (c.amend q u) q (child M o r))).val :=
  ref_eq _ _ _ (child_bound M o r)

theorem connect_eq (a b : Birth.Addr Q M) :
    connect M b.val a.val =
      Loop.link (if a < b then
        match Birth.role a with
        | .member => .leaf a
        | .parent => .fork a
        | .session => .skip
      else .skip) := by
  simp only [connect,Birth.role,Fin.lt_def]
  split_ifs <;> rfl

theorem links_eq (c : Stage.Index Q M) (q : Fin Q) (u : Stage.Command M)
    (o : Fin (M+1)) (r : Bool) :
    links M q.val (Flat.encode (c.work q u)) (D1Logic.Lookup.table (c.amend q u))
      (D1Port.decisionCode (c.plan u)) o.val r = Loop.link (Stage.linkAt c q u o r) := by
  rw [links,active_eq,address_eq,← Birth.slot_val,connect_eq]
  unfold Stage.linkAt Controller.pointer
  have role : Birth.role (Birth.slot q o) =
      if o.val = 0 then .member else if o.val = M then .session else .parent := by
    rw [Birth.role,Birth.slot_val,Nat.mul_add_mod_of_lt o.isLt]
  rw [role]
  by_cases zero : o.val = 0
  · simp [zero]
    rfl
  by_cases last : o.val = M
  · have hm : M ≠ 0 := last ▸ zero
    cases r <;> simp [Stage.Index.target,Stage.Index.active,child,last,hm]
    · split <;> rfl
    · rfl
  simp only [Stage.Index.target,Stage.Index.active,child,zero,last,
    false_or,false_and,ite_false,decide_eq_true_eq,Birth.side]
  split <;> rfl

section Time

variable {m now o a b : A → ℕ} {work amended plan : A → Word} {r : A → Bool}

@[fun_prop] theorem live_time (hp : ComputableInPolyTime plan e encBits) :
    ComputableInPolyTime (fun x ↦ live (plan x)) e encBool := by
  unfold live
  fun_prop

@[fun_prop] theorem active_time
    (hm : ComputableInPolyTime m e encUnary)
    (hw : ComputableInPolyTime work e encBits)
    (hp : ComputableInPolyTime plan e encBits)
    (ho : ComputableInPolyTime o e encUnary) :
    ComputableInPolyTime (fun x ↦ active (m x) (work x) (plan x) (o x)) e encBool := by
  unfold active
  fun_prop

@[fun_prop] theorem child_time
    (hm : ComputableInPolyTime m e encUnary)
    (ho : ComputableInPolyTime o e encUnary)
    (hr : ComputableInPolyTime r e encBool) :
    ComputableInPolyTime (fun x ↦ child (m x) (o x) (r x)) e encUnary := by
  unfold child
  fun_prop

@[fun_prop] theorem address_time
    (hm : ComputableInPolyTime m e encUnary)
    (hn : ComputableInPolyTime now e encUnary)
    (hw : ComputableInPolyTime work e encBits)
    (ht : ComputableInPolyTime amended e encBits)
    (ho : ComputableInPolyTime o e encUnary)
    (hr : ComputableInPolyTime r e encBool) :
    ComputableInPolyTime (fun x ↦ address (m x) (now x) (work x) (amended x) (o x) (r x))
      e encUnary :=
  D1Logic.Lookup.project_time hm ht hn (Flat.read_time hw (child_time hm ho hr))

@[fun_prop] theorem connect_time
    (hm : ComputableInPolyTime m e encUnary)
    (hb : ComputableInPolyTime b e encUnary)
    (ha : ComputableInPolyTime a e encUnary) :
    ComputableInPolyTime (fun x ↦ connect (m x) (b x) (a x)) e Sensor.linkEncoding := by
  have rem := unary_mod' ha (unary_add' hm (.const 1))
  have code := unary_add' ha (.const 1)
  have empty : ComputableInPolyTime (fun _ : A ↦ Sensor.empty) e Sensor.linkEncoding :=
    .const _
  exact (unary_lt' ha hb).ite_decide
    ((rem.decide_eq' (.const 0)).ite_decide (prod (.const false) code)
      ((rem.decide_eq' hm).ite_decide empty (prod (.const true) code))) empty

@[fun_prop] theorem links_time
    (hm : ComputableInPolyTime m e encUnary)
    (hn : ComputableInPolyTime now e encUnary)
    (hw : ComputableInPolyTime work e encBits)
    (ht : ComputableInPolyTime amended e encBits)
    (hp : ComputableInPolyTime plan e encBits)
    (ho : ComputableInPolyTime o e encUnary)
    (hr : ComputableInPolyTime r e encBool) :
    ComputableInPolyTime
      (fun x ↦ links (m x) (now x) (work x) (amended x) (plan x) (o x) (r x))
      e Sensor.linkEncoding := by
  unfold links
  fun_prop

end Time

section Size

theorem connect_bound (M b a : ℕ) : (connect M b a).2 ≤ b := by
  unfold connect Sensor.empty
  split_ifs <;> simp only <;> omega

theorem links_bound (M now : ℕ) (work amended plan : Word) (o : ℕ) (r : Bool) :
    (links M now work amended plan o r).2 ≤ now*(M+1)+o := by
  unfold links
  split
  · exact Nat.zero_le _
  split
  · exact connect_bound _ _ _
  exact Nat.zero_le _

theorem links_length (M now : ℕ) (work amended plan : Word) (o : ℕ) (r : Bool) :
    (Sensor.linkEncoding (links M now work amended plan o r)).length ≤ now*(M+1)+o+3 := by
  have h := links_bound M now work amended plan o r
  simp only [Sensor.linkEncoding,length_encProd,encBool_apply,List.length_cons,List.length_nil,
    encUnary_apply,List.length_replicate]
  omega

theorem output_length {now o : ℕ} (before : now < Q) (inside : o ≤ M)
    (work amended plan : Word) (r : Bool) :
    (Sensor.linkEncoding (links M now work amended plan o r)).length ≤ Q*(M+1)+3 := by
  refine (links_length _ _ _ _ _ _ _).trans ?_
  have h := Nat.mul_le_mul_right (M+1) (show now+1 ≤ Q from before)
  rw [Nat.succ_mul] at h
  omega

end Size

end BeeKEMVariants.Dynamic.D1Link
end
