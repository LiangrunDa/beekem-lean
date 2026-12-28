module

public import Proofs.BeeKEMVariants.D1.Embedding.Address
public import Proofs.BeeKEMVariants.D1.Simulation.Bounds
public import Proofs.BeeKEMVariants.Common.UniformChoice
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Index
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open BeeKEMVariants.Dynamic.Embedding Replay

abbrev Path := List (Bool × Bool)

def pairEncoding := encProd encBool encBool
def pathEncoding := encList pairEncoding

def num (b : Bool) := if b then 1 else 0
def bit (n : ℕ) := decide (n = 1)
def digit (a : Bool × Bool) := num a.1 * 2 + num a.2
def up (n : ℕ) := (n-1)/4
def head (n : ℕ) : Bool × Bool :=
  let d := (n-1)%4
  (bit (d/2),bit (d%2))

private theorem num_lt (b : Bool) : num b < 2 := by cases b <;> decide
private theorem bit_num (b : Bool) : bit (num b) = b := by cases b <;> decide

private theorem digit_lt (a : Bool × Bool) : digit a < 4 := by
  rcases a with ⟨x,y⟩
  cases x <;> cases y <;> decide

private theorem div_digit {k d n : ℕ} (h : d < n) : (k*n+d)/n = k := by
  rw [Nat.mul_comm k, Nat.mul_add_div (Nat.zero_lt_of_lt h), Nat.div_eq_of_lt h, Nat.add_zero]

private theorem push_lt {k K d n : ℕ} (hk : k < K) (hd : d < n) : k*n + d < K*n := by
  have h := Nat.mul_le_mul_right n hk
  rw [Nat.succ_mul] at h
  exact (Nat.add_lt_add_left hd _).trans_le h

def rank : Path → ℕ
  | [] => 0
  | a :: p => rank p * 4 + digit a + 1

theorem rank_lt {h : ℕ} {p : Path} (hp : p.length < h) : rank p < tasks h := by
  induction h generalizing p with
  | zero => omega
  | succ h ih =>
    rw [tasks]
    cases p with
    | nil => simp [rank]
    | cons a p =>
      rw [rank]
      have ht := ih (Nat.lt_of_succ_lt_succ hp)
      have hd := digit_lt a
      omega

def ancestors (h n : ℕ) := (List.range h).map fun i ↦ up^[i] n

def unrank (h n : ℕ) : Path :=
  ((ancestors h n).filter fun i ↦ decide (0 < i)).map head

private theorem ancestors_succ (h n : ℕ) :
    ancestors (h+1) n = n :: ancestors h (up n) := by
  simp only [ancestors,List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,
    Function.iterate_succ_apply,Function.iterate_zero_apply]

private theorem unrank_zero (h : ℕ) : unrank h 0 = [] := by
  induction h with
  | zero => rfl
  | succ h ih =>
    unfold unrank at ih ⊢
    rw [ancestors_succ]
    simpa only [List.filter_cons,lt_self_iff_false,decide_false,Bool.false_eq_true,↓reduceIte,
      show up 0 = 0 by rfl] using ih

private theorem unrank_succ (h n : ℕ) :
    unrank (h+1) (n+1) = (bit (n%4/2),bit (n%4%2)) :: unrank h (n/4) := by
  simp [unrank,ancestors_succ,head,up]

theorem unrank_rank {h : ℕ} {p : Path} (hp : p.length < h) : unrank h (rank p) = p := by
  induction h generalizing p with
  | zero => omega
  | succ h ih =>
    cases p with
    | nil => exact unrank_zero _
    | cons a p =>
      rw [rank,unrank_succ,Nat.mul_add_mod_of_lt (digit_lt a),div_digit (digit_lt a),
        ih (Nat.lt_of_succ_lt_succ hp)]
      rcases a with ⟨x,y⟩
      cases x <;> cases y <;> rfl

def capped (cap acc : ℕ) (a : Bool × Bool) :=
  min cap (acc*4 + digit a + 1)

def rankCapped (cap : ℕ) (p : Path) := p.reverse.foldl (capped cap) 0

theorem rankCapped_eq {p : Path} {cap : ℕ} (hp : rank p < cap) :
    rankCapped cap p = rank p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [rank] at hp
    rw [rankCapped, List.reverse_cons, List.foldl_append,List.foldl_cons,List.foldl_nil]
    change capped cap (rankCapped cap p) a = _
    rw [ih (by omega),capped,min_eq_right hp.le,rank]

section PathTime
variable {A : Type} {enc : A ↪ List Bool}
    {h n : A → ℕ} {x : A → Bool} {p : A → Path}

private theorem num_time (hx : ComputableInPolyTime x enc encBool) :
    ComputableInPolyTime (fun a ↦ num (x a)) enc encUnary :=
  hx.ite (.const 1) (.const 0)

private theorem bit_time (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a ↦ bit (n a)) enc encBool :=
  hn.decide_eq' (.const 1)

private theorem up_time : ComputableInPolyTime up encUnary encUnary :=
  unary_div' (unary_sub' id' (.const 1)) (.const 4)

private theorem head_time : ComputableInPolyTime head encUnary pairEncoding := by
  have d := unary_mod' (unary_sub' (id' (encIn := encUnary)) (.const 1)) (.const 4)
  exact (bit_time (unary_div' d (.const 2))).prod (bit_time (unary_mod' d (.const 2)))

private theorem up_le (n i : ℕ) : up^[i] n ≤ n := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans ih)

theorem unrank_time (hh : ComputableInPolyTime h enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a ↦ unrank (h a) (n a)) enc pathEncoding := by
  have j := ComputableInPolyTime.snd encUnary encUnary
  have start := ComputableInPolyTime.fst encUnary encUnary
  have jump := ComputableInPolyTime.iterate j start up_time start.polyBounded
    (fun x i _ ↦ by rw [encUnary_apply,List.length_replicate]; exact up_le _ _)
  have chain := mapWith jump hn (unary_range' hh)
  have valid := unary_lt' (.const 0) (id' (encIn := encUnary))
  exact (ComputableInPolyTime.map head_time).comp
    ((ComputableInPolyTime.filter valid).comp chain)

theorem rankCapped_time (hn : ComputableInPolyTime n enc encUnary)
    (hp : ComputableInPolyTime p enc pathEncoding) :
    ComputableInPolyTime (fun a ↦ rankCapped (n a) (p a)) enc encUnary := by
  have first := ComputableInPolyTime.fst (encProd encUnary encUnary) pairEncoding
  have second := ComputableInPolyTime.snd (encProd encUnary encUnary) pairEncoding
  have val := unary_add' (unary_mul' (num_time second.fst') (.const 2)) (num_time second.snd')
  have step := unary_min' first.fst'
    (unary_add' (unary_add' (unary_mul' first.snd' (.const 4)) val) (.const 1))
  refine foldlWith_of_bounded_growth (step := capped) hn ((listReverse pairEncoding).comp hp)
    (.const 0) step hn.polyBounded ?_
  intro a state v _
  simp only [encUnary_apply,List.length_replicate,capped]
  exact (min_le_left _ _).trans (Nat.le_add_left _ _)

end PathTime

abbrev Raw := (ℕ × Bool) × (Path × Bool) × (ℕ × Bool) × ℕ × ℕ

def rawEncoding :=
  encProd (encProd encUnary encBool) (encProd (encProd pathEncoding encBool)
    (encProd (encProd encUnary encBool) (encProd encUnary encUnary)))

variable {Q B R H : ℕ}

def fields (row : Fin Q) (world : Bool) (a : Address B R H) : Raw :=
  ((row.val,world),(a.path,a.side),match a.target with
    | .personal b q i => ((b.val,false),q.val,i.val)
    | .internal b j i => ((b.val,true),j.val,i.val))

def pack (Q B R cap : ℕ) (x : Raw) : ℕ :=
  let row := rankCapped cap x.2.1.1 * Q + x.1.1
  let side := (row*2 + num x.1.2)*2 + num x.2.1.2
  let mid := if x.2.2.1.2 then B + x.2.2.2.1 else x.2.2.2.1
  ((side * B + x.2.2.1.1) * (B+R) + mid) * R + x.2.2.2.2

def decode (Q B R H n : ℕ) : Raw :=
  let mid := (n/R) % (B+R)
  let left := (n/R) / (B+R)
  let side := left / B
  let world := side / 2
  let row := world / 2
  ((row%Q,bit (world%2)),(unrank H (row/Q),bit (side%2)),
    (left%B,decide (B ≤ mid)),(if B ≤ mid then mid-B else mid), n%R)

def count (Q B R H : ℕ) := tasks H * Q * 2 * 2 * B * (B+R) * R

theorem count_eq (Q B R H : ℕ) :
    count Q B R H = 2 * Q * TaskBound.loss B R H := by
  unfold count TaskBound.loss
  ring

theorem pack_lt (row : Fin Q) (world : Bool) (a : Address B R H) :
    pack Q B R (tasks H) (fields row world a) < count Q B R H := by
  rcases a with ⟨p,h,s,t⟩
  have top := push_lt (push_lt (push_lt (rank_lt h) row.isLt) (num_lt world)) (num_lt s)
  cases t with
  | personal b q i =>
    have mid := q.isLt.trans_le (Nat.le_add_right B R)
    simpa only [pack,fields,rankCapped_eq (rank_lt h),count,Bool.false_eq_true,↓reduceIte]
      using push_lt (push_lt (push_lt top b.isLt) mid) i.isLt
  | internal b j i =>
    have mid := Nat.add_lt_add_left j.isLt B
    simpa only [pack,fields,rankCapped_eq (rank_lt h),count,↓reduceIte]
      using push_lt (push_lt (push_lt top b.isLt) mid) i.isLt

def index (row : Fin Q) (world : Bool) (a : Address B R H) : Fin (count Q B R H) :=
  ⟨pack Q B R (tasks H) (fields row world a),pack_lt row world a⟩

theorem decode_index (row : Fin Q) (world : Bool) (a : Address B R H) :
    decode Q B R H (index row world a).val = fields row world a := by
  rcases a with ⟨p,h,s,t⟩
  cases t with
  | personal b q i =>
    have mid := q.isLt.trans_le (Nat.le_add_right B R)
    simp only [decode,index,pack,fields,rankCapped_eq (rank_lt h),div_digit i.isLt,
      Nat.mul_add_mod_of_lt i.isLt,div_digit mid,Nat.mul_add_mod_of_lt mid,div_digit b.isLt,
      Nat.mul_add_mod_of_lt b.isLt,div_digit (num_lt s),Nat.mul_add_mod_of_lt (num_lt s),
      div_digit (num_lt world),Nat.mul_add_mod_of_lt (num_lt world),div_digit row.isLt,
      Nat.mul_add_mod_of_lt row.isLt,bit_num,unrank_rank h,not_le.mpr q.isLt,
      decide_false,Bool.false_eq_true,↓reduceIte]
  | internal b j i =>
    have mid := Nat.add_lt_add_left j.isLt B
    simp only [decode,index,pack,fields,rankCapped_eq (rank_lt h),div_digit i.isLt,
      Nat.mul_add_mod_of_lt i.isLt,div_digit mid,Nat.mul_add_mod_of_lt mid,div_digit b.isLt,
      Nat.mul_add_mod_of_lt b.isLt,div_digit (num_lt s),Nat.mul_add_mod_of_lt (num_lt s),
      div_digit (num_lt world),Nat.mul_add_mod_of_lt (num_lt world),div_digit row.isLt,
      Nat.mul_add_mod_of_lt row.isLt,bit_num,unrank_rank h,Nat.le_add_right,
      Nat.add_sub_cancel_left,decide_true,↓reduceIte]

section Timing
variable {A : Type} {enc : A ↪ List Bool} {q b r h t n : A → ℕ} {x : A → Raw}

theorem decode_time (hq : ComputableInPolyTime q enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a ↦ decode (q a) (b a) (r a) (h a) (n a)) enc rawEncoding := by
  have strip := unary_div' hn hr
  have mid := unary_mod' strip (unary_add' hb hr)
  have left := unary_div' strip (unary_add' hb hr)
  have side := unary_div' left hb
  have world := unary_div' side (.const 2)
  have row := unary_div' world (.const 2)
  have addr := (unary_mod' row hq).prod (bit_time (unary_mod' world (.const 2)))
  have route := (unrank_time hh (unary_div' row hq)).prod (bit_time (unary_mod' side (.const 2)))
  have tag := unary_le' hb mid
  have tail := (tag.ite_decide (unary_sub' mid hb) mid).prod (unary_mod' hn hr)
  exact addr.prod (route.prod (((unary_mod' left hb).prod tag).prod tail))

theorem pack_time (hq : ComputableInPolyTime q enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) (hx : ComputableInPolyTime x enc rawEncoding) :
    ComputableInPolyTime (fun a ↦ pack (q a) (b a) (r a) (t a) (x a)) enc encUnary := by
  have route := hx.snd'.fst'
  have row := unary_add' (unary_mul' (rankCapped_time ht route.fst') hq) hx.fst'.fst'
  have world := unary_add' (unary_mul' row (.const 2)) (num_time hx.fst'.snd')
  have side := unary_add' (unary_mul' world (.const 2)) (num_time route.snd')
  have tail := hx.snd'.snd'
  have k := tail.snd'.fst'
  have mid := tail.fst'.snd'.ite (unary_add' hb k) k
  have left := unary_add' (unary_mul' side hb) tail.fst'.fst'
  exact unary_add' (unary_mul' (unary_add' (unary_mul' left (unary_add' hb hr)) mid) hr)
    tail.snd'.snd'

end Timing

section Parameters
open D1Bounds (Fast)
open UniformChoice (Params paramEncoding)
variable {q m r : ℕ → ℕ}

def depth (m : ℕ → ℕ) (z : ℕ) := Nat.clog 2 (D1Bounds.M m z) + 1

def size (q m r : ℕ → ℕ) (z : ℕ) :=
  count (D1Bounds.Q q z) (D1Bounds.B q m z) (r z) (depth m z)

theorem depth_time (hm : Fast m) : Fast (depth m) :=
  unary_add' ((unary_clog_const 2).comp (D1Bounds.M_time hm)) (.const 1)

theorem pathCount_time (hm : Fast m) : Fast (fun z ↦ tasks (depth m z)) := by
  have eq (z : ℕ) : tasks (depth m z) = D1Bounds.tasks m 0 z := by
    rw [tasks_eq,depth,Nat.add_comm]
    rfl
  simp_rw [eq]
  exact D1Bounds.tasks_time hm 0

theorem size_time (hq : Fast q) (hm : Fast m) (hr : Fast r) : Fast (size q m r) := by
  have b := D1Bounds.B_time hq hm
  have start := unary_mul' (pathCount_time hm) (D1Bounds.Q_time hq)
  have sides := unary_mul' (unary_mul' start (.const 2)) (.const 2)
  exact unary_mul' (unary_mul' (unary_mul' sides b) (unary_add' b hr)) hr

theorem size_poly (hq : Fast q) (hm : Fast m) (hr : Fast r) :
    Proofs.BeeKEM.PolyBound (size q m r) :=
  Proofs.BeeKEM.Security.PPT.Frontier.bounded (size_time hq hm hr)

def project (q m r : ℕ → ℕ) (v : Params) : Raw :=
  let z := v.1.1
  decode (D1Bounds.Q q z) (D1Bounds.B q m z) (r z) (depth m z) v.2.1.1

theorem project_time (hq : Fast q) (hm : Fast m) (hr : Fast r) :
    ComputableInPolyTime (project q m r) paramEncoding rawEncoding := by
  have input := ComputableInPolyTime.id' (encIn := paramEncoding)
  have z := input.fst'.fst'
  exact decode_time ((D1Bounds.Q_time hq).comp z) ((D1Bounds.B_time hq hm).comp z)
    (hr.comp z) ((depth_time hm).comp z) input.snd'.fst'.fst'

theorem project_index (q m r : ℕ → ℕ) (z k : ℕ) (row : Fin (D1Bounds.Q q z)) (world : Bool)
    (a : Address (D1Bounds.B q m z) (r z) (depth m z)) (e : ℕ) (b : Bool) :
    project q m r ((z,k),((index row world a).val,e),b) = fields row world a :=
  decode_index row world a

def number (q m r : ℕ → ℕ) (v : ℕ × Raw) :=
  pack (D1Bounds.Q q v.1) (D1Bounds.B q m v.1) (r v.1) (tasks (depth m v.1)) v.2

theorem number_time (hq : Fast q) (hm : Fast m) (hr : Fast r) :
    ComputableInPolyTime (number q m r) (encProd encUnary rawEncoding) encUnary := by
  have z := ComputableInPolyTime.fst encUnary rawEncoding
  exact pack_time ((D1Bounds.Q_time hq).comp z) ((D1Bounds.B_time hq hm).comp z) (hr.comp z)
    ((pathCount_time hm).comp z) (ComputableInPolyTime.snd encUnary rawEncoding)

theorem number_fields (q m r : ℕ → ℕ) (z : ℕ) (row : Fin (D1Bounds.Q q z)) (world : Bool)
    (a : Address (D1Bounds.B q m z) (r z) (depth m z)) :
    number q m r (z,fields row world a) = (index row world a).val := rfl

end Parameters

private theorem pop {N v n : ℕ} (h : n < N*v) :
    ∃ j, j < N ∧ ∃ a : Fin v, n = j*v + a.val := by
  have pos : 0 < v := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
  exact ⟨n/v,(Nat.div_lt_iff_lt_mul pos).mpr h,⟨n%v,Nat.mod_lt n pos⟩,
    (Nat.div_add_mod' n v).symm⟩

private theorem num_bit {n : ℕ} (h : n < 2) : num (bit n) = n := by
  interval_cases n <;> decide

private theorem digit_decode {n : ℕ} (h : n < 4) : digit (bit (n/2),bit (n%2)) = n := by
  interval_cases n <;> decide

theorem rank_surjective {h n : ℕ} (hn : n < tasks h) :
    ∃ p : Path, p.length < h ∧ rank p = n := by
  induction h generalizing n with
  | zero => simp [tasks] at hn
  | succ h ih =>
    rw [tasks] at hn
    cases n with
    | zero => exact ⟨[],Nat.succ_pos _,rfl⟩
    | succ n =>
      have lt : n < tasks h * 4 := by omega
      obtain ⟨j,hj,d,rfl⟩ := pop lt
      obtain ⟨p,hp,rfl⟩ := ih hj
      refine ⟨(bit (d.val/2),bit (d.val%2)) :: p, Nat.succ_lt_succ hp, ?_⟩
      rw [rank,digit_decode d.isLt]

theorem index_surjective (x : Fin (count Q B R H)) :
    ∃ row : Fin Q, ∃ world : Bool, ∃ a : Address B R H, index row world a = x := by
  rcases x with ⟨n,h⟩
  unfold count at h
  obtain ⟨n₁,h₁,i,rfl⟩ := pop h
  obtain ⟨n₂,h₂,u,rfl⟩ := pop h₁
  obtain ⟨n₃,h₃,b,rfl⟩ := pop h₂
  obtain ⟨n₄,h₄,s,rfl⟩ := pop h₃
  obtain ⟨n₅,h₅,d,rfl⟩ := pop h₄
  obtain ⟨n₆,h₆,row,rfl⟩ := pop h₅
  obtain ⟨p,hp,rfl⟩ := rank_surjective h₆
  by_cases lt : u.val < B
  · refine ⟨row, bit d, ⟨p,hp,bit s,.personal b ⟨u.val,lt⟩ i⟩, Fin.ext ?_⟩
    simp [index,pack,fields,rankCapped_eq (rank_lt hp),num_bit d.isLt,num_bit s.isLt]
  · have mid : u.val - B < R := by omega
    refine ⟨row, bit d, ⟨p,hp,bit s,.internal b ⟨u.val-B,mid⟩ i⟩, Fin.ext ?_⟩
    simp [index,pack,fields,rankCapped_eq (rank_lt hp),num_bit d.isLt,num_bit s.isLt,
      Nat.add_sub_of_le (not_lt.mp lt)]

theorem pack_decode (x : Fin (count Q B R H)) :
    pack Q B R (tasks H) (decode Q B R H x.val) = x.val := by
  obtain ⟨row,world,a,rfl⟩ := index_surjective x
  rw [decode_index]
  rfl

theorem size_eq (q m r : ℕ → ℕ) (z : ℕ) :
    size q m r z =
      2 * D1Bounds.Q q z * TaskBound.loss (D1Bounds.B q m z) (r z) (depth m z) :=
  count_eq _ _ _ _

theorem number_project (q m r : ℕ → ℕ) (z k : ℕ) (i : Fin (size q m r z)) (e : ℕ) (b : Bool) :
    number q m r (z,project q m r ((z,k),(i.val,e),b)) = i.val :=
  pack_decode (Q := D1Bounds.Q q z) (B := D1Bounds.B q m z) (R := r z) (H := depth m z) i

theorem index_eq_iff {row row' : Fin Q} {w w' : Bool} {a a' : Address B R H} :
    index row w a = index row' w' a' ↔ row = row' ∧ w = w' ∧ a = a' := by
  constructor
  · intro h
    have same : fields row w a = fields row' w' a' := by
      rw [← decode_index,← decode_index,h]
    rcases a with ⟨p,hp,s,t⟩
    rcases a' with ⟨p',hp',s',t'⟩
    cases t <;> cases t' <;> simp [fields,Fin.val_inj] at same ⊢ <;> tauto
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

end BeeKEMVariants.Dynamic.D1Index
