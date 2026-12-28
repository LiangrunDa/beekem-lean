module

public import Proofs.BeeKEM.Security.CommonPackRotationSafety
public import Proofs.BeeKEM.Security.PhaseRenewRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation

open Cost (Tick)
open Live.Growing

variable {U : Type} {m q : Nat}

def carry (b : Bool) : Query U → Bool
  | .update .. => false
  | .compromise .. => true
  | _ => b

def scan (b : Bool) : List (Query U) → Tick Bool
  | [] => ⟨b,1⟩
  | [_] => ⟨b,2⟩
  | z :: w :: tail =>
    let rest := scan (carry b z) (w :: tail)
    ⟨rest.value,4 + rest.steps⟩

theorem scan_prefix (b : Bool) (pre : List (Query U)) (z : Query U) :
    (scan b (pre ++ [z])).value = pre.foldl carry b := by
  induction pre generalizing b with
  | nil => rfl
  | cons r rs ih =>
    have eq := ih (carry b r)
    cases rs <;> exact eq

theorem scan_time (b : Bool) (qs : List (Query U)) :
    (scan b qs).steps ≤ 4*qs.length+2 := by
  induction qs generalizing b with
  | nil => exact Nat.le_succ _
  | cons r rs ih =>
    cases rs with
    | nil => simp [scan]
    | cons s rs =>
      have le := ih (carry b r)
      rw [scan,List.length_cons]
      dsimp only
      omega

def index (b : Bool) : Fin 2 := if b then 1 else 0

def feature (m q : Nat) : Feature m q 2 where
  get _ qs := index (scan true qs).value

def reader (m q : Nat) : Feature.Program (feature m q) where
  run _ qs := let a := scan true qs; ⟨index a.value,a.steps + 2⟩
  value _ _ := rfl

def price (q : Nat) := 4*(q+1)+4

theorem cheap (m q : Nat) : (reader m q).Within (price q) := by
  intro s qs le _
  have := scan_time true qs
  simp only [reader,price]
  omega

theorem price_poly {q : Nat → Nat} (pq : PolyBound q) : PolyBound (fun z ↦ price (q z)) :=
  ((PolyBound.const 4).mul (pq.add (PolyBound.const 1))).add (PolyBound.const 4)

def flag (s : Slot q) (qs : List (Query (User m))) := ((feature m q).get s qs == 1)

theorem flag_last (s : Slot q) (pre : List (Query (User m))) (z : Query (User m)) :
    flag s (pre ++ [z]) = pre.foldl carry true := by
  rw [flag,feature]
  dsimp only
  rw [scan_prefix]
  cases pre.foldl carry true <;> rfl

theorem deliveries_keep (u : U) (c : Nat) (us : List U) (b : Bool) :
    (deliveries u c us).foldl carry b = b := by
  induction us with
  | nil => rfl
  | cons x xs ih => exact ih

theorem start_flag (a : U) (xs : List U) : (invitations a xs).foldl carry true = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [invitations,List.foldl_append,ih,addedLog,List.foldl_cons,deliveries_keep]
    rfl

variable [DecidableEq U]

theorem after_log (b : Bool) (r : Row U) (us : List U) (c : U → Nat) (e : Nat) :
    (r.log us c e).foldl carry b = false := by
  cases h : r.asked <;> cases j : r.leaked <;>
    simp [Row.log,h,j,receipt,carry,deliveries_keep]

theorem from_row {s : Slot q} {r : Row (User m)} {us : List (User m)}
    {c : User m → Nat} {pre after : List (Query (User m))}
    (serial : Serial 1 (pre ++ (r.log us c (s.val+1) ++ after)))
    (openFirst : r.kind = .opening ↔ pre.foldl carry true = true) :
    flag s (throughRow s (pre ++ (r.log us c (s.val+1) ++ after))) = r.asked := by
  let early := if r.leaked then [Query.compromise r.author (past (s.val+1))] else []
  let late := if r.asked then [Query.challenge r.author (c r.author+1) (s.val+1)] else []
  let ending := late ++ deliveries r.author (c r.author+1) (us.erase r.author) ++ after
  have split : pre ++ (r.log us c (s.val+1) ++ after) =
      (pre ++ early) ++ .update r.author (s.val+1) :: ending := by
    cases h : r.asked <;> simp [Row.log,early,late,ending,h,receipt]
  rw [split] at serial ⊢
  have mem := List.mem_append_right (pre ++ early) (List.mem_cons_self
    (a := Query.update r.author (s.val+1)) (l := ending))
  rw [serial.through_eq mem rfl,Phase.Renew.before_of_split serial,flag_last,List.foldl_append]
  cases d : r.kind <;> cases v : pre.foldl carry true <;>
    simp [early,Row.leaked,Row.asked,carry,d,v] at openFirst ⊢

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation
