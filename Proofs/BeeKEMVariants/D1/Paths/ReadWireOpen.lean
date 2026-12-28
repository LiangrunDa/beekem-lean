module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireStep

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} {e : ℕ → Fin Q}

def sideBox (pkt : Option (Controller.Packet Word Word)) (side : Bool) :=
  pkt.bind fun p ↦ p.boxes side

def direct (db : Arrays Q M Word Word) (i : ℕ) : Source (Symbol Q M) where
  parent a b := match a with
    | .inl _ => none
    | .inr addr => sideBox (db.cache.node addr) b
  last _ := sideBox (db.cache.top i) false

def inspect {β : Type} (dev : Device Q M Word β Word)
    (C : Local) (z : ℕ) (encode : β → Word)
    (nm : Label M) (k : ℕ) : Option Meter :=
  match dev.names.find nm with
  | none => some (.skip 1)
  | some id =>
    match dev.records.entry id with
    | none => some (.skip 2)
    | some cell => measure dev.privateKeys (min k Q) encode C z
        (direct dev.records.packets id.val) cell

def process {β : Type} (s : Station Q M Word β Word)
    (x : Fin M) (msg : Named M Word Word)
    (C : Local) (z : ℕ) (encode : β → Word) (k : ℕ) :=
  (s.receive x msg).map fun next ↦
    (next,inspect next.device C z encode msg.label k)

variable (W : Wire P) (z : ℕ)

theorem side_eq (xs : Array (Option (Recover.Output P bits z))) (i : ℕ) (side : Bool) :
    sideBox (get (xs.map (Option.map (render (W.pk z) List.ofFn))) i) side =
      D1Traverse.readBox W z (get xs i) side := by
  rw [get_map]
  cases get xs i with
  | none => rfl
  | some packet =>
    dsimp only [sideBox,Option.map_some,Option.bind_some,render,D1Traverse.readBox]
    cases packet.boxes side <;> rfl

theorem direct_eq (db : Arrays Q M (P z).PK (Bits (bits z))) (i : ℕ) :
    direct (project (W.pk z) List.ofFn db) i =
      D1Traverse.source W z db.cache i := by
  unfold direct D1Traverse.source
  congr 1
  · funext a side
    cases a with
    | inl _ => rfl
    | inr addr => exact side_eq W z db.nodes addr.val side
  funext _
  exact side_eq W z db.tops i false

theorem inspect_eq (dev : Device Q M (P z).PK (P z).SK (Bits (bits z)))
    (C : Local) (encode : (P z).SK → Word) (nm : Label M) (k : ℕ) :
    inspect (deviceView (W.pk z) List.ofFn dev) C z encode nm k =
      dev.inspect (z := z) W C encode nm k := by
  dsimp only [inspect,Device.inspect,deviceView,archive,Site.entry]
  cases dev.names.find nm with
  | none => rfl
  | some id =>
    dsimp only
    cases get dev.records.entries id.val with
    | none => rfl
    | some cell => dsimp only; rw [direct_eq]

theorem process_eq (s : Station Q M (P z).PK (P z).SK (Bits (bits z))) (x : Fin M)
    (msg : Named M (P z).PK (Bits (bits z))) (C : Local) (encode : (P z).SK → Word) (k : ℕ) :
    process (station (W.pk z) List.ofFn s) x (shown (W.pk z) List.ofFn msg) C z encode k =
      (s.process (z := z) x msg W C encode k).map
        (fun v ↦ (station (W.pk z) List.ofFn v.1,v.2)) := by
  rw [process,Station.process,station_eq]
  cases s.receive x msg with
  | none => rfl
  | some next =>
    simp only [Option.map_some,station,shown,inspect_eq]

end BeeKEMVariants.Dynamic.D1ReadWire
