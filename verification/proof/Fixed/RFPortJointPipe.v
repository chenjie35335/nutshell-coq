From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 MemoryQueueOccupancyCone RFPortJointPipeCone.
Module RFJointPipe.
Import CheckerRows.CheckerRows MemoryQueueOccupancyCone.MemoryQueueOccupancyCone RFJointPipeCone.
Definition links read :=
 chain S.table S.base regs 1 (accept read) (capacity read) [::if read then 91349 else 91433] &&
 chain S.table S.base regs 1 (offer read) (present read) [::if read then 91350 else 91434].
Lemma paths read: links read.
Proof. destruct read; vm_compute; reflexivity. Qed.
Lemma types read:
 check_wire S.table S.base (full read) 1 /\ check_wire S.table S.base (valid read) 1 /\
 check_wire S.table S.base (ready read) 1 /\ check_wire S.table S.base (accept read) 1 /\
 check_wire S.table S.base (offer read) 1.
Proof. destruct read;vm_compute; repeat split;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending S.table S.base TE.vtyp.
(* The controls are the actual enq.valid and deq.ready inputs. In
   particular simultaneous replacement is admitted only when full.
   Empty flow-through neither writes nor pops the single RAM cell. *)
Theorem pulses {choices phase states state te}
 (snap:S.snapshot choices phase states state te) read filled v r :
 let s:=C.current_values state in
 Store.acc (full read) s=[::filled] ->
 Store.acc (valid read) s=[::v] ->
 Store.acc (ready read) s=[::r] ->
 Store.acc (push read) s=[::captured filled v r] /\
 Store.acc (pop read) s=[::drained filled r].
Proof.
 cbn zeta. move=> Full Valid Ready.
 have [A [B [D [E G]]]]:=types read.
 have Front:V.frontier_facts te (C.current_values state) (RFJointPipeCone.frontier read true filled v r).
 { constructor;first exact (conj (wire snap _ _ A) Full).
   constructor;first exact (conj (wire snap _ _ B) Valid).
   constructor;first exact (conj (wire snap _ _ D) Ready).
   constructor. }
 have H:=RFJointPipeCone.control_value _ _ _ _ _ read true filled v r _ _ _ Front
   (RFJointPipeCone.actual_equations snap read true) (or_introl Logic.eq_refl).
 have J:=RFJointPipeCone.control_value _ _ _ _ _ read true filled v r _ _ _ Front
   (RFJointPipeCone.actual_equations snap read true) (or_intror (or_introl Logic.eq_refl)).
 have /andP [P Q]:=paths read.
 have Back:V.frontier_facts te (C.current_values state) (RFJointPipeCone.frontier read false filled v r).
 { constructor;first exact (conj (wire snap _ _ A) Full).
   constructor;first exact (conj (wire snap _ _ B) Valid).
   constructor;first exact (conj (wire snap _ _ D) Ready).
   constructor.
   - split;first exact (wire snap _ _ E).
     by rewrite (path_value snap _ _ _ _ P) (proj2 H).
   constructor;last constructor.
   split;first exact (wire snap _ _ G).
   by rewrite (path_value snap _ _ _ _ Q) (proj2 J). }
 have Values:=RFJointPipeCone.actual_equations snap read false.
 split.
 - exact (proj2 (RFJointPipeCone.control_value _ _ _ _ _ read false filled v r _ _ _ Back Values (or_introl Logic.eq_refl))).
 - exact (proj2 (RFJointPipeCone.control_value _ _ _ _ _ read false filled v r _ _ _ Back Values (or_intror (or_introl Logic.eq_refl)))).
Qed.
Print Assumptions pulses.
End RFJointPipe.
