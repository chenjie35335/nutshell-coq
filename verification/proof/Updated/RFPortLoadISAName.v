From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From nbits Require Import NBits.
From NutUpdated Require Import RFPortLoadReference RFPortLoadHistoryPattern.
Module RFLoadISAName.
Import ReferenceLoads.
(* The argument is an architectural instruction name. The result is
   the row key of the existing, immutable ReferenceLoads table. *)
Definition correct_reference_op : operation -> operation := RFLoadPattern.architecture.
Lemma inverse op : RFLoadPattern.architecture (correct_reference_op op)=op.
Proof. by destruct op. Qed.
Definition matches op row out addr opcode :=
 let key := correct_reference_op op in
 row_index key = row /\ output key = out /\ address key = addr /\
 RFLoadPattern.mask_for key = from_nat 64 (14*4096+3) /\ RFLoadPattern.code key = from_nat 64 opcode.
Theorem compressed :
 matches CLD 22 53057%num 53075%num (6*4096) /\
 matches CLDSP 23 53731%num 53748%num (6*4096+2) /\
 matches CLW 41 56794%num 56832%num (4*4096) /\
 matches CLWSP 42 57485%num 57504%num (4*4096+2).
Proof. repeat split;reflexivity. Qed.
Print Assumptions compressed.
End RFLoadISAName.
