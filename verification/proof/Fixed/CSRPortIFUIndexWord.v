From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits RFPortJointLaunch.
From NutFixed Require Import RFPortJointClockPins RFPortJointEntry RFPortJointClockEX RFPortJointBits RFPortJointLaunch.
From NutFixed Require Import CSRPortIFUIndexWidth CSRPortIFUPacket CSRPortPCFIFO TLBExecution ActualEdgeSnapshot.
Module CSRPortIFUIndexWord.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates ActualFlatEdgeView ActualRegisterLane
 CSRPortIFUPacket.CSRPortIFUPacket.
Lemma t82681:check_wire S.table S.base 82681%num 64.
Proof. vm_compute;reflexivity. Qed.
Definition positions:=[::9980].
Definition ss:=[::lo_module_0_stmt_9980].
Lemma outside:~~ KeyTrie.seen 82681%num regs.
Proof. vm_compute;reflexivity. Qed.
Lemma locations : CheckerWiring.select positions = ss.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st ss -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Edge.
Context {choices phase states input state} (v:edge_view choices phase states input state).
Local Notation s:=(C.current_values (view_state v)).
Local Notation te:=(view_types v).
Local Notation snap:=(ActualEdgeSnapshot.ActualEdgeSnapshot.snap v).
Theorem word:extract 1 0 (C.fit (Fuint 64) (Store.acc 82681%num s))=extract 1 0 (Store.acc 86768%num s).
Proof.
 have [z [E Save]]:=S.connections snap _ _ (connection_pending _ _ (member lo_module_0_stmt_9980 ltac:(by left)) outside).
 change (Some (LoFirrtl.eunop_op (Upad 64) (TE.vtyp 86768%num te) (Store.acc 86768%num s))=Some z) in E.
 have T:=CSRPortIFUIndexWidth.CSRPortIFUIndexWidth.widths snap 86768%num 32 ltac:(vm_compute;reflexivity).
 rewrite T in E.
 rewrite Save (wire snap _ _ t82681) -(Some_inj E) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 rewrite -!(@low_as_extract 2 _ (erefl true)) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (Logic.eq_refl true:2<=64)).
 change (low 2 (if 64 < size (Store.acc 86768%num s) then Store.acc 86768%num s else zext 32 (Store.acc 86768%num s))=low 2 (Store.acc 86768%num s)).
 case:(64 < size (Store.acc 86768%num s));first reflexivity. exact (low_zext_any _ _ _).
Qed.
End Edge.
Print Assumptions word.
End CSRPortIFUIndexWord.
