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
From NutFixed Require Import CSRPortIFUIndexSource CSRPortIFUBranchIndex CSRPortPCFIFO TLBExecution ActualEdgeSnapshot.
Module CSRPortIFUIndexEmit.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates ActualFlatEdgeView ActualRegisterLane
 CSRPortIFUIndexSource.CSRPortIFUIndexSource.
Lemma t82687:check_wire S.table S.base 82687%num 4.
Proof. vm_compute;reflexivity. Qed.
Definition positions:=[::10014].
Definition ss:=[::lo_module_0_stmt_10014].
Lemma outside:~~ KeyTrie.seen 82687%num regs.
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
Theorem emit : CSRPortPCFIFO.CSRPortPCFIFO.clear s=false ->
 Store.acc 82687%num s=[::expect s;false;false;false].
Proof.
 move=> Clean. have [X [Y Z]]:=fields snap Clean.
 have Facts:V.frontier_facts te s (CSRPortIFUBranchIndex.CSRPortIFUBranchIndex.frontier (short s) (hit s 4) (hit s 2)).
 { constructor;first exact X. constructor;first exact Y. constructor;first exact Z. constructor. }
 have [T A]:=CSRPortIFUBranchIndex.CSRPortIFUBranchIndex.control_value v (short s) (hit s 4) (hit s 2)
    86764%num (Fuint 1) _ Facts (or_introl Logic.eq_refl).
 have [z [E Save]]:=S.connections snap _ _ (connection_pending _ _ (member lo_module_0_stmt_10014 ltac:(by left)) outside).
 change (Some (LoFirrtl.eunop_op (Upad 4) (TE.vtyp 86764%num te) (Store.acc 86764%num s))=Some z) in E.
 rewrite T A in E.
 by rewrite Save (wire snap _ _ t82687) -(Some_inj E) /expect;case:(if short s then hit s 2 else hit s 4).
Qed.
End Edge.
Print Assumptions emit.
End CSRPortIFUIndexEmit.
