From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister ActualEdgeSnapshot.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CheckerRows CheckerSnapshot CheckerWiring ForwardNodes
 RFPortJointDivTypes RFPortJointDivCounter RFPortJointDivTerminal.
From NutFixed Require Import RFPortSignedLaunch RFPortJointDivLedger RFPortJointDivCount.
Module RFJointDivSkipMux.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane ForwardNodes.
Lemma node:check_node dictionary lo_module_0_stmt_18999.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Theorem actual {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) shift:
 let s:=lane_store view in
 RFJointDivLedger.amount s shift ->
 RFJointDivCount.count shift=
 if Store.acc 79603%num s==zeros 64 then 0%Z else to_Zpos (low 6 (Store.acc 79766%num s)).
Proof.
 move=> s Eq.
 have Snap:=ActualEdgeSnapshot.snap view.
 have [_ Y]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _
   (S.nodes Snap _ _ (find_member _ node)) Logic.eq_refl.
 have M:=MDUDividerSignedQuotientReceipt.divisor_zero_bit view.
 have U:=RFJointDivTypes.typed Snap 79766%num (Fuint 7) ltac:(unfold RFJointDivTypes.targets;cbn[List.In];tauto).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Y. cbn [LoFirrtl.type_of_fexpr] in Y.
 unfold RFJointDivLedger.amount in Eq. unfold s,lane_store in M,U,Eq |- *.
 rewrite U M in Y.
 rewrite /RFJointDivCount.count /RFJointDivCount.total Eq -to_Zpos_nat Y.
 case:(Store.acc 79603%num _ == zeros 64);first reflexivity.
 change (to_Zpos (low 6 (C.fit (Fuint 7) (zext 0 (Store.acc 79766%num (C.current_values (view_state view))))))=
         to_Zpos (low 6 (Store.acc 79766%num (C.current_values (view_state view))))).
 have B:6<=7 by reflexivity. by rewrite zext0 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ B).
Qed.
Print Assumptions actual.
End RFJointDivSkipMux.
