From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutUpdated Require Import RFPortStorage.
From NutUpdated Require Import RFPortJoint.
From NutUpdated Require Import RFPortSelectionFacts.
Module RFRV64Disabled.
Definition body := @Eprim_binop VarOrder.T Band (@Eref VarOrder.T 75329%num)
 (@Econst VarOrder.T (Fuint 1) [::false]).
Lemma statement_at : nth (@Sskip VarOrder.T) lo_module_0_stmts 26845 = @Snode VarOrder.T 56254%num body.
Proof. vm_compute. reflexivity. Qed.
Lemma bound : 26845 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Definition input_body := match lo_module_0_stmt_26844 with
 | Snode _ rhs=>rhs | _=>@Econst VarOrder.T (Fuint 1) [::false] end.
Lemma input_at : nth (@Sskip VarOrder.T) lo_module_0_stmts 26844 = @Snode VarOrder.T 75329%num input_body.
Proof. vm_compute. reflexivity. Qed.
Lemma input_bound : 26844 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma flagged : all (fun row=>(row_data row==56267%num) ==> (56254%num \in row_flags row)) ReferenceLayout.writes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma zero_right bs : C.fit (Fuint 1) (andB bs [::false])=[::false].
Proof. case:bs=>[|b bs];first reflexivity. rewrite andB_cons andbF ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_cons low0. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env TE.vtyp S.table S.base.
Lemma disabled {choices phase previous inputs states}(v:edge_view choices phase previous inputs states) :
 Store.acc 56254%num(lane_store v)=[::false].
Proof.
 have Member:=nth_list_member _ (@Sskip VarOrder.T) lo_module_0_stmts 26845 bound.
 rewrite statement_at in Member.
 have Eq:=S.nodes (RFStorage.snapshot v) _ _ Member.
 have InputMember:=nth_list_member _ (@Sskip VarOrder.T) lo_module_0_stmts 26844 input_bound.
 rewrite input_at in InputMember.
 have InputEq:=S.nodes (RFStorage.snapshot v) _ _ InputMember.
 have [T _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ InputEq Logic.eq_refl.
 change (TE.vtyp 75329%num(view_types v)=Fuint 1) in T.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ Eq Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in Value. cbn [body LoFirrtl.type_of_fexpr] in Value.
 rewrite T !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref
   !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn [LoFirrtl.ebinop_op] in Value.
 rewrite ?maxnn ?subnn ?zext0 in Value.
 change (Store.acc 56254%num(lane_store v)=C.fit (Fuint 1)(andB (Store.acc 75329%num(lane_store v)) [::false])) in Value.
 by rewrite Value zero_right.
Qed.
Theorem not_selected {choices phase previous inputs states}(v:edge_view choices phase previous inputs states) e :
 RFLocalStep.selected e (lane_store v) <> Some 56267%num.
Proof.
 move=>Select.
 have [_ [earlier [row [later [Eq [_ [Active Id]]]]]]]:=RFSelectionFacts.selected_origin _ _ _ Select.
 have Member:List.In row ReferenceLayout.writes.
 { rewrite Eq. apply List.in_or_app. right. by left. }
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ flagged Member.
 rewrite Id eqxx implyTb in Check.
 have Flags:=proj1 (andP Active).
 have Hit:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Flags
   (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Check).
 by rewrite (disabled v) in Hit.
Qed.
Print Assumptions not_selected.
End RFRV64Disabled.
