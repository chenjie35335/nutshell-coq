From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointBits RFPortJointFlushLine CSRPortFrontendRoute CSRPortPCFlush.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUTagTypes CSRPortIFUCacheTypes IBF91Cone CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortIFUReadyTypes.
From NutFixed Require Import CSRPortIFUControlTypes CSRPortIFUControl CSRPortPCFIFO CSRPortIFUPCCell CSRPortIFULine.
Module CSRPortIFUCursor.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m87050:check_node dictionary lo_module_0_stmt_9493.
Proof. vm_compute;reflexivity. Qed.
Lemma m87044:check_node dictionary lo_module_0_stmt_9485.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Import CSRPortIFUPCCell.CSRPortIFUPCCell CSRPortPCFIFO.CSRPortPCFIFO CSRPortIFUControl.CSRPortIFUControl.
Definition fit x:=C.fit (Fuint 39) x.
Definition boot:=zeros 31 ++ [::true] ++ zeros 7.
Definition current x:=fit (Store.acc 87051%num x).
Definition predicted x:=fit (Store.acc 87044%num x).
Definition onward x:=if cold x then boot else if clear x then fit (Store.acc 8561%num x)
 else if issued x then predicted x else current x.
Lemma p81809:chain S.table S.base regs 1 81809%num 2%num [::15826;102309].
Proof. vm_compute;reflexivity. Qed.
Lemma p81801:chain S.table S.base regs 39 81801%num 8561%num [::15833;102317;93907].
Proof. vm_compute;reflexivity. Qed.
Lemma choice te s c l r: TE.vtyp l te=Fuint 39 ->TE.vtyp r te=Fuint 39 ->
 C.value (@Emux VarOrder.T c (@Eref VarOrder.T l) (@Eref VarOrder.T r)) s te=
 if is_zero (C.value c s te) then Store.acc r s else Store.acc l s.
Proof.
 move=> L0 R0. rewrite value_mux !value_ref. cbn [L.type_of_fexpr].
 rewrite L0 R0. change ((if ~~is_zero (C.value c s te) then zext 0 (Store.acc l s) else zext 0 (Store.acc r s))=
 if is_zero (C.value c s te) then Store.acc r s else Store.acc l s).
 rewrite !zext0. by case:(is_zero _).
Qed.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUControlTypes.CSRPortIFUControlTypes.widths snap).
Lemma record:CSRPortIFULine.CSRPortIFULine.line x=(current x,predicted x).
Proof. by rewrite /CSRPortIFULine.CSRPortIFULine.line /current /predicted /fit !fit_uint_low !(@low_as_extract 39 _ Logic.eq_refl). Qed.
Lemma redirect:clear x=true ->predicted x=fit (Store.acc 8561%num x).
Proof.
 have [_ V87044]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87044)) Logic.eq_refl.
 have L0:=wt 81801%num 39 ltac:(vm_compute;reflexivity).
 have R0:=wt 87105%num 39 ltac:(vm_compute;reflexivity).
 rewrite (choice _ _ _ _ _ L0 R0) value_ref in V87044.
 cbn [L.type_of_fexpr] in V87044. rewrite L0 R0 maxnn in V87044.
 have Select:=redirected v. unfold lane_store in Select. rewrite Select in V87044.
 unfold predicted,fit,lane_store.
 move=> Hit. rewrite Hit in V87044.
 by rewrite V87044 (path_value snap _ _ _ _ p81801) !fitted_twice.
Qed.
Lemma next_pc:Store.acc 2%num x=[::cold x] ->
 Store.acc 87051%num (C.next_registers (view_state v))=onward x.
Proof.
 move=> Reset.
 have [_ V87050]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87050)) Logic.eq_refl.
 have L0:=wt 87044%num 39 ltac:(vm_compute;reflexivity).
 have R0:=wt 87051%num 39 ltac:(vm_compute;reflexivity).
 rewrite (choice _ _ _ _ _ L0 R0) value_ref in V87050.
 cbn [L.type_of_fexpr] in V87050. rewrite L0 R0 maxnn in V87050.
 have Select:=advance v. unfold lane_store in Select. rewrite Select in V87050.
 have Save:=next v Live. cbn [reg] in Save.
 rewrite /body value_mux !value_ref in Save. cbn [L.type_of_fexpr] in Save.
 rewrite (wt 87050%num 39 ltac:(vm_compute;reflexivity)) in Save.
 change (Store.acc 87051%num (C.next_registers (view_state v))=
   fit (if ~~is_zero (Store.acc 81809%num x) then zext 0 boot else zext 0 (Store.acc 87050%num x))) in Save.
 unfold lane_store in Save,Reset. rewrite (path_value snap _ _ _ _ p81809) Reset !zext0 V87050 in Save.
 rewrite Save /onward /current /predicted /fit /lane_store.
 case:(cold _);first reflexivity.
 case Sel:(clear _).
 - have Eq:=redirect Sel. unfold predicted,fit,lane_store in Eq. rewrite -Eq. by rewrite fitted_twice.
 - by case:(issued _);rewrite fitted_twice.
Qed.
End Edge.
Print Assumptions next_pc.
End CSRPortIFUCursor.
