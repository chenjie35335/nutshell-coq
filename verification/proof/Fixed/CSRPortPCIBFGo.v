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
From NutFixed Require Import CSRPortPCQueuePorts CSRPortPCFIFO.
From NutFixed Require Import IBF91Cone CSRPortPCIntake CSRPortPCIBFMode CSRPortPCIBFGoTypes
 CSRPortPCIBFPulse CSRPortPCIBFPorts CSRPortPCIBFCommands.
Module CSRPortPCIBFGo.
Import CSRRead ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIntake.CSRPortPCIntake CSRPortPCIBFMode.CSRPortPCIBFMode
 CSRPortPCIBFPulse.CSRPortPCIBFPulse.
Lemma g86828:check_node dictionary lo_module_0_stmt_9920.
Proof. vm_compute;reflexivity. Qed.
Lemma g86810:check_node dictionary lo_module_0_stmt_9929.
Proof. vm_compute;reflexivity. Qed.
Lemma g86788:check_node dictionary lo_module_0_stmt_9938.
Proof. vm_compute;reflexivity. Qed.
Lemma g86787:check_node dictionary lo_module_0_stmt_9959.
Proof. vm_compute;reflexivity. Qed.
Lemma g86769:check_node dictionary lo_module_0_stmt_9960.
Proof. vm_compute;reflexivity. Qed.

Definition here m:=match m with Idle|Extra=>true|_=>false end.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary S.base.
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem enabled:fire s=true -> entering s=true /\ lsb (Store.acc 86787%num s)=true.
Proof.
 have B:=IBF91Cone.band_value _ _ _ _ 86769%num 81785%num 86787%num
    (CSRPortPCIBFGoTypes.CSRPortPCIBFGoTypes.widths snap 81785%num 1 ltac:(vm_compute;reflexivity))
    (CSRPortPCIBFGoTypes.CSRPortPCIBFGoTypes.widths snap 86787%num 1 ltac:(vm_compute;reflexivity))
    (S.nodes snap _ _ (find_member _ g86769)).
 have H:=IBF91Cone.band_value _ _ _ _ 82683%num 81441%num 81704%num
    (CSRPortPCIBFGoTypes.CSRPortPCIBFGoTypes.widths snap 81441%num 1 ltac:(vm_compute;reflexivity))
    (CSRPortPCIBFGoTypes.CSRPortPCIBFGoTypes.widths snap 81704%num 1 ltac:(vm_compute;reflexivity))
    (S.nodes snap _ _ (find_member _ m82683)).
 rewrite /fire /take_in (proj2 H) bit (path_value snap _ _ _ _ p81441) (proj2 B) IBF91Cone.fit_one.
 change ((entering s && lsb (Store.acc 86787%num s)) && lsb (Store.acc 81704%num s)=true ->
   entering s=true /\ lsb (Store.acc 86787%num s)=true).
 move/andP=> [Both _]. exact (andP Both).
Qed.
Theorem exclusive m:
 Store.acc 86762%num s=code m -> here m=true ->clear s=false ->
 jumping s || special s=true -> fire s=false.
Proof.
 move=> M Ordinary Clean Cross.
 have [A [B _]]:=selectors snap _ M.
 have Flag:lsb (Store.acc 86868%num s) || lsb (Store.acc 86864%num s)=true.
 { unfold jumping,special in Cross. by move:Cross;case:(lsb (Store.acc 86868%num s));case:(lsb (Store.acc 86864%num s)). }
 have [Go0 Go1]:=proj1 (CSRPortPCIBFCommands.CSRPortPCIBFCommands.disjoint snap) Flag.
 have T86829:=CSRPortPCIBFGoTypes.CSRPortPCIBFGoTypes.widths snap 86829%num 1 ltac:(vm_compute;reflexivity).
 have T86844:=CSRPortPCIBFGoTypes.CSRPortPCIBFGoTypes.widths snap 86844%num 1 ltac:(vm_compute;reflexivity).
 have T86828:=CSRPortPCIBFGoTypes.CSRPortPCIBFGoTypes.widths snap 86828%num 1 ltac:(vm_compute;reflexivity).
 have T86843:=CSRPortPCIBFGoTypes.CSRPortPCIBFGoTypes.widths snap 86843%num 1 ltac:(vm_compute;reflexivity).
 have T86810:=CSRPortPCIBFGoTypes.CSRPortPCIBFGoTypes.widths snap 86810%num 1 ltac:(vm_compute;reflexivity).
 have T86788:=CSRPortPCIBFGoTypes.CSRPortPCIBFGoTypes.widths snap 86788%num 1 ltac:(vm_compute;reflexivity).

 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ g86828)) Logic.eq_refl.
 have [_ P]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ g86810)) Logic.eq_refl.
 rewrite value_mux !value_ref in V. rewrite value_mux !value_ref in P.
 cbn [L.type_of_fexpr] in V,P. rewrite T86844 T86843 in V. rewrite T86829 T86828 in P.
 have No:Store.acc 86810%num s=[::false].
 { rewrite P V A B Go0 Go1. by move:Ordinary;destruct m. }
 have [_ [u [E Val]]]:=S.nodes snap 86788%num
   (@Evalidif VarOrder.T (ref 86802%num) (ref 86810%num)) (find_member _ g86788).
 unfold ref in E,Val. cbn [F.formal_value F.formal_value_at] in E.
 rewrite (CSRPortPCIBFPorts.CSRPortPCIBFPorts.enabled_pc snap Clean) No in E.
 inversion E;subst u. cbn [L.type_of_fexpr] in Val. rewrite T86810 in Val.
 have [_ Q]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ g86787)) Logic.eq_refl.
 rewrite value_ref in Q. cbn [L.type_of_fexpr] in Q. rewrite T86788 Val in Q.
 case Hit:(fire s);last reflexivity.
 have On:=proj2 (enabled Hit). by rewrite Q in On.
Qed.
End Edge.
Print Assumptions exclusive.
End CSRPortPCIBFGo.
