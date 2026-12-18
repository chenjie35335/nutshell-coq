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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortPCIBFGo CSRPortIFUBoundaryFacts CSRPortPCIBFTypes.
Module CSRPortIFUGoCases.
Import CSRRead ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIntake.CSRPortPCIntake CSRPortPCIBFMode.CSRPortPCIBFMode
 CSRPortPCIBFPulse.CSRPortPCIBFPulse.
Import CSRPortPCIBFGo.CSRPortPCIBFGo CSRPortPCIBFCommands.CSRPortPCIBFCommands ActualFlatEdgeView ActualRegisterLane.
Lemma m87017:check_node dictionary lo_module_0_stmt_9712.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (view:edge_view choices phase previous sample states).
Local Notation s:=(C.current_values (view_state view)).
Local Notation snap:=(ActualEdgeSnapshot.snap view).
Local Notation wt:=(CSRPortPCIBFTypes.CSRPortPCIBFTypes.widths snap).
Lemma offset_source m: Store.acc 86762%num s=code m ->
 Store.acc 87017%num s=[::if m is Idle then true else false].
Proof.
 move=> Mode. have [_ E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87017)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in E. cbn [L.type_of_fexpr] in E.
 rewrite E (wt 86762%num 2 ltac:(vm_compute;reflexivity)) Mode. by destruct m.
Qed.
Theorem ordinary m: Store.acc 86762%num s=code m ->here m=true ->clear s=false ->
 fire s=true -> (finish s=true /\ more s=false) \/ (finish s=false /\ more s=true).
Proof.
 move=> M Ordinary Clean Fire. have [A [B _]]:=selectors snap _ M.
 have [a [b [c [r [u [v [j [t [_ [_ [_ [X [Y _]]]]]]]]]]]]]:=CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.actual view.
 have T1:=wt 86878%num 1 ltac:(vm_compute;reflexivity).
 have T2:=wt 86875%num 1 ltac:(vm_compute;reflexivity).
 have [_ Go0]:=either snap 86829%num 86878%num 86875%num _ _ h86829 T1 T2 X Y.
 have [_ Go1]:=either snap 86844%num 86878%num 86875%num _ _ h86844 T1 T2 X Y.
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
 have No:Store.acc 86810%num s=[::lsb (Store.acc 86878%num s) || lsb (Store.acc 86875%num s)].
 { rewrite P V A B Go0 Go1 X Y. by move:Ordinary;destruct m. }
 have [_ [wordG [E Val]]]:=S.nodes snap 86788%num
   (@Evalidif VarOrder.T (ref 86802%num) (ref 86810%num)) (find_member _ g86788).
 unfold ref in E,Val. cbn [F.formal_value F.formal_value_at] in E.
 rewrite (CSRPortPCIBFPorts.CSRPortPCIBFPorts.enabled_pc snap Clean) No in E.
 inversion E;subst wordG. cbn [L.type_of_fexpr] in Val. rewrite T86810 in Val.
 have [_ Q]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ g86787)) Logic.eq_refl.
 rewrite value_ref in Q. cbn [L.type_of_fexpr] in Q. rewrite T86788 Val in Q.
 have Live:=proj2 (enabled snap Fire). rewrite Q !IBF91Cone.fit_one in Live.
 have Guard:=proj2 (disjoint snap).
 rewrite /finish /more Fire. cbn [lsb head] in Live.
 case F0:(lsb (Store.acc 86878%num s)).
 - have Low:=Guard F0. by rewrite Low;left;split.
 rewrite F0 in Live. have High:lsb (Store.acc 86875%num s)=true:=Live.
 by rewrite High;right;split.
Qed.
End Edge.
Print Assumptions ordinary.
End CSRPortIFUGoCases.
