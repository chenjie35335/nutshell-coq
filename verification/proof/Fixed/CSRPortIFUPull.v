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
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUBoundaryTypes CSRPortIFUCan CSRPortIFUCross
 CSRPortIFUIntake CSRPortPCIBFTypes CSRPortPCIBFGo CSRPortPCFetchFrontier.
Module CSRPortIFUPull.
Import CSRRead ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIntake.CSRPortPCIntake CSRPortPCIBFMode.CSRPortPCIBFMode
 CSRPortPCIBFPulse.CSRPortPCIBFPulse ActualFlatEdgeView ActualRegisterLane.
Module V:=ValueFlowCertificates.ValueFlowCertificates.
Lemma m86784:check_node dictionary lo_module_0_stmt_9963.
Proof. vm_compute;reflexivity. Qed.
Lemma m86786:check_node dictionary lo_module_0_stmt_9939.
Proof. vm_compute;reflexivity. Qed.
Lemma m86885:check_node dictionary lo_module_0_stmt_9827.
Proof. vm_compute;reflexivity. Qed.
Lemma m86878:check_node dictionary lo_module_0_stmt_9754.
Proof. vm_compute;reflexivity. Qed.
Lemma m86868:check_node dictionary lo_module_0_stmt_9778.
Proof. vm_compute;reflexivity. Qed.
Lemma m86864:check_node dictionary lo_module_0_stmt_9783.
Proof. vm_compute;reflexivity. Qed.
Lemma m86928:check_node dictionary lo_module_0_stmt_9784.
Proof. vm_compute;reflexivity. Qed.
Lemma m86785:check_node dictionary lo_module_0_stmt_9962.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Definition normal m:=CSRPortPCIBFGo.CSRPortPCIBFGo.here m.
Definition flag z i:=lsb (Store.acc i z).
Definition gate m z:=match m with Idle|Extra=>flag z 86878%num ||flag z 86885%num|Wait=>false|Jump=>true end.
Definition cross m z:=normal m && (flag z 86868%num ||flag z 86864%num) && entering z && flag z 86928%num.
Section Edge.
Context {choices phase previous sample states} (view:edge_view choices phase previous sample states).
Local Notation s:=(C.current_values (view_state view)).
Local Notation te:=(view_types view).
Local Notation snap:=(ActualEdgeSnapshot.snap view).
Local Notation wt:=(CSRPortIFUBoundaryTypes.CSRPortIFUBoundaryTypes.widths snap).
Lemma bitfield n e: check_node dictionary (@Snode VarOrder.T n e) ->
 TE.vtyp n te=Fuint 1 ->Store.acc n s=[::flag s n].
Proof.
 move=> H Typ. have [T [a [_ W]]]:=S.nodes snap _ _ (find_member _ H).
 by rewrite /flag W -T Typ IBF91Cone.fit_one.
Qed.
Lemma permit m:Store.acc 86762%num s=code m -> clear s=false ->
 Store.acc 86784%num s=[::gate m s].
Proof.
 move=> Mode Clean.
 have [I [E [W J]]]:=selectors snap m Mode.
 have H:V.frontier_facts te s (CSRPortIFUCan.CSRPortIFUCan.frontier
   (if m is Idle then true else false) (if m is Extra then true else false)
   (if m is Wait then true else false) (if m is Jump then true else false)
   (flag s 86878%num) (flag s 86885%num)).
 { unfold V.frontier_facts,CSRPortIFUCan.CSRPortIFUCan.frontier.
   constructor;first exact (conj (wt 86813%num 1 ltac:(vm_compute;reflexivity)) I).
   constructor;first exact (conj (wt 86831%num 1 ltac:(vm_compute;reflexivity)) E).
   constructor;first exact (conj (wt 86846%num 1 ltac:(vm_compute;reflexivity)) W).
   constructor;first exact (conj (wt 86854%num 1 ltac:(vm_compute;reflexivity)) J).
   constructor;first exact (conj (wt 86878%num 1 ltac:(vm_compute;reflexivity)) (bitfield 86878%num _ m86878 (wt 86878%num 1 ltac:(vm_compute;reflexivity)))).
   constructor;first exact (conj (wt 86885%num 1 ltac:(vm_compute;reflexivity)) (bitfield 86885%num _ m86885 (wt 86885%num 1 ltac:(vm_compute;reflexivity)))).
   constructor. }
 have [Ty Raw]:=CSRPortIFUCan.CSRPortIFUCan.control_value view _ _ _ _ _ _ 86809%num (Fuint 1) _ H (or_introl Logic.eq_refl).
 have A:Store.acc 86809%num s=[::gate m s] by destruct m;exact Raw.
 have [_ [u [Ev Val]]]:=S.nodes snap 86786%num
   (@Evalidif VarOrder.T (ref 86802%num) (ref 86809%num)) (find_member _ m86786).
 unfold ref in Ev,Val. cbn [F.formal_value F.formal_value_at] in Ev.
 rewrite (CSRPortPCIBFPorts.CSRPortPCIBFPorts.enabled_pc snap Clean) A in Ev.
 inversion Ev;subst u. cbn [L.type_of_fexpr] in Val. rewrite Ty in Val.
 have [_ Q]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m86784)) Logic.eq_refl.
 rewrite value_ref in Q. cbn [L.type_of_fexpr] in Q.
 by rewrite Q (wt 86786%num 1 ltac:(vm_compute;reflexivity)) Val !IBF91Cone.fit_one.
Qed.
Lemma line m:Store.acc 86762%num s=code m -> Store.acc 86780%num s=[::cross m s].
Proof.
 move=> Mode.
 have I:Store.acc 81785%num s=[::entering s].
 { rewrite /entering (path_value snap _ _ _ _ CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.p81785) IBF91Cone.fit_one. reflexivity. }
 have H:V.frontier_facts te s (CSRPortIFUCross.CSRPortIFUCross.frontier
   (if m is Extra then true else if m is Jump then true else false) (~~normal m)
   (entering s) (flag s 86864%num) (flag s 86868%num) (flag s 86928%num)).
 { unfold V.frontier_facts,CSRPortIFUCross.CSRPortIFUCross.frontier.
   constructor; first (split;[exact (CSRPortPCIBFTypes.CSRPortPCIBFTypes.widths snap 86762%num 2 ltac:(vm_compute;reflexivity))|by rewrite Mode;destruct m]).
   constructor;first exact (conj (wt 86868%num 1 ltac:(vm_compute;reflexivity)) (bitfield 86868%num _ m86868 (wt 86868%num 1 ltac:(vm_compute;reflexivity)))).
   constructor;first exact (conj (wt 86864%num 1 ltac:(vm_compute;reflexivity)) (bitfield 86864%num _ m86864 (wt 86864%num 1 ltac:(vm_compute;reflexivity)))).
   constructor;first exact (conj (wt 81785%num 1 ltac:(vm_compute;reflexivity)) I).
   constructor;first exact (conj (wt 86928%num 1 ltac:(vm_compute;reflexivity)) (bitfield 86928%num _ m86928 (wt 86928%num 1 ltac:(vm_compute;reflexivity)))).
   constructor. }
 have [_ Raw]:=CSRPortIFUCross.CSRPortIFUCross.control_value view _ _ _ _ _ _ 86780%num (Fuint 1) _ H (or_introl Logic.eq_refl).
 by rewrite /cross Raw negbK.
Qed.
End Edge.
Print Assumptions permit.
Print Assumptions line.
End CSRPortIFUPull.
