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
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import DUTQueueAllowControl DUTQueueDequeueControl DUTQueueEnqueueControl DUTQueueHeadControl DUTQueueOutputValidControl DUTQueueReadyControl.
Module CSRPortPCQueueNodes.
Import CheckerRows.CheckerRows.
Definition idxAllowControl:=[::99824;99825;99826;99827;99828;99829;99830;99831].
Lemma rowsAllowControl:CheckerWiring.select idxAllowControl=DUTQueueAllowControl.nodes.
Proof. vm_compute;reflexivity. Qed.
Lemma boundsAllowControl:all (fun i=>i<size lo_module_0_stmts) idxAllowControl.
Proof. vm_compute;reflexivity. Qed.
Lemma nodesAllowControl:all (fun st=>match st with Snode _ _=>true|_=>false end) DUTQueueAllowControl.nodes.
Proof. reflexivity. Qed.
Definition idxDequeueControl:=[::101561;101562;101563;101564;101565;101566;101567;101569].
Lemma rowsDequeueControl:CheckerWiring.select idxDequeueControl=DUTQueueDequeueControl.nodes.
Proof. vm_compute;reflexivity. Qed.
Lemma boundsDequeueControl:all (fun i=>i<size lo_module_0_stmts) idxDequeueControl.
Proof. vm_compute;reflexivity. Qed.
Lemma nodesDequeueControl:all (fun st=>match st with Snode _ _=>true|_=>false end) DUTQueueDequeueControl.nodes.
Proof. reflexivity. Qed.
Definition idxEnqueueControl:=[::99832;99833;99834;99835;99836;99837;99838;99839].
Lemma rowsEnqueueControl:CheckerWiring.select idxEnqueueControl=DUTQueueEnqueueControl.nodes.
Proof. vm_compute;reflexivity. Qed.
Lemma boundsEnqueueControl:all (fun i=>i<size lo_module_0_stmts) idxEnqueueControl.
Proof. vm_compute;reflexivity. Qed.
Lemma nodesEnqueueControl:all (fun st=>match st with Snode _ _=>true|_=>false end) DUTQueueEnqueueControl.nodes.
Proof. reflexivity. Qed.
Definition idxHeadControl:=[::99832;99833;99834;99835;99836;99840;99841;100392;100393;100889;100890;101111;101568].
Lemma rowsHeadControl:CheckerWiring.select idxHeadControl=DUTQueueHeadControl.nodes.
Proof. vm_compute;reflexivity. Qed.
Lemma boundsHeadControl:all (fun i=>i<size lo_module_0_stmts) idxHeadControl.
Proof. vm_compute;reflexivity. Qed.
Lemma nodesHeadControl:all (fun st=>match st with Snode _ _=>true|_=>false end) DUTQueueHeadControl.nodes.
Proof. reflexivity. Qed.
Definition idxOutputValidFirst:=[::101336;101337;101338].
Lemma rowsOutputValidFirst:CheckerWiring.select idxOutputValidFirst=DUTQueueOutputValidFirst.nodes.
Proof. vm_compute;reflexivity. Qed.
Lemma boundsOutputValidFirst:all (fun i=>i<size lo_module_0_stmts) idxOutputValidFirst.
Proof. vm_compute;reflexivity. Qed.
Lemma nodesOutputValidFirst:all (fun st=>match st with Snode _ _=>true|_=>false end) DUTQueueOutputValidFirst.nodes.
Proof. reflexivity. Qed.
Definition idxOutputValidSecond:=[::101559;101560].
Lemma rowsOutputValidSecond:CheckerWiring.select idxOutputValidSecond=DUTQueueOutputValidSecond.nodes.
Proof. vm_compute;reflexivity. Qed.
Lemma boundsOutputValidSecond:all (fun i=>i<size lo_module_0_stmts) idxOutputValidSecond.
Proof. vm_compute;reflexivity. Qed.
Lemma nodesOutputValidSecond:all (fun st=>match st with Snode _ _=>true|_=>false end) DUTQueueOutputValidSecond.nodes.
Proof. reflexivity. Qed.
Definition idxReadyControl:=[::101112;101113;101114;101115].
Lemma rowsReadyControl:CheckerWiring.select idxReadyControl=DUTQueueReadyControl.nodes.
Proof. vm_compute;reflexivity. Qed.
Lemma boundsReadyControl:all (fun i=>i<size lo_module_0_stmts) idxReadyControl.
Proof. vm_compute;reflexivity. Qed.
Lemma nodesReadyControl:all (fun st=>match st with Snode _ _=>true|_=>false end) DUTQueueReadyControl.nodes.
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Checked.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Definition equations:=List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::] te (C.current_values st)).
Lemma facts xs ns:CheckerWiring.select xs=ns ->
 all (fun i=>i<size lo_module_0_stmts) xs ->
 all (fun stmt=>match stmt with Snode _ _=>true|_=>false end) ns ->
 equations ns.
Proof.
 move=> Rows Bounds Nodes. apply List.Forall_forall. move=> stmt In.
 have N:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Nodes In.
 have M:List.In stmt lo_module_0_stmts.
 { rewrite -Rows in In. apply (selected_nth_member (@Sskip VarOrder.T) _ xs);last exact In.
   move=> i Hit. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Bounds Hit). }
 destruct stmt;try discriminate. exact (S.nodes snap _ _ M).
Qed.
Lemma certAllowControl:equations DUTQueueAllowControl.nodes.
Proof. exact (facts _ _ rowsAllowControl boundsAllowControl nodesAllowControl). Qed.
Lemma certDequeueControl:equations DUTQueueDequeueControl.nodes.
Proof. exact (facts _ _ rowsDequeueControl boundsDequeueControl nodesDequeueControl). Qed.
Lemma certEnqueueControl:equations DUTQueueEnqueueControl.nodes.
Proof. exact (facts _ _ rowsEnqueueControl boundsEnqueueControl nodesEnqueueControl). Qed.
Lemma certHeadControl:equations DUTQueueHeadControl.nodes.
Proof. exact (facts _ _ rowsHeadControl boundsHeadControl nodesHeadControl). Qed.
Lemma certOutputValidFirst:equations DUTQueueOutputValidFirst.nodes.
Proof. exact (facts _ _ rowsOutputValidFirst boundsOutputValidFirst nodesOutputValidFirst). Qed.
Lemma certOutputValidSecond:equations DUTQueueOutputValidSecond.nodes.
Proof. exact (facts _ _ rowsOutputValidSecond boundsOutputValidSecond nodesOutputValidSecond). Qed.
Lemma certReadyControl:equations DUTQueueReadyControl.nodes.
Proof. exact (facts _ _ rowsReadyControl boundsReadyControl nodesReadyControl). Qed.
End Checked.
Print Assumptions certDequeueControl.
End CSRPortPCQueueNodes.
