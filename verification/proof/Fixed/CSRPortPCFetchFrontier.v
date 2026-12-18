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
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import ActualEdgeSnapshot TLBExecution IBF91Cone FetchQueueRingAlgebra FetchQueueOutputs FetchQueueControl.
Module CSRPortPCFetchFrontier.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 CSRPortPCFIFO.CSRPortPCFIFO ActualFlatEdgeView ActualRegisterLane FetchQueueRingAlgebra.FetchQueueRingAlgebra.
Definition position s h t b:=h<4 /\ t<4 /\ Store.acc 82731%num s=from_nat 2 h /\
 Store.acc 82729%num s=from_nat 2 t /\ Store.acc 82727%num s=[::b].
Definition valid s:=lsb (Store.acc 81613%num s).
Definition ready s:=lsb (Store.acc 81533%num s).
Definition entering s:=lsb (Store.acc 81785%num s).
Definition enq s:=lsb (Store.acc 83564%num s).
Definition deq s:=lsb (Store.acc 83566%num s).
Lemma t82731:check_wire S.table S.base 82731%num 2.
Proof. vm_compute;reflexivity. Qed.
Lemma t82729:check_wire S.table S.base 82729%num 2.
Proof. vm_compute;reflexivity. Qed.
Lemma t82727:check_wire S.table S.base 82727%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t81531:check_wire S.table S.base 81531%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t81613:check_wire S.table S.base 81613%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t81533:check_wire S.table S.base 81533%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t81802:check_wire S.table S.base 81802%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t81784:check_wire S.table S.base 81784%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t81785:check_wire S.table S.base 81785%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p81531:chain S.table S.base regs 1 81531%num 81530%num [::16020].
Proof. vm_compute;reflexivity. Qed.
Lemma p81613:chain S.table S.base regs 1 81613%num 87057%num [::15979;9553].
Proof. vm_compute;reflexivity. Qed.
Lemma p81533:chain S.table S.base regs 1 81533%num 86770%num [::16019;9978].
Proof. vm_compute;reflexivity. Qed.
Lemma p81802:chain S.table S.base regs 1 81802%num 83242%num [::14656].
Proof. vm_compute;reflexivity. Qed.
Lemma p81784:chain S.table S.base regs 1 81784%num 83241%num [::14657].
Proof. vm_compute;reflexivity. Qed.
Lemma p81785:chain S.table S.base regs 1 81785%num 81784%num [::15849].
Proof. vm_compute;reflexivity. Qed.
Lemma p81814:chain S.table S.base regs 4 81814%num 87053%num [::9593].
Proof. vm_compute;reflexivity. Qed.
Lemma p81614:chain S.table S.base regs 1 81614%num 2%num [::15978;102309].
Proof. vm_compute;reflexivity. Qed.
Lemma m81530:check_node dictionary lo_module_0_stmt_14857.
Proof. vm_compute;reflexivity. Qed.
Lemma m83728:check_node dictionary lo_module_0_stmt_13775.
Proof. vm_compute;reflexivity. Qed.
Lemma m83770:check_node dictionary lo_module_0_stmt_13772.
Proof. vm_compute;reflexivity. Qed.
Lemma m83769:check_node dictionary lo_module_0_stmt_13777.
Proof. vm_compute;reflexivity. Qed.
Lemma m83564:check_node dictionary lo_module_0_stmt_13975.
Proof. vm_compute;reflexivity. Qed.
Lemma m83566:check_node dictionary lo_module_0_stmt_14136.
Proof. vm_compute;reflexivity. Qed.
Lemma m83568:check_node dictionary lo_module_0_stmt_13776.
Proof. vm_compute;reflexivity. Qed.

Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary S.base.
Section Edge.
Context {choices phase previous i states} (v:edge_view choices phase previous i states).
Local Notation s:=(lane_store v).
Local Notation te:=(view_types v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Lemma flush:Store.acc 81531%num s=[::clear s].
Proof.
 have [_ [E _]]:=RFJointBits.raw snap 81530%num 81814%num 0 0 m81530.
 have [_ R0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointFlushLine.m87053)) Logic.eq_refl.
 rewrite value_mux value_ref !value_literal in R0. cbn [LoFirrtl.type_of_fexpr] in R0.
 unfold lane_store.
 rewrite (path_value snap _ _ _ _ p81531) E (path_value snap _ _ _ _ p81814) R0 /clear
   (path_value snap _ _ _ _ CSRPortPCFlush.CSRPortPCFlush.redirect)
   -(path_value snap _ _ _ _ RFJointFlushLine.p81799).
 by case:(is_zero _).
Qed.
Definition typed k w value:=TE.vtyp k te=Fuint w /\ Store.acc k s=value.
Theorem controls h t b:position s h t b ->
 entering s= ~~empty h t b /\ enq s=enqueue h t b (valid s) /\ deq s=dequeue h t b (ready s) /\
 typed 82730%num 2 (from_nat 2 (pointer_next false (clear s) h (enqueue h t b (valid s)))) /\
 typed 82728%num 2 (from_nat 2 (pointer_next false (clear s) t (dequeue h t b (ready s)))) /\
 typed 82726%num 1 [::full_next false (clear s) b (enqueue h t b (valid s)) (dequeue h t b (ready s))].
Proof.
 move=> [H [T [Head [Tail Bit]]]].
 have A:=conj (wire snap _ _ t82731) Head.
 have B:=conj (wire snap _ _ t82729) Tail.
 have D:=conj (wire snap _ _ t82727) Bit.
 have Q:ValueFlowCertificates.ValueFlowCertificates.frontier_facts te s
    (FetchQueueOutputs.FetchQueueOutputs.frontier h t b).
 { constructor;first exact A. constructor;first exact B. constructor;first exact D. constructor. }
 have Run:=FetchQueueOutputs.FetchQueueOutputs.actual_control v h t b.
 have [_ R0]:=Run 83242%num (Fuint 1) [::~~full h t b] H T Q (or_introl Logic.eq_refl).
 have [_ L0]:=Run 83241%num (Fuint 1) [::~~empty h t b] H T Q (or_intror (or_introl Logic.eq_refl)).
 have R1:Store.acc 81802%num s=[::~~full h t b].
 { unfold lane_store. unfold lane_store in R0,L0. rewrite (path_value snap _ _ _ _ p81802) R0. by case:(full h t b). }
 have L1:Store.acc 81784%num s=[::~~empty h t b].
 { unfold lane_store. unfold lane_store in R0,L0. rewrite (path_value snap _ _ _ _ p81784) L0. by case:(empty h t b). }
 have V:Store.acc 81613%num s=[::valid s].
 { unfold valid,lane_store. rewrite (path_value snap _ _ _ _ p81613) IBF91Cone.fit_one. reflexivity. }
 have W:Store.acc 81533%num s=[::ready s].
 { unfold ready,lane_store. rewrite (path_value snap _ _ _ _ p81533) IBF91Cone.fit_one. reflexivity. }
 have F0:ValueFlowCertificates.ValueFlowCertificates.frontier_facts te s
    (FetchQueueControl.FetchQueueControl.frontier h t b (valid s) (ready s) (clear s)).
 { constructor;first exact A. constructor;first exact B. constructor;first exact D.
   constructor;first exact (conj (wire snap _ _ t81531) flush).
   constructor;first exact (conj (wire snap _ _ t81613) V).
   constructor;first exact (conj (wire snap _ _ t81533) W).
   constructor;first exact (conj (wire snap _ _ t81802) R1).
   constructor;first exact (conj (wire snap _ _ t81784) L1). constructor. }
 have Values:=FetchQueueControl.FetchQueueControl.actual_control v h t b (valid s) (ready s) (clear s).
 have [Tx X]:=IBF91Cone.band_value _ _ _ _ _ _ _ (wire snap _ _ t81802) (wire snap _ _ t81613)
   (S.nodes snap _ _ (find_member _ m83728)).
 have [Ty Y]:=IBF91Cone.band_value _ _ _ _ _ _ _ (wire snap _ _ t81533) (wire snap _ _ t81784)
   (S.nodes snap _ _ (find_member _ m83568)).
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m83564)) Logic.eq_refl.
 have [_ G]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m83566)) Logic.eq_refl.
 rewrite value_ref in E. rewrite value_ref in G. cbn [L.type_of_fexpr] in E,G.
 split.
 - unfold entering,lane_store. unfold lane_store in L1. rewrite (path_value snap _ _ _ _ p81785) L1 IBF91Cone.fit_one. reflexivity.
 split.
 - unfold enq,enqueue,lane_store. unfold lane_store in R1,V.
   rewrite E Tx X R1 V IBF91Cone.fit_one. exact (andbC _ _).
 split.
 - unfold deq,dequeue,lane_store. unfold lane_store in L1,W.
   rewrite G Ty Y W L1 IBF91Cone.fit_one. reflexivity.
 split.
 - exact (Values 82730%num _ _ H T F0 (or_intror (or_intror (or_introl Logic.eq_refl)))).
 split.
 - exact (Values 82728%num _ _ H T F0 (or_intror (or_intror (or_intror (or_introl Logic.eq_refl))))).
 exact (Values 82726%num _ _ H T F0 (or_intror (or_intror (or_intror (or_intror (or_introl Logic.eq_refl)))))).
Qed.
End Edge.
Print Assumptions controls.
End CSRPortPCFetchFrontier.
