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
From NutFixed Require Import IBF91Cone CSRPortPCIntake CSRPortPCIBFTypes.
Module CSRPortPCIBFPulse.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIntake.CSRPortPCIntake.
Lemma h82683:check_node dictionary lo_module_0_stmt_14865.
Proof. vm_compute;reflexivity. Qed.
Lemma h86910:check_node dictionary lo_module_0_stmt_9838.
Proof. vm_compute;reflexivity. Qed.
Lemma h86908:check_node dictionary lo_module_0_stmt_9841.
Proof. vm_compute;reflexivity. Qed.
Lemma h86879:check_node dictionary lo_module_0_stmt_9881.
Proof. vm_compute;reflexivity. Qed.
Lemma h86876:check_node dictionary lo_module_0_stmt_9884.
Proof. vm_compute;reflexivity. Qed.
Lemma h86855:check_node dictionary lo_module_0_stmt_9909.
Proof. vm_compute;reflexivity. Qed.
Lemma h86856:check_node dictionary lo_module_0_stmt_9906.
Proof. vm_compute;reflexivity. Qed.
Lemma h86904:check_node dictionary lo_module_0_stmt_9842.
Proof. vm_compute;reflexivity. Qed.
Lemma h86870:check_node dictionary lo_module_0_stmt_9885.
Proof. vm_compute;reflexivity. Qed.
Lemma h86865:check_node dictionary lo_module_0_stmt_9891.
Proof. vm_compute;reflexivity. Qed.
Lemma h86892:check_node dictionary lo_module_0_stmt_9848.
Proof. vm_compute;reflexivity. Qed.
Lemma h86887:check_node dictionary lo_module_0_stmt_9866.
Proof. vm_compute;reflexivity. Qed.
Lemma h86859:check_node dictionary lo_module_0_stmt_9897.
Proof. vm_compute;reflexivity. Qed.
Lemma h86909:check_node dictionary lo_module_0_stmt_9839.
Proof. vm_compute;reflexivity. Qed.
Lemma h86877:check_node dictionary lo_module_0_stmt_9882.
Proof. vm_compute;reflexivity. Qed.

Lemma p81705:chain S.table S.base regs 1 81705%num 81704%num [::15889].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary S.base.
Definition fire s:=take_in s.
Definition entering s:=lsb (Store.acc 81785%num s).
Definition special s:=lsb (Store.acc 86868%num s) && entering s.
Definition jumping s:=lsb (Store.acc 86864%num s) && entering s.
Definition more s:=fire s && lsb (Store.acc 86875%num s).
Definition finish s:=fire s && lsb (Store.acc 86878%num s).
Definition signals s:=
 Store.acc 86909%num s=[::finish s] /\ Store.acc 86877%num s=[::finish s] /\
 Store.acc 86904%num s=[::more s] /\ Store.acc 86870%num s=[::more s] /\
 Store.acc 86892%num s=[::special s] /\ Store.acc 86865%num s=[::special s] /\
 Store.acc 86887%num s=[::jumping s] /\ Store.acc 86859%num s=[::jumping s] /\
 Store.acc 86856%num s=[::fire s] /\ Store.acc 86855%num s=[::fire s].
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem actual:signals s.
Proof.
 have T81441:=CSRPortPCIBFTypes.CSRPortPCIBFTypes.widths snap 81441%num 1 ltac:(vm_compute;reflexivity).
 have T81704:=CSRPortPCIBFTypes.CSRPortPCIBFTypes.widths snap 81704%num 1 ltac:(vm_compute;reflexivity).
 have [T82683 V82683]:=IBF91Cone.band_value _ _ _ _ 82683%num 81441%num 81704%num T81441 T81704 (S.nodes snap _ _ (find_member _ h82683)).
 have T81705:=CSRPortPCIBFTypes.CSRPortPCIBFTypes.widths snap 81705%num 1 ltac:(vm_compute;reflexivity).
 have [T86910 V86910]:=IBF91Cone.band_value _ _ _ _ 86910%num 81705%num 81441%num T81705 T81441 (S.nodes snap _ _ (find_member _ h86910)).
 have [T86908 V86908]:=IBF91Cone.band_value _ _ _ _ 86908%num 81705%num 81441%num T81705 T81441 (S.nodes snap _ _ (find_member _ h86908)).
 have [T86879 V86879]:=IBF91Cone.band_value _ _ _ _ 86879%num 81705%num 81441%num T81705 T81441 (S.nodes snap _ _ (find_member _ h86879)).
 have [T86876 V86876]:=IBF91Cone.band_value _ _ _ _ 86876%num 81705%num 81441%num T81705 T81441 (S.nodes snap _ _ (find_member _ h86876)).
 have [T86855 V86855]:=IBF91Cone.band_value _ _ _ _ 86855%num 81705%num 81441%num T81705 T81441 (S.nodes snap _ _ (find_member _ h86855)).
 have [T86856 V86856]:=IBF91Cone.band_value _ _ _ _ 86856%num 81705%num 81441%num T81705 T81441 (S.nodes snap _ _ (find_member _ h86856)).
 have T86875:=CSRPortPCIBFTypes.CSRPortPCIBFTypes.widths snap 86875%num 1 ltac:(vm_compute;reflexivity).
 have [T86904 V86904]:=IBF91Cone.band_value _ _ _ _ 86904%num 86908%num 86875%num T86908 T86875 (S.nodes snap _ _ (find_member _ h86904)).
 have [T86870 V86870]:=IBF91Cone.band_value _ _ _ _ 86870%num 86876%num 86875%num T86876 T86875 (S.nodes snap _ _ (find_member _ h86870)).
 have T86868:=CSRPortPCIBFTypes.CSRPortPCIBFTypes.widths snap 86868%num 1 ltac:(vm_compute;reflexivity).
 have T81785:=CSRPortPCIBFTypes.CSRPortPCIBFTypes.widths snap 81785%num 1 ltac:(vm_compute;reflexivity).
 have [T86865 V86865]:=IBF91Cone.band_value _ _ _ _ 86865%num 86868%num 81785%num T86868 T81785 (S.nodes snap _ _ (find_member _ h86865)).
 have [T86892 V86892]:=IBF91Cone.band_value _ _ _ _ 86892%num 86868%num 81785%num T86868 T81785 (S.nodes snap _ _ (find_member _ h86892)).
 have T86864:=CSRPortPCIBFTypes.CSRPortPCIBFTypes.widths snap 86864%num 1 ltac:(vm_compute;reflexivity).
 have [T86887 V86887]:=IBF91Cone.band_value _ _ _ _ 86887%num 86864%num 81785%num T86864 T81785 (S.nodes snap _ _ (find_member _ h86887)).
 have [T86859 V86859]:=IBF91Cone.band_value _ _ _ _ 86859%num 86864%num 81785%num T86864 T81785 (S.nodes snap _ _ (find_member _ h86859)).
 have T86878:=CSRPortPCIBFTypes.CSRPortPCIBFTypes.widths snap 86878%num 1 ltac:(vm_compute;reflexivity).
 have [T86909 V86909]:=IBF91Cone.band_value _ _ _ _ 86909%num 86910%num 86878%num T86910 T86878 (S.nodes snap _ _ (find_member _ h86909)).
 have [T86877 V86877]:=IBF91Cone.band_value _ _ _ _ 86877%num 86879%num 86878%num T86879 T86878 (S.nodes snap _ _ (find_member _ h86877)).

 have P:lsb (Store.acc 81705%num s)=lsb (Store.acc 81704%num s)
   by rewrite (path_value snap _ _ _ _ p81705) IBF91Cone.fit_one.
 have F0:fire s=lsb (Store.acc 81704%num s) && lsb (Store.acc 81441%num s)
   by rewrite /fire /take_in V82683 bit andbC.
 unfold signals,finish,more,special,jumping,entering.
 rewrite V86909 V86877 V86904 V86870 V86892 V86865 V86887 V86859 V86856 V86855.
 rewrite V86910 V86879 V86908 V86876 F0 P. by repeat split.
Qed.
End Edge.
Print Assumptions actual.
End CSRPortPCIBFPulse.
