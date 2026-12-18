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
Module CSRPortPCQueuePorts.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
Definition valid s:=~~is_zero (Store.acc 2223%num s).
Definition ready s:=~~is_zero (Store.acc 1885%num s).
Definition flush s:=~~is_zero (Store.acc 8559%num s).
Lemma first:chain S.table S.base regs 1 2223%num 81529%num [::15709;13323;11714;13437;15893].
Proof. vm_compute;reflexivity. Qed.
Lemma second:chain S.table S.base regs 1 2221%num 83814%num [::15765;13379;13261].
Proof. vm_compute;reflexivity. Qed.
Lemma r0:chain S.table S.base regs 1 1885%num 81224%num [::93892;16831].
Proof. vm_compute;reflexivity. Qed.
Lemma r1:chain S.table S.base regs 1 1884%num 8575%num [::93893].
Proof. vm_compute;reflexivity. Qed.
Lemma tied:(~~ KeyTrie.seen 8575%num regs) && check_wire S.table S.base 8575%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma m8575:List.In lo_module_0_stmt_16832 lo_module_0_stmts.
Proof.
 have M:List.In lo_module_0_stmt_16832 (CheckerWiring.select [::16832]).
 { have Row:CheckerWiring.select [::16832]=[::lo_module_0_stmt_16832] by vm_compute;reflexivity.
   rewrite Row. by left. }
 apply (selected_nth_member (@Sskip VarOrder.T) _ [::16832]);last exact M.
 move=> i [<-|[]]. vm_compute;reflexivity.
Qed.
Lemma m1876:check_node dictionary lo_module_0_stmt_99600.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Lemma one x:C.fit (Fuint 1) x=[:: ~~is_zero (C.fit (Fuint 1) x)].
Proof. have W:size (C.fit (Fuint 1) x)= 1 by rewrite fit_uint_low size_low.
 move:W. by case:(C.fit (Fuint 1) x)=>[|[|][|b bs]]. Qed.
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem inputs:Store.acc 2223%num s=[::valid s] /\ Store.acc 2221%num s=[::false] /\
 Store.acc 1885%num s=[::ready s] /\ Store.acc 1884%num s=[::false].
Proof.
 have /andP[/andP[/andP[/andP[/andP[/andP[_ _] _] Outside] Wire] _] _]:=CSRPortFrontendRoute.CSRPortFrontendRoute.checked.
 have [z [Val Save]]:=S.connections snap _ _ (connection_pending _ _
     (CSRPortFrontendRoute.CSRPortFrontendRoute.member lo_module_0_stmt_13482 ltac:(by left)) Outside).
 change (Some [::false]=Some z) in Val.
 have /andP[D Ty]:=tied.
 have [a [Eq Now]]:=S.connections snap _ _ (connection_pending _ _ m8575 D).
 change (Some [::false]=Some a) in Eq.
 unfold valid,ready. split;first by rewrite (path_value snap _ _ _ _ first);apply one.
 split;first by rewrite (path_value snap _ _ _ _ second) Save -(Some_inj Val) (wire snap _ _ Wire).
 split;first by rewrite (path_value snap _ _ _ _ r0);apply one.
 by rewrite (path_value snap _ _ _ _ r1) Now -(Some_inj Eq) (wire snap _ _ Ty).
Qed.
Theorem flushed:TE.vtyp 1876%num te=Fuint 1 /\ Store.acc 1876%num s=[::flush s].
Proof.
 have [T [E _]]:=RFJointBits.raw snap 1876%num 1861%num 1 1 m1876. split;first exact T.
 have [_ R0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointFlushLine.m87053)) Logic.eq_refl.
 rewrite value_mux value_ref !value_literal in R0. cbn [LoFirrtl.type_of_fexpr] in R0.
 rewrite E (path_value snap _ _ _ _ RFJointFlushLine.p1861) R0 /flush
   (path_value snap _ _ _ _ CSRPortPCFlush.CSRPortPCFlush.redirect)
   -(path_value snap _ _ _ _ RFJointFlushLine.p81799).
 by case:(is_zero _).
Qed.
End Edge.
Print Assumptions inputs.
Print Assumptions flushed.
End CSRPortPCQueuePorts.
