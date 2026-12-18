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
From NutFixed Require Import CSRPortIFUSeqTypes CSRPortIFUPredictRoute.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import CSRPortIFUBranchMask CSRPortIFUBranchTagTypes CSRPortIFUCacheStateBits CSRPortIFUSequenceTag.
Module CSRPortIFUBranchTag.
Import CSRPortIFUSequenceTag.CSRPortIFUSequenceTag.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m89378:check_node dictionary lo_module_0_stmt_4466.
Proof. vm_compute;reflexivity. Qed.
Lemma m88767:check_node dictionary lo_module_0_stmt_4472.
Proof. vm_compute;reflexivity. Qed.
Lemma clear87099:~~KeyTrie.seen 87099%num regs.
Proof. vm_compute;reflexivity. Qed.
Lemma p87099:List.In lo_module_0_stmt_8901 lo_module_0_stmts.
Proof.
 have M:List.In lo_module_0_stmt_8901 (CheckerWiring.select [::8901]).
 { have Row:CheckerWiring.select [::8901]=[::lo_module_0_stmt_8901] by vm_compute;reflexivity.
   rewrite Row. by left. }
 apply (selected_nth_member (@Sskip VarOrder.T) _ [::8901]);last exact M.
 move=> i [<-|[]]. vm_compute;reflexivity.
Qed.
Lemma p87104:chain S.table S.base regs 1 87104%num 88769%num [::8900].
Proof. vm_compute;reflexivity. Qed.
Lemma p87103:chain S.table S.base regs 1 87103%num 88767%num [::8902].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Definition high q:=lsb (NBitsDef.extract 2 2 q).
Lemma low_flag a b:size a= 1 ->size b= 3 ->
 high (NBitsDef.extract 3 0 (C.fit (Fuint 4) (C.fit (Fuint 4) (b++a))))=high b.
Proof.
 case:a=>[|p [|z zs]];try discriminate. case:b=>[|r [|s [|t [|x xs]]]];try discriminate;reflexivity.
Qed.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUSeqTypes.CSRPortIFUSeqTypes.widths snap).
Local Notation width:=(CSRPortIFUBranchTagTypes.CSRPortIFUBranchTagTypes.widths snap).
Lemma extract_tag:Store.acc 87099%num x=C.fit (Fuint 3) (NBitsDef.extract 2 0 (Store.acc 88768%num x)).
Proof.
 have [word [Ev W]]:=S.connections snap _ _ (connection_pending _ _ p87099 clear87099).
 change (Some (NBitsDef.extract 2 0 (Store.acc 88768%num x))=Some word) in Ev.
 have E:=Some_inj Ev. unfold lane_store in E |- *. by rewrite W (wt 87099%num 3 ltac:(vm_compute;reflexivity)) E.
Qed.
Lemma line: high (Store.acc 87099%num x)=true ->Store.acc 87103%num x=[::true].
Proof.
 have [Ta [wa [_ Sa]]]:=S.nodes snap _ _ (find_member _ m89378).
 have [Tb [wb [_ Sb]]]:=S.nodes snap _ _ (find_member _ m88767).
 have A:=width 89378%num 3 ltac:(vm_compute;reflexivity).
 have B:=width 88767%num 1 ltac:(vm_compute;reflexivity).
 have D:=width 87104%num 1 ltac:(vm_compute;reflexivity).
 rewrite -Ta A in Sa. rewrite -Tb B in Sb.
 have [a [b [c W]]]:=CSRPortIFUCacheStateBits.CSRPortIFUCacheStateBits.fit_three wa.
 have [j Q]:=ActualEdgeSnapshot.fit_bit wb.
 have [p H]:=ActualEdgeSnapshot.fit_bit (Store.acc 88769%num x).
 have K:=path_value snap _ _ _ _ p87104.
 rewrite W in Sa. rewrite Q in Sb. unfold lane_store in H. rewrite H in K.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts (view_types v) x (CSRPortIFUBranchMask.CSRPortIFUBranchMask.frontier a b c j p).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,CSRPortIFUBranchMask.CSRPortIFUBranchMask.frontier.
   constructor;first exact (conj A Sa). constructor;first exact (conj B Sb).
   constructor;first exact (conj D K). constructor. }
 have [_ Raw]:=CSRPortIFUBranchMask.CSRPortIFUBranchMask.control_value v _ _ _ _ _ 88768%num (Fuint 4) _ Front (or_introl Logic.eq_refl).
 rewrite extract_tag. unfold lane_store. rewrite Raw (path_value snap _ _ _ _ p87103) Sb.
 by destruct c,j.
Qed.
Theorem suspended:
 high (NBitsDef.extract 3 0 (Store.acc 87086%num x))=true ->
 tagged (NBitsDef.extract 3 0 (Store.acc 87086%num x))=false ->
 is_zero (Store.acc 87032%num x)=false.
Proof.
 have [_ V87102]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87102)) Logic.eq_refl.
 have [_ V87101]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87101)) Logic.eq_refl.
 have [_ V87100]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87100)) Logic.eq_refl.
 have [_ V87098]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87098)) Logic.eq_refl.
 have [_ V87097]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87097)) Logic.eq_refl.
 have [_ V87087]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87087)) Logic.eq_refl.
 have [_ V87086]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87086)) Logic.eq_refl.
 rewrite value_mux ?value_ref !value_literal in V87102. cbn [L.type_of_fexpr] in V87102.
 rewrite ?zext0 in V87102.
 rewrite value_mux ?value_ref !value_literal in V87101. cbn [L.type_of_fexpr] in V87101.
 rewrite (wt 87102%num 1 ltac:(vm_compute;reflexivity)) in V87101.
 rewrite ?zext0 in V87101.
 rewrite value_mux ?value_ref !value_literal in V87100. cbn [L.type_of_fexpr] in V87100.
 rewrite (wt 87101%num 1 ltac:(vm_compute;reflexivity)) in V87100.
 rewrite ?zext0 in V87100.
 rewrite value_mux ?value_ref !value_literal in V87098. cbn [L.type_of_fexpr] in V87098.
 rewrite (wt 87100%num 1 ltac:(vm_compute;reflexivity)) in V87098.
 rewrite ?zext0 in V87098.
 have A:size (Store.acc 87098%num (C.current_values (view_state v)))= 1.
 { rewrite V87098 fit_uint_low size_low. reflexivity. }
 have B:size (Store.acc 87097%num (C.current_values (view_state v)))= 3.
 { rewrite V87097. cbn [L.type_of_fexpr].
   rewrite (wt 87099%num 3 ltac:(vm_compute;reflexivity)) fit_uint_low size_low. reflexivity. }
 rewrite value_binary !value_ref in V87087. cbn [L.type_of_fexpr] in V87087.
 rewrite (wt 87098%num 1 ltac:(vm_compute;reflexivity)) (wt 87097%num 3 ltac:(vm_compute;reflexivity)) in V87087.
 rewrite value_ref in V87086. cbn [L.type_of_fexpr] in V87086.
 rewrite (wt 87087%num 4 ltac:(vm_compute;reflexivity)) in V87086.
 unfold lane_store. rewrite V87086 V87087.
 rewrite (low_flag _ _ A B) (flag _ _ A B).
 rewrite value_mux ?value_ref !value_literal in V87097. cbn [L.type_of_fexpr] in V87097.
 rewrite (wt 87099%num 3 ltac:(vm_compute;reflexivity)) in V87097.
 rewrite V87097 V87098 V87100 V87101.
 case R:(is_zero (Store.acc 81799%num _));last by move=> N;discriminate N.
 have Y:size (Store.acc 87099%num (C.current_values (view_state v)))= 3.
 { have E:=extract_tag. unfold lane_store in E. by rewrite E fit_uint_low size_low. }
 move=> On. change (high (C.fit (Fuint 3) (zext 0 (Store.acc 87099%num (C.current_values (view_state v)))))=true) in On.
 rewrite zext0 fit_uint_low -Y low_size in On.
 have J:=line On. unfold lane_store in J. rewrite J.
 by case:(is_zero (Store.acc 87032%num _)).
Qed.
End Edge.
Print Assumptions suspended.
End CSRPortIFUBranchTag.
