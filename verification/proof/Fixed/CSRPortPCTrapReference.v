From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortData PCPortTypes EventPortSources.
From NutFixed Require Import CSRPortPCTrapMath ForwardNodes RFPortJointBits.
Module CSRPortPCTrapReference.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortData.CSRPortData.
Import ForwardNodes.ForwardNodes CSRPortPCTrapMath.CSRPortPCTrapMath.
Lemma m19339:check_node dictionary lo_module_0_stmt_85523.
Proof. vm_compute;reflexivity. Qed.
Lemma m19459:check_node dictionary lo_module_0_stmt_85436.
Proof. vm_compute;reflexivity. Qed.
Definition reference s:=if is_zero (Store.acc 19152%num s) then Store.acc 19340%num s else Store.acc 19460%num s.
Definition loc:= [::85400;85401;85436;85437;85440;85443;85484;85485;85523;85524;85527;85530;85533].
Definition ops:=[::lo_module_0_stmt_85400;lo_module_0_stmt_85401;lo_module_0_stmt_85436;lo_module_0_stmt_85437;lo_module_0_stmt_85440;lo_module_0_stmt_85443;lo_module_0_stmt_85484;lo_module_0_stmt_85485;lo_module_0_stmt_85523;lo_module_0_stmt_85524;lo_module_0_stmt_85527;lo_module_0_stmt_85530;lo_module_0_stmt_85533].
Lemma positions_ok : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) loc = ops.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds_ok : let n:=size lo_module_0_stmts in all (fun i=>i<n) loc.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st ops -> List.In st lo_module_0_stmts.
Proof.
 rewrite -positions_ok. apply (selected_nth_member (@Sskip VarOrder.T) _ loc).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds_ok H).
Qed.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem computed:EventPortSources.EventPortSources.destination s ->
 C.fit (Fuint 64) (Store.acc 19314%num s)=stripped (reference s).
Proof.
 have T19313:=PCPortTypes.PCPortTypes.typed snap 19313%num ltac:(right;by left).
 have [T19493 V19493]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85400 ltac:(do 0 right;by left))) Logic.eq_refl.
 change (TE.vtyp 19493%num te=Fuint 30) in T19493.
 have [T19448 V19448]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85401 ltac:(do 1 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V19448.
 cbn [LoFirrtl.type_of_fexpr] in T19448,V19448. rewrite T19493 in T19448 V19448.
 change (TE.vtyp 19448%num te=Fuint 32) in T19448.
 change (Store.acc 19448%num s=C.fit (Fuint 32) (false::false::Store.acc 19493%num s)) in V19448.
 have [T19459 V19459]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85436 ltac:(do 2 right;by left))) Logic.eq_refl.
 change (TE.vtyp 19459%num te=Fuint 62) in T19459.
 have [T19454 V19454]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85437 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V19454.
 cbn [LoFirrtl.type_of_fexpr] in T19454,V19454. rewrite T19459 in T19454 V19454.
 change (TE.vtyp 19454%num te=Fuint 64) in T19454.
 change (Store.acc 19454%num s=C.fit (Fuint 64) (false::false::Store.acc 19459%num s)) in V19454.
 have [T19447 V19447]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85440 ltac:(do 4 right;by left))) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T19447. rewrite T19454 T19313 in T19447. change (TE.vtyp 19447%num te=Fuint 64) in T19447.
 rewrite (value_mux64 (@Eref VarOrder.T 19455%num) (@Eref VarOrder.T 19454%num) (@Eref VarOrder.T 19313%num) s te T19454 T19313) !value_ref in V19447. cbn [LoFirrtl.type_of_fexpr] in V19447. rewrite T19454 T19313 in V19447.
 have [T19319 V19319]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85443 ltac:(do 5 right;by left))) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T19319. rewrite T19448 T19447 in T19319. change (TE.vtyp 19319%num te=Fuint 64) in T19319.
 unfold LoCircuit.LoCircuit.value in V19319. simpl in V19319. rewrite T19448 T19447 in V19319.
 have [T19410 V19410]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85484 ltac:(do 6 right;by left))) Logic.eq_refl.
 change (TE.vtyp 19410%num te=Fuint 30) in T19410.
 have [T19327 V19327]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85485 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V19327.
 cbn [LoFirrtl.type_of_fexpr] in T19327,V19327. rewrite T19410 in T19327 V19327.
 change (TE.vtyp 19327%num te=Fuint 32) in T19327.
 change (Store.acc 19327%num s=C.fit (Fuint 32) (false::false::Store.acc 19410%num s)) in V19327.
 have [T19339 V19339]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85523 ltac:(do 8 right;by left))) Logic.eq_refl.
 change (TE.vtyp 19339%num te=Fuint 62) in T19339.
 have [T19333 V19333]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85524 ltac:(do 9 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V19333.
 cbn [LoFirrtl.type_of_fexpr] in T19333,V19333. rewrite T19339 in T19333 V19333.
 change (TE.vtyp 19333%num te=Fuint 64) in T19333.
 change (Store.acc 19333%num s=C.fit (Fuint 64) (false::false::Store.acc 19339%num s)) in V19333.
 have [T19326 V19326]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85527 ltac:(do 10 right;by left))) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T19326. rewrite T19333 T19313 in T19326. change (TE.vtyp 19326%num te=Fuint 64) in T19326.
 rewrite (value_mux64 (@Eref VarOrder.T 19334%num) (@Eref VarOrder.T 19333%num) (@Eref VarOrder.T 19313%num) s te T19333 T19313) !value_ref in V19326. cbn [LoFirrtl.type_of_fexpr] in V19326. rewrite T19333 T19313 in V19326.
 have [T19318 V19318]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85530 ltac:(do 11 right;by left))) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T19318. rewrite T19327 T19326 in T19318. change (TE.vtyp 19318%num te=Fuint 64) in T19318.
 unfold LoCircuit.LoCircuit.value in V19318. simpl in V19318. rewrite T19327 T19326 in V19318.
 have [T19314 V19314]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85533 ltac:(do 12 right;by left))) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T19314. rewrite T19319 T19318 in T19314. change (TE.vtyp 19314%num te=Fuint 64) in T19314.
 rewrite (value_mux64 (@Eref VarOrder.T 19320%num) (@Eref VarOrder.T 19319%num) (@Eref VarOrder.T 19318%num) s te T19319 T19318) !value_ref in V19314. cbn [LoFirrtl.type_of_fexpr] in V19314. rewrite T19319 T19318 in V19314.
 have [_ [M _]]:=RFJointBits.raw snap 19339%num 19340%num 63 2 m19339.
 have [_ [S0 _]]:=RFJointBits.raw snap 19459%num 19460%num 63 2 m19459.
 rewrite /EventPortSources.EventPortSources.destination /reference.
 case:(is_zero (Store.acc 19152%num s))=>[[C0 [A B]]|[C0 [A B]]].
 - { rewrite V19314 C0 V19318 A V19326 B V19333 M.
   cbn iota.
   rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 /stripped ?fit_idempotent.
   try reflexivity.
   all: try match goal with |- ?G => idtac G end. }
 rewrite V19314 C0 V19319 A V19447 B V19454 S0.
 cbn iota.
   rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 /stripped ?fit_idempotent.
   try reflexivity.
   all: try match goal with |- ?G => idtac G end.

Qed.
End Snap.
Print Assumptions computed.
End CSRPortPCTrapReference.
