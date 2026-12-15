From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require ReferenceMemoryZeroStoreValues MscratchWriteOwnerZero MscratchWriteOwnerSignal CacheNoCaptureIdleStep FetchCacheResponseEnqueueClear CacheFakeProtocolFields CacheFakeProtocolBindings CacheFakeProtocolInitialization DUTFrontendPipelineBits ActualBooleanAndFactors EXMemoryReportExecutionAncestor.
Module FetchCacheEnqueueIdle.








Definition fields:seq(VarOrder.T*fgtyp):=[::(46588%num,Fuint 1);(46712%num,Fuint 1);(189%num,Fuint 1);(190%num,Fuint 1);(141%num,Fuint 1)].
Lemma initial_types:all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma type_frames:all(fun kv=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1)lo_module_0_stmts)fields=true.
Proof. vm_compute;reflexivity. Qed.
Definition positions := [::14656;13975;13775;9513;9512;59164;59165;59166;59116;59123;59126;59129;59132;59136;59137;59138;59139;59140;59141;59142;59143;59144;59145;59147;15579;9552;15455;65006;58964;65032;59227].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_14656;lo_module_0_stmt_13975;lo_module_0_stmt_13775;lo_module_0_stmt_9513;lo_module_0_stmt_9512;lo_module_0_stmt_59164;lo_module_0_stmt_59165;lo_module_0_stmt_59166;lo_module_0_stmt_59116;lo_module_0_stmt_59123;lo_module_0_stmt_59126;lo_module_0_stmt_59129;lo_module_0_stmt_59132;lo_module_0_stmt_59136;lo_module_0_stmt_59137;lo_module_0_stmt_59138;lo_module_0_stmt_59139;lo_module_0_stmt_59140;lo_module_0_stmt_59141;lo_module_0_stmt_59142;lo_module_0_stmt_59143;lo_module_0_stmt_59144;lo_module_0_stmt_59145;lo_module_0_stmt_59147;lo_module_0_stmt_15579;lo_module_0_stmt_9552;lo_module_0_stmt_15455;lo_module_0_stmt_65006;lo_module_0_stmt_58964;lo_module_0_stmt_65032;lo_module_0_stmt_59227].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun n => n < size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply pending;cbn[statements List.In];tauto.
Lemma band_right w1 w2 left right:is_zero right=true ->
 is_zero(LoFirrtl.ebinop_op Band(Fuint w1)(Fuint w2)left right)=true.
Proof. exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right w1 w2 left right). Qed.


Lemma or_true word:LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.ebinop_op Bor(Fuint 1)(Fuint 1)[::true]word)=[::true].
Proof. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. change(low 1(orB(zext 0[::true])(zext 0 word))=[::true]). rewrite !zext0. destruct word as[|b rest];first reflexivity. rewrite orB_cons low_cons low0. by destruct b. Qed.
Lemma mux_zero condition left right store te:
 (is_zero(LoCircuit.LoCircuit.value condition store te)=false /\is_zero(LoCircuit.LoCircuit.value left store te)=true) \/
 (is_zero(LoCircuit.LoCircuit.value condition store te)=true /\is_zero(LoCircuit.LoCircuit.value right store te)=true) ->
 is_zero(LoCircuit.LoCircuit.value(@Emux VarOrder.T condition left right)store te)=true.
Proof.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux. move=>[[Guard Zero]|[Guard Zero]];
 destruct(LoFirrtl.type_of_fexpr left te), (LoFirrtl.type_of_fexpr right te);
 cbn;try reflexivity;rewrite Guard /=;
 first[exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Zero)|exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ Zero)].
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma field_type id:List.In(id,Fuint 1)fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Frame:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in Initial. move/eqP:Initial=>Initial.
 exact(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view id(Fuint 1)Initial Frame).
Qed.
Ltac known_type:=first[apply field_type;cbn[fields List.In];tauto|apply CacheFakeProtocolFields.CacheFakeProtocolFields.field_type;cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto|apply FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.field_type;cbn[FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.fields List.In];tauto].
Theorem enqueue_ready:
 is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 142%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 is_zero(Store.acc 185%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Enqueue.
 have Active48260:is_zero(Store.acc 48260%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case Zero:(is_zero(Store.acc 48260%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
   have Off:=ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.ref_zero view 48096%num 48260%num Zero (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 48096%num(@Eref VarOrder.T 48260%num)ltac:(member)).
   by rewrite Enqueue in Off. }
 have[T48260 E48260]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 48260%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 48260%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46587%num)) (@Eref VarOrder.T (46398%num))))ltac:(member))Logic.eq_refl.

 have[Ready _]:=ActualBooleanAndFactors.ActualBooleanAndFactors.active_factors view 48260%num 46587%num 46398%num ltac:(known_type)ltac:(known_type)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 48260%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 46587%num)(@Eref VarOrder.T 46398%num))ltac:(member))Active48260.
 have SourceWord:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46587%num 47774%num 1 ltac:(member)ltac:(known_type).
 have SourceWidth:size(Store.acc 46587%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite SourceWord ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have SourceTrue:Store.acc 46587%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { have[b Word]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.width_one_bit _ SourceWidth.
   destruct b;first exact Word. by rewrite Word in Ready. }
 have Word46588:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46588%num 46587%num 1 ltac:(member)ltac:(known_type).
 rewrite SourceTrue in Word46588. change(Store.acc 46588%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Word46588.
 have[T51613 E51613]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 51613%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51613%num((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (46599%num))))ltac:(member))Logic.eq_refl.
 have[T51590 E51590]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 51590%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51590%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46588%num)) (@Eref VarOrder.T (51613%num))))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 51613%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T51613.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E51590. cbn[LoFirrtl.type_of_fexpr]in E51590.
 rewrite(field_type 46588%num ltac:(cbn[fields List.In];tauto))T51613 Word46588 or_true in E51590.
 have Word46712:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46712%num 51590%num 1 ltac:(member)ltac:(known_type).
 rewrite E51590 in Word46712. change(Store.acc 46712%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Word46712.
 have Word189:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 189%num 46712%num 1 ltac:(member)ltac:(known_type).
 rewrite Word46712 in Word189. change(Store.acc 189%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Word189.
 have Word190:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 190%num 189%num 1 ltac:(member)ltac:(known_type).
 rewrite Word189 in Word190. change(Store.acc 190%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Word190.
 have Word141:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 141%num 190%num 1 ltac:(member)ltac:(known_type).
 rewrite Word190 in Word141. change(Store.acc 141%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Word141.
 have Word142:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 142%num 141%num 1 ltac:(member)ltac:(known_type).
 rewrite Word141 in Word142. change(Store.acc 142%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Word142.
 split;first exact Word142.
 case Zero:(is_zero(Store.acc 185%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have[_ Off]:=FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.cache_response_clear_no_enqueue view Zero.
 by rewrite Enqueue in Off.
Qed.
Theorem enqueue_comparisons:
 is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 5644%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 5648%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 5651%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 5654%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 5657%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 5659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Enqueue. have[_ Response]:=enqueue_ready Enqueue.
 have Active5596:is_zero(Store.acc 5596%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case Zero:(is_zero(Store.acc 5596%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
   have Off:=ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.connection_zero view 185%num 5596%num Zero (ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 185%num(@Eref VarOrder.T 5596%num)ltac:(member)).
   by rewrite Response in Off. }
 have[T5636 E5636]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5636%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5636%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5591%num)) (@Econst VarOrder.T (Fuint 3) [:: true; false; true])))ltac:(member))Logic.eq_refl.
 have[T5635 E5635]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5635%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5635%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5587%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 5636%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T5636.
 change(TE.vtyp 5635%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T5635.
 have[Active _]:=ActualBooleanAndFactors.ActualBooleanAndFactors.active_factors view 5596%num 5636%num 5635%num T5636 T5635
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5596%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 5636%num)(@Eref VarOrder.T 5635%num))ltac:(member))Active5596.
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E5636. cbn[LoFirrtl.type_of_fexpr]in E5636.
 rewrite(CacheFakeProtocolFields.CacheFakeProtocolFields.field_type view 5591%num(Fuint 3)ltac:(cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto))in E5636.
 pose stateword:=Store.acc 5591%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
 pose pad:=maxn(size stateword)3.
 change(Store.acc 5636%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(zext(pad-size stateword)stateword==zext(pad-3)[::true;false;true])])in E5636.
 have Equal:zext(pad-size stateword)stateword=zext(pad-3)[::true;false;true].
 { case Match:(zext(pad-size stateword)stateword==zext(pad-3)[::true;false;true]);first exact(eqP Match).
   by rewrite E5636 Match in Active. }
 have[T5644 E5644]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5644%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5644%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (5591%num))))ltac:(member))Logic.eq_refl.
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E5644. cbn[LoFirrtl.type_of_fexpr]in E5644.
 rewrite(CacheFakeProtocolFields.CacheFakeProtocolFields.field_type view 5591%num(Fuint 3)ltac:(cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto))in E5644.
 change(Store.acc 5644%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(zext(maxn 3(size stateword)-3)[:: false; false; false]==zext(maxn 3(size stateword)-size stateword)stateword)])in E5644.
 rewrite(maxnC 3(size stateword))-/(pad)Equal in E5644.
 change(Store.acc 5644%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in E5644.
 have[T5648 E5648]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5648%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5648%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; false]) (@Eref VarOrder.T (5591%num))))ltac:(member))Logic.eq_refl.
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E5648. cbn[LoFirrtl.type_of_fexpr]in E5648.
 rewrite(CacheFakeProtocolFields.CacheFakeProtocolFields.field_type view 5591%num(Fuint 3)ltac:(cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto))in E5648.
 change(Store.acc 5648%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(zext(maxn 3(size stateword)-3)[:: true; false; false]==zext(maxn 3(size stateword)-size stateword)stateword)])in E5648.
 rewrite(maxnC 3(size stateword))-/(pad)Equal in E5648.
 change(Store.acc 5648%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in E5648.
 have[T5651 E5651]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5651%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5651%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; false]) (@Eref VarOrder.T (5591%num))))ltac:(member))Logic.eq_refl.
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E5651. cbn[LoFirrtl.type_of_fexpr]in E5651.
 rewrite(CacheFakeProtocolFields.CacheFakeProtocolFields.field_type view 5591%num(Fuint 3)ltac:(cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto))in E5651.
 change(Store.acc 5651%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(zext(maxn 3(size stateword)-3)[:: false; true; false]==zext(maxn 3(size stateword)-size stateword)stateword)])in E5651.
 rewrite(maxnC 3(size stateword))-/(pad)Equal in E5651.
 change(Store.acc 5651%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in E5651.
 have[T5654 E5654]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5654%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5654%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; true; false]) (@Eref VarOrder.T (5591%num))))ltac:(member))Logic.eq_refl.
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E5654. cbn[LoFirrtl.type_of_fexpr]in E5654.
 rewrite(CacheFakeProtocolFields.CacheFakeProtocolFields.field_type view 5591%num(Fuint 3)ltac:(cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto))in E5654.
 change(Store.acc 5654%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(zext(maxn 3(size stateword)-3)[:: true; true; false]==zext(maxn 3(size stateword)-size stateword)stateword)])in E5654.
 rewrite(maxnC 3(size stateword))-/(pad)Equal in E5654.
 change(Store.acc 5654%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in E5654.
 have[T5657 E5657]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5657%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5657%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (5591%num))))ltac:(member))Logic.eq_refl.
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E5657. cbn[LoFirrtl.type_of_fexpr]in E5657.
 rewrite(CacheFakeProtocolFields.CacheFakeProtocolFields.field_type view 5591%num(Fuint 3)ltac:(cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto))in E5657.
 change(Store.acc 5657%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(zext(maxn 3(size stateword)-3)[:: false; false; true]==zext(maxn 3(size stateword)-size stateword)stateword)])in E5657.
 rewrite(maxnC 3(size stateword))-/(pad)Equal in E5657.
 change(Store.acc 5657%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in E5657.
 have[T5659 E5659]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5659%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5659%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (5591%num))))ltac:(member))Logic.eq_refl.
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E5659. cbn[LoFirrtl.type_of_fexpr]in E5659.
 rewrite(CacheFakeProtocolFields.CacheFakeProtocolFields.field_type view 5591%num(Fuint 3)ltac:(cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto))in E5659.
 change(Store.acc 5659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(zext(maxn 3(size stateword)-3)[:: true; false; true]==zext(maxn 3(size stateword)-size stateword)stateword)])in E5659.
 rewrite(maxnC 3(size stateword))-/(pad)Equal in E5659.
 rewrite eqxx in E5659.
 exact(conj E5644(conj E5648(conj E5651(conj E5654(conj E5657 E5659))))).
Qed.
Theorem enqueue_next_idle:
 is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 5591%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 3.
Proof.
 move=>Enqueue. have[Ready Response]:=enqueue_ready Enqueue.
 have[Z5644[Z5648[Z5651[Z5654[Z5657 A5659]]]]]:=enqueue_comparisons Enqueue.
 have T185:=CacheFakeProtocolFields.CacheFakeProtocolFields.field_type view 185%num(Fuint 1)ltac:(cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto).
 have[b Word185]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 185%num 5596%num ltac:(member)T185.
 have ResponseWord:Store.acc 185%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { destruct b;first exact Word185. by rewrite Word185 in Response. }
 have[T5662 E5662]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5662%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5662%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (142%num)) (@Eref VarOrder.T (185%num))))ltac:(member))Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E5662. cbn[LoFirrtl.type_of_fexpr]in E5662.
 rewrite(CacheFakeProtocolFields.CacheFakeProtocolFields.field_type view 142%num(Fuint 1)ltac:(cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto))T185 Ready ResponseWord in E5662.
 change(Store.acc 5662%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in E5662.
 cbn[LoFirrtl.type_of_fexpr]in T5662.
 rewrite(CacheFakeProtocolFields.CacheFakeProtocolFields.field_type view 142%num(Fuint 1)ltac:(cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto))T185 in T5662.
 have[T5661 E5661]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5661%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5661%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5662%num)) (@Eref VarOrder.T (5587%num))))ltac:(member))Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E5661. cbn[LoFirrtl.type_of_fexpr]in T5661,E5661.
 rewrite T5662(CacheFakeProtocolFields.CacheFakeProtocolFields.field_type view 5587%num(Fuint 1)ltac:(cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto))in T5661,E5661.
 rewrite E5662 or_true in E5661.
 have[T5660 E5660]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5660%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5660%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5661%num)) (@Eref VarOrder.T (5585%num))))ltac:(member))Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E5660. cbn[LoFirrtl.type_of_fexpr]in T5660,E5660.
 rewrite T5661(CacheFakeProtocolFields.CacheFakeProtocolFields.field_type view 5585%num(Fuint 1)ltac:(cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto))in T5660,E5660.
 rewrite E5661 or_true in E5660.
 have[T5658 E5658]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5658%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5658%num((@Emux VarOrder.T (@Eref VarOrder.T (5660%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (5591%num))))ltac:(member))Logic.eq_refl.
 have Zero5658:is_zero(Store.acc 5658%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite E5658. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. apply mux_zero.
   left. split;by rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?E5660. }
 have Zero5655:=ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.mux_zero view 5655%num 5659%num 5658%num 5591%num ltac:(rewrite A5659;exact Zero5658)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5655%num(@Emux VarOrder.T(@Eref VarOrder.T 5659%num)(@Eref VarOrder.T 5658%num)(@Eref VarOrder.T 5591%num))ltac:(member)).
 have Zero5652:=ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.mux_zero view 5652%num 5657%num 5656%num 5655%num ltac:(rewrite Z5657;exact Zero5655)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5652%num(@Emux VarOrder.T(@Eref VarOrder.T 5657%num)(@Eref VarOrder.T 5656%num)(@Eref VarOrder.T 5655%num))ltac:(member)).
 have Zero5649:=ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.mux_zero view 5649%num 5654%num 5653%num 5652%num ltac:(rewrite Z5654;exact Zero5652)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5649%num(@Emux VarOrder.T(@Eref VarOrder.T 5654%num)(@Eref VarOrder.T 5653%num)(@Eref VarOrder.T 5652%num))ltac:(member)).
 have Zero5646:=ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.mux_zero view 5646%num 5651%num 5650%num 5649%num ltac:(rewrite Z5651;exact Zero5649)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5646%num(@Emux VarOrder.T(@Eref VarOrder.T 5651%num)(@Eref VarOrder.T 5650%num)(@Eref VarOrder.T 5649%num))ltac:(member)).
 have Zero5642:=ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.mux_zero view 5642%num 5648%num 5647%num 5646%num ltac:(rewrite Z5648;exact Zero5646)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5642%num(@Emux VarOrder.T(@Eref VarOrder.T 5648%num)(@Eref VarOrder.T 5647%num)(@Eref VarOrder.T 5646%num))ltac:(member)).
 have Zero5590:=ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.mux_zero view 5590%num 5644%num 5643%num 5642%num ltac:(rewrite Z5644;exact Zero5642)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5590%num(@Emux VarOrder.T(@Eref VarOrder.T 5644%num)(@Eref VarOrder.T 5643%num)(@Eref VarOrder.T 5642%num))ltac:(member)).
 have[word[Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view 5591%num 3 158%num
 CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_prefix CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_suffix CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_drive_prefix CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_drive_suffix CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_driver_body
 CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_split CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_drive_split CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_reg_member CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_before CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_after CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_drive_after.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_driver_body choices phase[::](LoFormalExpr.LoFormalExpr.ConnectionBody 5591%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl)in Value.
 have Word:=Some_inj Value.
 have Zero:is_zero(LoCircuit.LoCircuit.value CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_driver_body(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))=true.
 { unfold CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_driver_body. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
   cbn[LoFirrtl.type_of_fexpr].
   destruct(TE.vtyp 5590%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view));try reflexivity;
   case:(is_zero(Store.acc 157%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));
   first[exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Zero5590)|exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ Zero5590)|apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext;reflexivity|apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext;reflexivity]. }
 rewrite Next -Word ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (is_zero_zeros Zero)low_zeros. reflexivity.
Qed.
End Actual.
Theorem enqueue_link_idle choices initial whole before after:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=false ->
 Store.acc 5591%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after))=zeros 3.
Proof.
 move=>Link Enqueue.
 destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix Trace].
 cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of]in Enqueue|-*.
 have Next:=enqueue_next_idle v0 Enqueue.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 5591%num 3 158%num
 CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_prefix CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)
 CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_split CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_after CacheFakeProtocolInitialization.CacheFakeProtocolInitialization.state_pending_frame.
 by rewrite Carry Next.
Qed.
Print Assumptions enqueue_link_idle.
End FetchCacheEnqueueIdle.
