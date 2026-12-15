From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require ReferenceMemoryZeroStoreValues MscratchWriteOwnerZero MscratchWriteOwnerSignal FetchCacheResponseEnqueueClear CacheFakeWaitRespNextCause ActualBooleanAndFactors UIntBitwiseZero DUTFrontendPipelineBits.
Module CacheFakeWaitRespNoEnqueueCause.







Definition fields:seq(VarOrder.T*fgtyp):=[::(46588%num,Fuint 1);(46712%num,Fuint 1);(189%num,Fuint 1);(190%num,Fuint 1);(141%num,Fuint 1);(142%num,Fuint 1);(185%num,Fuint 1);(186%num,Fuint 1);(1339%num,Fuint 1);(1340%num,Fuint 1);(46592%num,Fuint 1);(46397%num,Fuint 1);(46398%num,Fuint 1);(46587%num,Fuint 1)].
Lemma initial_types:all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma type_frames:all(fun kv=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1)lo_module_0_stmts)fields=true.
Proof. vm_compute;reflexivity. Qed.
Definition positions:=[::59249;65020;15579;9552;15455;65006;58964;65032;59227;65008;58953;64536;15575;9553;15726;14656;9512;9513;9537;9538;58905;9539;13775;13975;59137;59138;59139;58904].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_59249;lo_module_0_stmt_65020;lo_module_0_stmt_15579;lo_module_0_stmt_9552;lo_module_0_stmt_15455;lo_module_0_stmt_65006;lo_module_0_stmt_58964;lo_module_0_stmt_65032;lo_module_0_stmt_59227;lo_module_0_stmt_65008;lo_module_0_stmt_58953;lo_module_0_stmt_64536;lo_module_0_stmt_15575;lo_module_0_stmt_9553;lo_module_0_stmt_15726;lo_module_0_stmt_14656;lo_module_0_stmt_9512;lo_module_0_stmt_9513;lo_module_0_stmt_9537;lo_module_0_stmt_9538;lo_module_0_stmt_58905;lo_module_0_stmt_9539;lo_module_0_stmt_13775;lo_module_0_stmt_13975;lo_module_0_stmt_59137;lo_module_0_stmt_59138;lo_module_0_stmt_59139;lo_module_0_stmt_58904].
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
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply pending;cbn[statements List.In];tauto.
Lemma band_right w1 w2 left right:is_zero right=true ->
 is_zero(LoFirrtl.ebinop_op Band(Fuint w1)(Fuint w2)left right)=true.
Proof. exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right w1 w2 left right). Qed.

Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma field_type id:List.In(id,Fuint 1)fields ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Frame:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in Initial. move/eqP:Initial=>Initial.
 exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view id(Fuint 1)Initial Frame).
Qed.
Ltac typed:=first[apply field_type;cbn[fields List.In];tauto|apply NutProof.CacheFakeProtocolFields.CacheFakeProtocolFields.field_type;cbn[NutProof.CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto].
Lemma bor_zero sink left right:
 TE.vtyp left(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->TE.vtyp right(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 is_zero(Store.acc left(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 is_zero(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>TL TR L R Node. have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite TL TR in Value.
 rewrite Value. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 change(is_zero(orB(zext 0(Store.acc left(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(zext 0(Store.acc right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))=true).
 by rewrite !zext0 UIntBitwiseZero.UIntBitwiseZero.or_zero_test L R.
Qed.
Lemma connection_true sink source:
 List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp sink(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Member Typed Word.
 have Same:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source 1 Member Typed.
 rewrite Word in Same. exact Same.
Qed.
Lemma active_word sink source:
 List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp sink(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->is_zero(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Member Typed Active.
 have[b Word]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view sink source Member Typed.
 destruct b;first exact Word. by rewrite Word in Active.
Qed.
Lemma ready_no_flush_source:
 is_zero(Store.acc 142%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 51613%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 46587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Ready QuietFlush.
 have Active:is_zero(Store.acc 46587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case Zero:(is_zero(Store.acc 46587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Z46588:=NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.connection_zero view 46588%num 46587%num Zero(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 46588%num(@Eref VarOrder.T 46587%num)ltac:(member)).
 have[T51613 E51613]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 51613%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51613%num((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (46599%num))))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 51613%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T51613.
 have Z51590:=bor_zero 51590%num 46588%num 51613%num ltac:(typed)T51613 Z46588 QuietFlush
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51590%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 46588%num)(@Eref VarOrder.T 51613%num))ltac:(member)).
 have Z46712:=NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.connection_zero view 46712%num 51590%num Z51590(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 46712%num(@Eref VarOrder.T 51590%num)ltac:(member)).
 have Z189:=NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.connection_zero view 189%num 46712%num Z46712(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 189%num(@Eref VarOrder.T 46712%num)ltac:(member)).
 have Z190:=NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.connection_zero view 190%num 189%num Z189(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 190%num(@Eref VarOrder.T 189%num)ltac:(member)).
 have Z141:=NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.connection_zero view 141%num 190%num Z190(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 141%num(@Eref VarOrder.T 190%num)ltac:(member)).
 have Z142:=NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.connection_zero view 142%num 141%num Z141(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 142%num(@Eref VarOrder.T 141%num)ltac:(member)).
 by rewrite Ready in Z142. }
 exact(active_word 46587%num 47774%num ltac:(member)ltac:(typed)Active).
Qed.
Lemma response_no_flush_valid:
 is_zero(Store.acc 185%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 51613%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 46398%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Response QuietFlush.
 have Word185:=active_word 185%num 5596%num ltac:(member)ltac:(typed)Response.
 have Word186:=connection_true 186%num 185%num ltac:(member)ltac:(typed)Word185.
 (* The apparent MMU fault arm is physically tied off, independently of VM. *)
 have[word[Value Sink]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 161%num(@Econst VarOrder.T(Fuint 1)[::false])ltac:(member).
 change(Some[::false]=Some word)in Value. have Word:=Some_inj Value.
 have Z161:is_zero(Store.acc 161%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite Sink -Word. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. reflexivity. }
 have Z162:=NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.connection_zero view 162%num 161%num Z161(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 162%num(@Eref VarOrder.T 161%num)ltac:(member)).
 have Z5843:=FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.node_band_right view 5843%num 5844%num 162%num 1 1
 ltac:(cbn[FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.statements List.In];tauto)
 (FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.type5844 view)
 (FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.field_type view 162%num ltac:(cbn[FetchCacheResponseEnqueueClear.FetchCacheResponseEnqueueClear.fields List.In];tauto))Z162.
 have[T5801 E5801]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5801%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5801%num((@Emux VarOrder.T (@Eref VarOrder.T (5843%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (186%num))))ltac:(member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E5801. cbn[LoFirrtl.type_of_fexpr]in E5801.
 rewrite(field_type 186%num ltac:(cbn[fields List.In];tauto))Z5843 Word186 in E5801.
 change(Store.acc 5801%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in E5801.
 have Word1339:=connection_true 1339%num 5801%num ltac:(member)ltac:(typed)E5801.
 have Word1340:=connection_true 1340%num 1339%num ltac:(member)ltac:(typed)Word1339.
 have Word46592:=connection_true 46592%num 1340%num ltac:(member)ltac:(typed)Word1340.
 have[T51613 E51613]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 51613%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51613%num((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (46599%num))))ltac:(member))Logic.eq_refl.
 have[T51596 E51596]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 51596%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51596%num((@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (46599%num))))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 51596%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T51596.
 have Same:Store.acc 51596%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 51613%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)by rewrite E51596 E51613.
 have Z51596:is_zero(Store.acc 51596%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Same.
 have[b Word51596]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.node_bit view 51596%num(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 46599%num))ltac:(member)T51596.
 have Off51596:Store.acc 51596%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { destruct b;last exact Word51596. by rewrite Word51596 in Z51596. }
 have[T51595 E51595]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 51595%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51595%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51596%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 51595%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T51595.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E51595. cbn[LoFirrtl.type_of_fexpr]in E51595.
 rewrite T51596 Off51596 in E51595.
 change(Store.acc 51595%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in E51595.
 have[T51589 E51589]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 51589%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51589%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46592%num)) (@Eref VarOrder.T (51595%num))))ltac:(member))Logic.eq_refl.
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E51589. cbn[LoFirrtl.type_of_fexpr]in E51589.
 rewrite(field_type 46592%num ltac:(cbn[fields List.In];tauto))T51595 Word46592 E51595 in E51589.
 change(Store.acc 51589%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in E51589.
 have Word46397:=connection_true 46397%num 51589%num ltac:(member)ltac:(typed)E51589.
 have Word46398:=connection_true 46398%num 46397%num ltac:(member)ltac:(typed)Word46397.
 exact Word46398.
Qed.
Theorem actual_cause:
 Store.acc 5591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 5 ->
 Store.acc 5591%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 3 ->
 is_zero(Store.acc 48096%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 157%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/
 is_zero(Store.acc 5587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/
 is_zero(Store.acc 5585%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/
 is_zero(Store.acc 51613%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>State NextIdle NoEnqueue.
 have[Reset|Done]:=CacheFakeWaitRespNextCause.CacheFakeWaitRespNextCause.actual_cause view State NextIdle;first by left.
 right. case Need:(is_zero(Store.acc 5587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last by left.
 right. case Already:(is_zero(Store.acc 5585%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last by left.
 right. case Flush:(is_zero(Store.acc 51613%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 exfalso.
 have[T5662 E5662]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5662%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5662%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (142%num)) (@Eref VarOrder.T (185%num))))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T5662. rewrite(field_type 142%num ltac:(cbn[fields List.In];tauto))(field_type 185%num ltac:(cbn[fields List.In];tauto))in T5662.
 have[T5661 E5661]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5661%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5661%num((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5662%num)) (@Eref VarOrder.T (5587%num))))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T5661. rewrite T5662(NutProof.CacheFakeProtocolFields.CacheFakeProtocolFields.field_type view 5587%num(Fuint 1)ltac:(cbn[NutProof.CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto))in T5661.
 have Active5662:is_zero(Store.acc 5662%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case Zero:(is_zero(Store.acc 5662%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
   have Z5661:=bor_zero 5661%num 5662%num 5587%num T5662 ltac:(typed)Zero Need
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5661%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 5662%num)(@Eref VarOrder.T 5587%num))ltac:(member)).
   have Z5660:=bor_zero 5660%num 5661%num 5585%num T5661 ltac:(typed)Z5661 Already
   (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5660%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 5661%num)(@Eref VarOrder.T 5585%num))ltac:(member)).
   by rewrite Done in Z5660. }
 have[Ready Response]:=ActualBooleanAndFactors.ActualBooleanAndFactors.active_factors view 5662%num 142%num 185%num ltac:(typed)ltac:(typed)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5662%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 142%num)(@Eref VarOrder.T 185%num))ltac:(member))Active5662.
 have Source:=ready_no_flush_source Ready Flush.
 have Valid:=response_no_flush_valid Response Flush.
 have[T48260 E48260]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 48260%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 48260%num((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46587%num)) (@Eref VarOrder.T (46398%num))))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T48260,E48260.
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in E48260. cbn[LoFirrtl.type_of_fexpr]in E48260.
 rewrite(field_type 46587%num ltac:(cbn[fields List.In];tauto))(field_type 46398%num ltac:(cbn[fields List.In];tauto))Source Valid in E48260.
 rewrite(field_type 46587%num ltac:(cbn[fields List.In];tauto))(field_type 46398%num ltac:(cbn[fields List.In];tauto))in T48260.
 change(Store.acc 48260%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in E48260.
 have[T48096 E48096]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 48096%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 48096%num((@Eref VarOrder.T (48260%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in E48096. rewrite T48260 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E48260 in E48096.
 change(Store.acc 48096%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in E48096.
 by rewrite E48096 in NoEnqueue.
Qed.
End Actual.
Print Assumptions actual_cause.
End CacheFakeWaitRespNoEnqueueCause.
