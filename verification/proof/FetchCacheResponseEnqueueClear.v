From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require ReferenceMemoryZeroStoreValues MscratchWriteOwnerZero MscratchWriteOwnerSignal CacheNoCaptureIdleStep.
Module FetchCacheResponseEnqueueClear.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Z:=ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.
Module W:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Module Signal:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.
Definition fields:seq(VarOrder.T*fgtyp):=[::(162%num,Fuint 1);(5842%num,Fuint 1);(46587%num,Fuint 1);(46398%num,Fuint 1)].
Lemma initial_types:all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma type_frames:all(fun kv=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1)lo_module_0_stmts)fields=true.
Proof. vm_compute;reflexivity. Qed.
Definition positions := [::59249;65020;58904;58905;65008;58953;64536;15575;9539;9553;15726;13775;13975;58866;58867;58868;58903].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_59249;lo_module_0_stmt_65020;lo_module_0_stmt_58904;lo_module_0_stmt_58905;lo_module_0_stmt_65008;lo_module_0_stmt_58953;lo_module_0_stmt_64536;lo_module_0_stmt_15575;lo_module_0_stmt_9539;lo_module_0_stmt_9553;lo_module_0_stmt_15726;lo_module_0_stmt_13775;lo_module_0_stmt_13975;lo_module_0_stmt_58866;lo_module_0_stmt_58867;lo_module_0_stmt_58868;lo_module_0_stmt_58903].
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
Print Assumptions pending.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply pending;cbn[statements List.In];tauto.
Lemma band_right w1 w2 left right:is_zero right=true ->
 is_zero(LoFirrtl.ebinop_op Band(Fuint w1)(Fuint w2)left right)=true.
Proof. exact(W.zero_band_uint_right w1 w2 left right). Qed.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma field_type id:List.In(id,Fuint 1)fields ->TE.vtyp id(V.view_types view)=Fuint 1.
Proof.
 move=>Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Frame:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in Initial. move/eqP:Initial=>Initial.
 exact(A.lane_type_from_frame view id(Fuint 1)Initial Frame).
Qed.
Lemma type5844:TE.vtyp 5844%num(V.view_types view)=Fuint 1.
Proof.
 have[T5867 _]:=P.node_legacy choices phase[::]_ _ 5867%num _
 (V.view_nodes view 5867%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 5868%num)(@Econst VarOrder.T(Fuint 4)[::false;false;false;true]))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 5867%num(V.view_types view)=Fuint 1)in T5867.
 have[T5866 _]:=P.node_legacy choices phase[::]_ _ 5866%num _
 (V.view_nodes view 5866%num(@Eprim_binop VarOrder.T(Bcomp Blt)(@Eref VarOrder.T 168%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 5866%num(V.view_types view)=Fuint 1)in T5866.
 have[T5845 _]:=P.node_legacy choices phase[::]_ _ 5845%num _
 (V.view_nodes view 5845%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 5867%num)(@Eref VarOrder.T 5866%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T5845. rewrite T5867 T5866 in T5845.
 have[T5844 _]:=P.node_legacy choices phase[::]_ _ 5844%num _
 (V.view_nodes view 5844%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 5842%num)(@Eref VarOrder.T 5845%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T5844.
 by rewrite(field_type 5842%num ltac:(cbn[fields List.In];tauto))T5845 in T5844.
Qed.
Lemma node_band_right sink left right lw rw:
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T left)(@Eref VarOrder.T right)))statements ->
 TE.vtyp left(V.view_types view)=Fuint lw ->TE.vtyp right(V.view_types view)=Fuint rw ->
 is_zero(Store.acc right(A.lane_store view))=true ->is_zero(Store.acc sink(A.lane_store view))=true.
Proof.
 move=>Member LeftType RightType Zero.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _(V.view_nodes view sink _ (pending _ Member))Logic.eq_refl.
 rewrite value_binary !P.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LeftType RightType in Value.
 rewrite Value. apply W.zero_fit. exact(band_right _ _ _ _ Zero).
Qed.
(* Input162 is actually wired false. This is a model fact, not an assumed
   absence of faults or a translation/privilege restriction. *)
Theorem cache_response_clear_no_enqueue:
 is_zero(Store.acc 185%num(A.lane_store view))=true ->
 is_zero(Store.acc 46398%num(A.lane_store view))=true /\
 is_zero(Store.acc 48096%num(A.lane_store view))=true.
Proof.
 move=>Response.
 have[word[Value Sink]]:=V.view_connections view 161%num(@Econst VarOrder.T(Fuint 1)[::false])ltac:(member).
 change(Some[::false]=Some word)in Value. have Word:=Some_inj Value.
 have Z161:is_zero(Store.acc 161%num(A.lane_store view))=true.
 { rewrite Sink -Word. apply W.zero_fit. reflexivity. }
 have Z162:=Z.connection_zero view 162%num 161%num Z161
 (V.view_connections view 162%num(@Eref VarOrder.T 161%num)ltac:(member)).
 have Z5843:=node_band_right 5843%num 5844%num 162%num 1 1 ltac:(cbn[statements List.In];tauto)type5844 ltac:(apply field_type;cbn[fields List.In];tauto)Z162.
 have Z186:=Z.connection_zero view 186%num 185%num Response
 (V.view_connections view 186%num(@Eref VarOrder.T 185%num)ltac:(member)).
 (* The selected false arm is a ref; the unselected true arm is a literal,
    so use the actual mux equation rather than a two-ref surrogate. *)
 have[_ Mux]:=P.node_legacy choices phase[::]_ _ 5801%num _
 (V.view_nodes view 5801%num(@Emux VarOrder.T(@Eref VarOrder.T 5843%num)(@Econst VarOrder.T(Fuint 1)[::true])(@Eref VarOrder.T 186%num))ltac:(member))Logic.eq_refl.
 have Clear5801:is_zero(Store.acc 5801%num(A.lane_store view))=true.
 { rewrite Mux. apply W.zero_fit. rewrite P.value_mux !P.value_ref Z5843.
   cbn[LoFirrtl.type_of_fexpr]. destruct(TE.vtyp 186%num(V.view_types view));try reflexivity.
   exact(W.zero_zext _ _ Z186). }
 have Z1339:=Z.connection_zero view 1339%num 5801%num Clear5801 (V.view_connections view 1339%num(@Eref VarOrder.T 5801%num)ltac:(member)).
 have Z1340:=Z.connection_zero view 1340%num 1339%num Z1339 (V.view_connections view 1340%num(@Eref VarOrder.T 1339%num)ltac:(member)).
 have Z46592:=Z.connection_zero view 46592%num 1340%num Z1340 (V.view_connections view 46592%num(@Eref VarOrder.T 1340%num)ltac:(member)).
 have Z51589:=Signal.node_band_zero_left view 51589%num 46592%num 51595%num ltac:(member)Z46592.
 have Z46397:=Z.connection_zero view 46397%num 51589%num Z51589
 (V.view_connections view 46397%num(@Eref VarOrder.T 51589%num)ltac:(member)).
 have Z46398:=Z.connection_zero view 46398%num 46397%num Z46397
 (V.view_connections view 46398%num(@Eref VarOrder.T 46397%num)ltac:(member)).
 have Z48260:=node_band_right 48260%num 46587%num 46398%num 1 1 ltac:(cbn[statements List.In];tauto)ltac:(apply field_type;cbn[fields List.In];tauto)ltac:(apply field_type;cbn[fields List.In];tauto)Z46398.
 have Z48096:=Z.ref_zero view 48096%num 48260%num Z48260
 (V.view_nodes view 48096%num(@Eref VarOrder.T 48260%num)ltac:(member)).
 exact(conj Z46398 Z48096).
Qed.
Theorem idle_no_enqueue:
 Store.acc 5591%num(A.lane_store view)=zeros 3 ->
 is_zero(Store.acc 48096%num(A.lane_store view))=true.
Proof.
 move=>Idle. exact(proj2(cache_response_clear_no_enqueue(CacheNoCaptureIdleStep.CacheNoCaptureIdleStep.idle_response_clear view Idle))).
Qed.
End Actual.
Print Assumptions cache_response_clear_no_enqueue.
Print Assumptions idle_no_enqueue.
End FetchCacheResponseEnqueueClear.
