From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ReferenceAddPathTypeMembers ValueFlowCertificates ValueFlowTypedTargets.
From NutProof Require ReferenceImmediateMuxSemantics.
Module CacheFakePendingFlagControl.
Inductive state := Idle | MemReq | MemResp | MMIOReq | MMIOResp | WaitResp | Invalid6 | Invalid7.
Definition code s := match s with Idle=>0|MemReq=>1|MemResp=>2|MMIOReq=>3|MMIOResp=>4|WaitResp=>5|Invalid6=>6|Invalid7=>7 end.
Definition word s := from_nat 3(code s).
Definition is_idle s := match s with Idle=>true|_=>false end.
Definition response s need := match s with WaitResp=>~~need|_=>false end.
Definition outgoing s need ready := response s need && ready.
Definition next_need s need flush:=if is_idle s then false else flush||need.
Definition next_already s already valid ready:=if is_idle s then false else(ready&&valid)||already.
Definition nodes : seq LoCircuit.LoCircuit.stmt := [::(@Snode VarOrder.T (5680%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (140%num))));(@Snode VarOrder.T (5679%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (5591%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false])));(@Snode VarOrder.T (5678%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5680%num)) (@Eref VarOrder.T (5679%num))));(@Snode VarOrder.T (5675%num) (@Emux VarOrder.T (@Eref VarOrder.T (5678%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (5587%num))));(@Snode VarOrder.T (5677%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5591%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false])));(@Snode VarOrder.T (5676%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5677%num)) (@Eref VarOrder.T (5587%num))));(@Snode VarOrder.T (5586%num) (@Emux VarOrder.T (@Eref VarOrder.T (5676%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5675%num))));(@Snode VarOrder.T (5674%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (142%num)) (@Eref VarOrder.T (185%num))));(@Snode VarOrder.T (5645%num) (@Emux VarOrder.T (@Eref VarOrder.T (5674%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (5585%num))));(@Snode VarOrder.T (5644%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (5591%num))));(@Snode VarOrder.T (5584%num) (@Emux VarOrder.T (@Eref VarOrder.T (5644%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (5645%num))))].
Definition positions : seq nat := [::59106;59107;59108;59109;59110;59111;59112;59113;59115;59116;59146].
Definition source_at position := reference_type_position_statement (Nat.div position 128,Nat.modulo position 128).
Lemma rows : nodes=map source_at positions. Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all(fun p=>ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position (Nat.div p 128,Nat.modulo p 128))positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma are_nodes : all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true. Proof. reflexivity. Qed.

Definition frontier s already need flush (flush_high valid ready:bool):seq(VarOrder.T*(fgtyp*bits)):=[::
 (5591%num,(Fuint 3,word s));(5585%num,(Fuint 1,[::already]));(5587%num,(Fuint 1,[::need]));
 (140%num,(Fuint 2,[::flush;flush_high]));(142%num,(Fuint 1,[::ready]));(185%num,(Fuint 1,[::valid]))].
Definition targets s already need flush (flush_high valid ready:bool):seq(VarOrder.T*(fgtyp*bits)):=[::
 (5586%num,(Fuint 1,[::next_need s need flush]));
 (5584%num,(Fuint 1,[::next_already s already valid ready]))].
Lemma certificate s already need flush flush_high valid ready:
 all(fun target=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2(ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier s already need flush flush_high valid ready)nodes))(targets s already need flush flush_high valid ready)=true.
Proof. destruct s,already,need,flush,flush_high,valid,ready;vm_compute;reflexivity. Qed.
Local Opaque ValueFlowCertificates.ValueFlowCertificates.run_value_flow ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Lemma equations {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof. apply List.Forall_forall. move=> st Member. have Node:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ are_nodes Member.
 rewrite rows in Member. apply List.in_map_iff in Member as[p[Same Member]]. have Valid:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 destruct st;try discriminate. apply(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (Nat.div p 128,Nat.modulo p 128) _ _ Same Valid). Qed.
Theorem actual_control {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) s already need flush flush_high valid ready id typ value :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier s already need flush flush_high valid ready) ->
 List.In(id,(typ,value))(targets s already need flush flush_high valid ready) ->
 TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ /\Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=value.
Proof. intros Frontier Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate s already need flush flush_high valid ready)Member.
 exact(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound (frontier s already need flush flush_high valid ready)nodes id typ value choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)Frontier(equations view)Check).
Qed.
Print Assumptions actual_control.
End CacheFakePendingFlagControl.
