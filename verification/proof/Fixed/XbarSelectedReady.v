From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring
 XbarSelectedReadyBindings XbarArbiterChoiceBits XbarAcceptedSource NonzeroBand.
Module XbarSelectedReady.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Import CheckerRows.CheckerRows.
Lemma inner_path : chain S.table S.base regs 1 7198%num 7197%num [::95063].
Proof. vm_compute; reflexivity. Qed.
Lemma ready_path : chain S.table S.base regs 1 92%num 7289%num [::102833;95013;94958].
Proof. vm_compute; reflexivity. Qed.
Lemma true_bit b : is_zero [::b] = false -> b=true.
Proof. destruct b; vm_compute; intros H; [reflexivity|discriminate]. Qed.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=apply XbarSelectedReadyBindings.XbarSelectedReadyBindings.wire_type;unfold XbarSelectedReadyBindings.XbarSelectedReadyBindings.wires; repeat (first [left; reflexivity|right]).
Let T7276:TE.vtyp 7276%num(ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. typ. Qed.
Let T7258:TE.vtyp 7258%num(ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. typ. Qed.
Let T7198:TE.vtyp 7198%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T7268:TE.vtyp 7268%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T7241:TE.vtyp 7241%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T91:TE.vtyp 91%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T92:TE.vtyp 92%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let N7313:=ActualFlatEdgeView.view_nodes view 7313%num ((@Emux VarOrder.T (@Eref VarOrder.T (7210%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Econst VarOrder.T (Fuint 2) [:: true; true])))(XbarSelectedReadyBindings.XbarSelectedReadyBindings.statement_by_index 0(erefl true)).
Let N7312:=ActualFlatEdgeView.view_nodes view 7312%num ((@Emux VarOrder.T (@Eref VarOrder.T (7216%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (7313%num))))(XbarSelectedReadyBindings.XbarSelectedReadyBindings.statement_by_index 1(erefl true)).
Let N7311:=ActualFlatEdgeView.view_nodes view 7311%num ((@Emux VarOrder.T (@Eref VarOrder.T (7222%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (7312%num))))(XbarSelectedReadyBindings.XbarSelectedReadyBindings.statement_by_index 2(erefl true)).
Let N7310:=ActualFlatEdgeView.view_nodes view 7310%num ((@Eref VarOrder.T (7311%num)))(XbarSelectedReadyBindings.XbarSelectedReadyBindings.statement_by_index 3(erefl true)).
Let N7279:=ActualFlatEdgeView.view_nodes view 7279%num ((@Emux VarOrder.T (@Eref VarOrder.T (7299%num)) (@Eref VarOrder.T (7276%num)) (@Eref VarOrder.T (7310%num))))(XbarSelectedReadyBindings.XbarSelectedReadyBindings.statement_by_index 4(erefl true)).
Let N7307:=ActualFlatEdgeView.view_nodes view 7307%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7276%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(XbarSelectedReadyBindings.XbarSelectedReadyBindings.statement_by_index 6(erefl true)).
Let N7306:=ActualFlatEdgeView.view_nodes view 7306%num ((@Emux VarOrder.T (@Eref VarOrder.T (7299%num)) (@Eref VarOrder.T (7307%num)) (@Econst VarOrder.T (Fuint 1) [:: true])))(XbarSelectedReadyBindings.XbarSelectedReadyBindings.statement_by_index 7(erefl true)).
Let N7289:=ActualFlatEdgeView.view_nodes view 7289%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (7306%num)) (@Eref VarOrder.T (7198%num))))(XbarSelectedReadyBindings.XbarSelectedReadyBindings.statement_by_index 8(erefl true)).
Let N7257:=ActualFlatEdgeView.view_nodes view 7257%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (7198%num)) (@Eref VarOrder.T (7268%num))))(XbarSelectedReadyBindings.XbarSelectedReadyBindings.statement_by_index 12(erefl true)).
Let T7313:TE.vtyp 7313%num(ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. have Ty:=proj1 N7313. cbn[LoFirrtl.type_of_fexpr]in Ty. exact Ty. Qed.
Let T7312:TE.vtyp 7312%num(ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. have Ty:=proj1 N7312. cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite T7313 in Ty. exact Ty. Qed.
Let T7311:TE.vtyp 7311%num(ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. have Ty:=proj1 N7311. cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite T7312 in Ty. exact Ty. Qed.
Let T7310:TE.vtyp 7310%num(ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. have Ty:=proj1 N7310. cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite T7311 in Ty. exact Ty. Qed.
Let T7307:TE.vtyp 7307%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. have Ty:=proj1 N7307. cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite ?T7276 in Ty. exact Ty. Qed.
Let T7306:TE.vtyp 7306%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. have Ty:=proj1 N7306. cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite T7307 in Ty. exact Ty. Qed.
Theorem chosen_zero_grants_cpu:
 size(Store.acc 7276%num(ActualRegisterLane.lane_store view))= 2 ->
 LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(ActualRegisterLane.lane_store view))=[::false;false] ->Store.acc 7306%num(ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Width Chosen.
 have[_ Grant]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)7306%num _ N7306(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Grant. cbn[LoFirrtl.type_of_fexpr]in Grant.
 rewrite T7307 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Grant.
 case Selected:(is_zero(Store.acc 7299%num(ActualRegisterLane.lane_store view)))in Grant;first exact Grant.
 have[_ Selection]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)7279%num _ N7279(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Selection. cbn[LoFirrtl.type_of_fexpr]in Selection.
 rewrite T7276 T7310 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Selected ?Nat.max_id ?maxnn ?subnn ?zext0 in Selection.
 have Alias:=ActualRegisterLane.lane_reference_connection view 7258%num 7279%num 2(XbarSelectedReadyBindings.XbarSelectedReadyBindings.statement_by_index 5(erefl true))T7258.
 rewrite Alias Selection !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Chosen.
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width)in Chosen.
 have[_ Equal]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)7307%num _ N7307(erefl true).
 rewrite value_binary in Equal. cbn[LoFirrtl.type_of_fexpr]in Equal.
 rewrite T7276 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Chosen in Equal.
 change(Store.acc 7307%num(ActualRegisterLane.lane_store view)=[::true])in Equal.
 rewrite Equal in Grant. exact Grant.
Qed.
Theorem selected_ready:
 size(Store.acc 7276%num(ActualRegisterLane.lane_store view) ) = 2 ->
 LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(ActualRegisterLane.lane_store view))=[::false;false] ->
 is_zero(Store.acc 7257%num(ActualRegisterLane.lane_store view))=false ->
 Store.acc 92%num(ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Width Choice Fire.
 have Grant:=chosen_zero_grants_cpu Width Choice.
 have [ReadyNZ _]:=NonzeroBand.NonzeroBand.operands choices phase [::]
 (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view)
 7257%num 7198%num 7268%num 1 1 T7198 T7268 N7257 Fire.
 have [b Word]:=ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit
 (Store.acc 7197%num(ActualRegisterLane.lane_store view)).
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have Link:=path_value Snap 1 7198%num 7197%num [::95063] inner_path.
 have Ready:=Logic.eq_trans Link Word.
 have B:=true_bit b (Logic.eq_trans (Logic.eq_sym(f_equal is_zero Ready)) ReadyNZ).
 have ReadyTrue:=Logic.eq_trans Ready (f_equal(fun x=>[::x]) B).
 have [_ Output]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy
 choices phase [::] (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view)
 7289%num _ N7289 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Output.
 cbn[LoFirrtl.type_of_fexpr]in Output. rewrite T7306 T7198 Grant ReadyTrue in Output.
 change(Store.acc 7289%num(ActualRegisterLane.lane_store view)=[::true])in Output.
 have Port:=path_value Snap 1 92%num 7289%num [::102833;95013;94958] ready_path.
 exact(Logic.eq_trans Port (f_equal(LoCircuit.LoCircuit.fit(Fuint 1))Output)).
Qed.
End Actual.
Theorem actual choices init start xs phase previous sample states
 (view:ActualFlatEdgeView.edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 3515%num (ActualRegisterLane.lane_store view)=[::true] ->
 LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(ActualRegisterLane.lane_store view))=[::false;false] ->
 Store.acc 92%num(ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Init Trace Accepted Choice.
 have[a[b Bits]]:=XbarArbiterChoiceBits.XbarArbiterChoiceBits.current choices init start xs
 phase previous sample states view Init Trace.
 have Width:size(Store.acc 7276%num(ActualRegisterLane.lane_store view) ) = 2 by rewrite Bits.
 have[_ Fire]:=XbarAcceptedSource.XbarAcceptedSource.controls choices init start xs
 phase previous sample states view Init Trace Accepted.
 exact(selected_ready view Width Choice Fire).
Qed.
Print Assumptions chosen_zero_grants_cpu.
Print Assumptions actual.
End XbarSelectedReady.
