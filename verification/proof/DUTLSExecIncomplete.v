From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts DUTLSExecIncompleteBindings ParameterizedRFTransitionCone BooleanNodeZero ActualRegisterLane.
Module DUTLSExecIncomplete.
Module B:=DUTLSExecIncompleteBindings.DUTLSExecIncompleteBindings.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.member_pending;cbn[B.statements List.In];tauto.
Ltac typ:=apply B.wire_type;cbn[B.wires List.In];tauto.
Theorem before_partial_incomplete {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) mode :
 List.In mode [::0;1;2] -> Store.acc 45243%num(L.lane_store view)=from_nat 2 mode ->
 Store.acc 45249%num(L.lane_store view)=[::false] ->
 Store.acc 44972%num(L.lane_store view)=[::false] ->
 Store.acc 44971%num(L.lane_store view)=[::false] ->
 Store.acc 44946%num(L.lane_store view)=[::false] ->
 Store.acc 45257%num(L.lane_store view)=[::false].
Proof.
 intros Member Word PageFault ReadMisaligned WriteMisaligned NoResponse.
 have T45243:TE.vtyp 45243%num(V.view_types view)=Fuint 2 by typ.
 have T44943:TE.vtyp 44943%num(V.view_types view)=Fuint 1 by typ.
 have T44972:TE.vtyp 44972%num(V.view_types view)=Fuint 1 by typ.
 have T44971:TE.vtyp 44971%num(V.view_types view)=Fuint 1 by typ.
 have T44975:TE.vtyp 44975%num(V.view_types view)=Fuint 1 by typ.
 have T44946:TE.vtyp 44946%num(V.view_types view)=Fuint 1 by typ.
 have N45249:=V.view_nodes view 45249%num ((@Eref VarOrder.T (44943%num))) ltac:(member).
 have T45249:=proj1 N45249. cbn[LoFirrtl.type_of_fexpr] in T45249.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 in T45249.
 have N45426:=V.view_nodes view 45426%num ((@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (45243%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]))) ltac:(member).
 have T45426:=proj1 N45426. cbn[LoFirrtl.type_of_fexpr] in T45426.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 in T45426.
 have N45425:=V.view_nodes view 45425%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45249%num)) (@Eref VarOrder.T (45426%num)))) ltac:(member).
 have T45425:=proj1 N45425. cbn[LoFirrtl.type_of_fexpr] in T45425.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 in T45425.
 have N45424:=V.view_nodes view 45424%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45425%num)) (@Eref VarOrder.T (44972%num)))) ltac:(member).
 have T45424:=proj1 N45424. cbn[LoFirrtl.type_of_fexpr] in T45424.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 in T45424.
 have N45419:=V.view_nodes view 45419%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45424%num)) (@Eref VarOrder.T (44971%num)))) ltac:(member).
 have T45419:=proj1 N45419. cbn[LoFirrtl.type_of_fexpr] in T45419.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 in T45419.
 have N45421:=V.view_nodes view 45421%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45243%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]))) ltac:(member).
 have T45421:=proj1 N45421. cbn[LoFirrtl.type_of_fexpr] in T45421.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 in T45421.
 have N45422:=V.view_nodes view 45422%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45243%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]))) ltac:(member).
 have T45422:=proj1 N45422. cbn[LoFirrtl.type_of_fexpr] in T45422.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 in T45422.
 have N45423:=V.view_nodes view 45423%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44975%num)) (@Eref VarOrder.T (44946%num)))) ltac:(member).
 have T45423:=proj1 N45423. cbn[LoFirrtl.type_of_fexpr] in T45423.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 in T45423.
 have N45420:=V.view_nodes view 45420%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45423%num)) (@Eref VarOrder.T (45422%num)))) ltac:(member).
 have T45420:=proj1 N45420. cbn[LoFirrtl.type_of_fexpr] in T45420.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 in T45420.
 have N45418:=V.view_nodes view 45418%num ((@Emux VarOrder.T (@Eref VarOrder.T (45304%num)) (@Eref VarOrder.T (45421%num)) (@Eref VarOrder.T (45420%num)))) ltac:(member).
 have T45418:=proj1 N45418. cbn[LoFirrtl.type_of_fexpr] in T45418.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 ?T45420 in T45418.
 have N45257:=V.view_nodes view 45257%num ((@Emux VarOrder.T (@Eref VarOrder.T (45419%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (45418%num)))) ltac:(member).
 have T45257:=proj1 N45257. cbn[LoFirrtl.type_of_fexpr] in T45257.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 ?T45420 ?T45418 in T45257.
 have Width:size(Store.acc 45243%num(L.lane_store view))= 2 by rewrite Word size_from_nat.
 have Compare:(Store.acc 45243%num(L.lane_store view)==from_nat 2 3)=false.
 { rewrite Word. cbn[List.In] in Member. destruct Member as [<-|[<-|[<-|[]]]];reflexivity. }
 have [_ E45421]:=P.node_legacy choices phase [::](V.view_types view)(L.lane_store view) _ _ N45421 Logic.eq_refl.
 rewrite value_binary !P.value_ref !P.value_literal in E45421.
 cbn[LoFirrtl.type_of_fexpr] in E45421. rewrite T45243 in E45421.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp] in E45421.
 rewrite Width ?maxnn ?Nat.max_id ?subnn ?zext0 in E45421.
 change(Store.acc 45421%num(L.lane_store view)=C.fit(Fuint 1)[::Store.acc 45243%num(L.lane_store view)==from_nat 2 3]) in E45421.
 rewrite Compare in E45421.
 have Z45421:Store.acc 45421%num(L.lane_store view)=[::false] by exact E45421.
 have Z45425:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](V.view_types view)(L.lane_store view) 45425%num 45249%num 45426%num T45249 T45426 (or_introl PageFault) N45425.
 have Z45424:=BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::](V.view_types view)(L.lane_store view) 45424%num 45425%num 44972%num T45425 T44972 Z45425 ReadMisaligned N45424.
 have Z45419:=BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::](V.view_types view)(L.lane_store view) 45419%num 45424%num 44971%num T45424 T44971 Z45424 WriteMisaligned N45419.
 have Z45423:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](V.view_types view)(L.lane_store view) 45423%num 44975%num 44946%num T44975 T44946 (or_intror NoResponse) N45423.
 have Z45420:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::](V.view_types view)(L.lane_store view) 45420%num 45423%num 45422%num T45423 T45422 (or_introl Z45423) N45420.
 have [_ E45418]:=P.node_legacy choices phase [::](V.view_types view)(L.lane_store view) _ _ N45418 Logic.eq_refl.
 rewrite P.value_mux in E45418. cbn[LoFirrtl.type_of_fexpr] in E45418.
 rewrite T45421 T45420 !P.value_ref ?P.value_literal Z45421 Z45420 in E45418.
 have Z45418:Store.acc 45418%num(L.lane_store view)=[::false].
 { destruct(is_zero(Store.acc 45304%num(L.lane_store view)));exact E45418. }
 have [_ E45257]:=P.node_legacy choices phase [::](V.view_types view)(L.lane_store view) _ _ N45257 Logic.eq_refl.
 rewrite P.value_mux in E45257. cbn[LoFirrtl.type_of_fexpr] in E45257.
 rewrite T45418 !P.value_ref ?P.value_literal Z45419 Z45418 in E45257.
 exact E45257.
Qed.
Print Assumptions before_partial_incomplete.
End DUTLSExecIncomplete.
