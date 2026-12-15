From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone DUTAdd64Membership ActualFlatEdgeView LoInputKeys RFWriteCone LoExpressionFacts.
From NutProof Require Import DUTALUForwardValue NonForwardableFUSemantics.
Module DUTLSUForwardValue.



Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
(* No EX valid/flush premise: a non-ALU FU makes ALU fire false. This is
   a datapath identity, not LSU completion, memory, or ISA correctness. *)
Theorem lsu_forward_value_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (7967%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 1 ->
 Store.acc (8017%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64)(Store.acc (41694%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> FU.
 have T7951:TE.vtyp (7951%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (AFV.wire_type choices phase previous inputs states view). cbn [AFV.wires List.In]; tauto. }
 have T8009:TE.vtyp (8009%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (AFV.wire_type choices phase previous inputs states view). cbn [AFV.wires List.In]; tauto. }
 have T7967:TE.vtyp (7967%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3.
 { apply (AFV.wire_type choices phase previous inputs states view). cbn [AFV.wires List.In]; tauto. }
 have T41621:TE.vtyp (41621%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (AFV.wire_type choices phase previous inputs states view). cbn [AFV.wires List.In]; tauto. }
 have T41744:TE.vtyp (41744%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (AFV.wire_type choices phase previous inputs states view). cbn [AFV.wires List.In]; tauto. }
 have T41616:TE.vtyp (41616%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply (AFV.wire_type choices phase previous inputs states view). cbn [AFV.wires List.In]; tauto. }
 have T41695:TE.vtyp (41695%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply (AFV.wire_type choices phase previous inputs states view). cbn [AFV.wires List.In]; tauto. }
 have T41694:TE.vtyp (41694%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply (AFV.wire_type choices phase previous inputs states view). cbn [AFV.wires List.In]; tauto. }
 have T8016:TE.vtyp (8016%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply (AFV.wire_type choices phase previous inputs states view). cbn [AFV.wires List.In]; tauto. }
 have T8017:TE.vtyp (8017%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply (AFV.wire_type choices phase previous inputs states view). cbn [AFV.wires List.In]; tauto. }
 have Eq41823:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41823%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7967%num)) (@Econst VarOrder.T (Fuint 1) [::false])) ltac:(apply AFV.member_pending; cbn [AFV.statements List.In]; tauto).
 have [T41823 E41823]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq41823 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41823. 
 change (TE.vtyp (41823%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41823.
 rewrite value_binary in E41823. cbn [LoFirrtl.type_of_fexpr] in E41823.
 rewrite T7967 !NutProof.RFWriteCone.RFWriteCone.value_ref FU in E41823.
 change (Store.acc (41823%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false]) in E41823.
 have Eq41822:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41822%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41823%num)) (@Eref VarOrder.T (8009%num))) ltac:(apply AFV.member_pending; cbn [AFV.statements List.In]; tauto).
 have [T41822 E41822]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq41822 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41822. rewrite T41823 T8009 in T41822.
 change (TE.vtyp (41822%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41822.
 rewrite value_binary in E41822. cbn [LoFirrtl.type_of_fexpr] in E41822.
 rewrite T41823 T8009 !NutProof.RFWriteCone.RFWriteCone.value_ref E41823 NonForwardableFUSemantics.NonForwardableFUSemantics.fit_false_and_any_word in E41822.
 change (Store.acc (41822%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false]) in E41822.
 have Eq41821:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41821%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7951%num)) (@Econst VarOrder.T (Fuint 1) [::false])) ltac:(apply AFV.member_pending; cbn [AFV.statements List.In]; tauto).
 have [T41821 E41821]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq41821 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41821. 
 change (TE.vtyp (41821%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41821.
 rewrite value_binary in E41821. cbn [LoFirrtl.type_of_fexpr] in E41821.
 have Eq41706:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41706%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41822%num)) (@Eref VarOrder.T (41821%num))) ltac:(apply AFV.member_pending; cbn [AFV.statements List.In]; tauto).
 have [T41706 E41706]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq41706 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41706. rewrite T41822 T41821 in T41706.
 change (TE.vtyp (41706%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41706.
 rewrite value_binary in E41706. cbn [LoFirrtl.type_of_fexpr] in E41706.
 rewrite T41822 T41821 !NutProof.RFWriteCone.RFWriteCone.value_ref E41822 NonForwardableFUSemantics.NonForwardableFUSemantics.fit_false_and_any_word in E41706.
 change (Store.acc (41706%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false]) in E41706.
 have Eq41620:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41620%num) (@Eref VarOrder.T (41706%num)) ltac:(apply AFV.member_pending; cbn [AFV.statements List.In]; tauto).
 have [T41620 E41620]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq41620 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41620. rewrite T41706 in T41620.
 cbn [LoFirrtl.type_of_fexpr] in E41620. rewrite T41706 NutProof.RFWriteCone.RFWriteCone.value_ref E41706 in E41620.
 change (Store.acc (41620%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false]) in E41620.
 have [w [Eval E41621]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (41621%num) (@Eref VarOrder.T (41620%num)) ltac:(apply AFV.member_pending; cbn [AFV.statements List.In]; tauto).
 change (Some (Store.acc (41620%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Some w) in Eval.
 have Equal:=Some_inj Eval. rewrite -Equal T41621 E41620 in E41621.
 change (Store.acc (41621%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false]) in E41621.
 clear Eval Equal w.
 have [w [Eval E41744]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (41744%num) (@Eref VarOrder.T (41621%num)) ltac:(apply AFV.member_pending; cbn [AFV.statements List.In]; tauto).
 change (Some (Store.acc (41621%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Some w) in Eval.
 have Equal:=Some_inj Eval. rewrite -Equal T41744 E41621 in E41744.
 change (Store.acc (41744%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false]) in E41744.
 clear Eval Equal w.
 have [w [Eval E41616]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (41616%num) (@Econst VarOrder.T (Fuint 1) [::true]) ltac:(apply AFV.member_pending; cbn [AFV.statements List.In]; tauto).
 change (Some [::true]=Some w) in Eval. have Equal:=Some_inj Eval. subst w.
 rewrite T41616 in E41616.
 change (Store.acc (41616%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true]) in E41616.
 clear Eval.
 have Eq41747:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41747%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41616%num)) (@Eref VarOrder.T (41744%num))) ltac:(apply AFV.member_pending; cbn [AFV.statements List.In]; tauto).
 have [T41747 E41747]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq41747 Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T41747. rewrite T41616 T41744 in T41747.
 change (TE.vtyp (41747%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1) in T41747.
 rewrite value_binary in E41747. cbn [LoFirrtl.type_of_fexpr] in E41747.
 rewrite T41616 T41744 !NutProof.RFWriteCone.RFWriteCone.value_ref E41616 E41744 in E41747.
 change (Store.acc (41747%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false]) in E41747.
 have Eq41684:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41684%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (41747%num)) (@Eref VarOrder.T (41695%num)) (@Eref VarOrder.T (41694%num))) ltac:(apply AFV.member_pending; cbn [AFV.statements List.In]; tauto).
 have [_ E41684]:=NutProof.RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Eq41684 Logic.eq_refl.
 rewrite NutProof.RFWriteCone.RFWriteCone.value_mux in E41684. cbn [LoFirrtl.type_of_fexpr] in E41684.
 rewrite T41695 T41694 !NutProof.RFWriteCone.RFWriteCone.value_ref E41747 in E41684.
 change (Store.acc (41684%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64)(zext 0 (Store.acc (41694%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in E41684.
 rewrite zext0 in E41684.
 have [w [Eval E8016]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (8016%num) (@Eref VarOrder.T (41684%num)) ltac:(apply AFV.member_pending; cbn [AFV.statements List.In]; tauto).
 change (Some (Store.acc (41684%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Some w) in Eval.
 have Equal:=Some_inj Eval. rewrite -Equal T8016 E41684 AFV.fit_idempotent in E8016.
 clear Eval Equal w.
 have [w [Eval E8017]]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (8017%num) (@Eref VarOrder.T (8016%num)) ltac:(apply AFV.member_pending; cbn [AFV.statements List.In]; tauto).
 change (Some (Store.acc (8016%num)(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=Some w) in Eval.
 have Equal:=Some_inj Eval. rewrite -Equal T8017 E8016 AFV.fit_idempotent in E8017.
 clear Eval Equal w.
 exact E8017.
Qed.
Print Assumptions lsu_forward_value_in_view.
End DUTLSUForwardValue.
