From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTLSUOwnerIdleBindings DUTLSUOwnerStateBindings RFWriteCone LoExpressionFacts DUTAdd64Cone BooleanNodeInactive DUTLSUNonAtomicStateEdge DUTLSUNonAtomicInput.
Module DUTLSUInactiveRequests.



Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply NutProof.DUTLSUOwnerIdleBindings.DUTLSUOwnerIdleBindings.member_pending; cbn [NutProof.DUTLSUOwnerIdleBindings.DUTLSUOwnerIdleBindings.statements List.In];tauto.
Theorem inactive_requests {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc 41573%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 Store.acc 44968%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
 Store.acc 44989%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
 Store.acc 44996%num(firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 intros Inactive.
 have T41573:=NutProof.DUTLSUOwnerIdleBindings.DUTLSUOwnerIdleBindings.wire_type choices phase previous inputs states view 41573%num 1 (or_introl Logic.eq_refl).
 have T45169:=proj1(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45169%num (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (41569%num))) ltac:(member)).
 cbn [LoFirrtl.type_of_fexpr] in T45169.
 rewrite ?T41573 in T45169.
 cbn in T45169.
 have T45168:=proj1(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45168%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45170%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)).
 cbn [LoFirrtl.type_of_fexpr] in T45168.
 rewrite ?T41573 ?T45169 in T45168.
 cbn in T45168.
 have T45166:=proj1(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45166%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45169%num)) (@Eref VarOrder.T (45168%num))) ltac:(member)).
 cbn [LoFirrtl.type_of_fexpr] in T45166.
 rewrite ?T41573 ?T45169 ?T45168 in T45166.
 cbn in T45166.
 have T45165:=proj1(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45165%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45167%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)).
 cbn [LoFirrtl.type_of_fexpr] in T45165.
 rewrite ?T41573 ?T45169 ?T45168 ?T45166 in T45165.
 cbn in T45165.
 have T45164:=proj1(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45164%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45166%num)) (@Eref VarOrder.T (45165%num))) ltac:(member)).
 cbn [LoFirrtl.type_of_fexpr] in T45164.
 rewrite ?T41573 ?T45169 ?T45168 ?T45166 ?T45165 in T45164.
 cbn in T45164.
 have T45163:=proj1(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45163%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41569%num)) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true])) ltac:(member)).
 cbn [LoFirrtl.type_of_fexpr] in T45163.
 rewrite ?T41573 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 in T45163.
 cbn in T45163.
 have T45162:=proj1(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45162%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41569%num)) (@Econst VarOrder.T (Fuint 6) [:: true; false; false; false; false; true])) ltac:(member)).
 cbn [LoFirrtl.type_of_fexpr] in T45162.
 rewrite ?T41573 ?T45169 ?T45168 ?T45166 ?T45165 ?T45164 ?T45163 in T45162.
 cbn in T45162.
 repeat split.
 - exact(BooleanNodeInactive.BooleanNodeInactive.and_inactive choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) 44968%num 41573%num 45164%num T41573 T45164 Inactive (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44968%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45164%num))) ltac:(member))).
 - exact(BooleanNodeInactive.BooleanNodeInactive.and_inactive choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) 44989%num 41573%num 45163%num T41573 T45163 Inactive (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44989%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45163%num))) ltac:(member))).
 - exact(BooleanNodeInactive.BooleanNodeInactive.and_inactive choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) 44996%num 41573%num 45162%num T41573 T45162 Inactive (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44996%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45162%num))) ltac:(member))).
Qed.
Print Assumptions inactive_requests.
End DUTLSUInactiveRequests.
