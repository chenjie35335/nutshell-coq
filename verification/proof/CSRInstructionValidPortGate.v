From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require Import CSRInstructionValidBindings ValueFlowCertificates ValueFlowTypedTargets EffectiveWriteIntent ParameterizedRFTransitionCone.
Module CSRInstructionValidPortGate.








Definition nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::(@Snode VarOrder.T 41799%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7951%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T 41495%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8009%num)) (@Eref VarOrder.T (41799%num))));(@Snode VarOrder.T 41496%num (@Eref VarOrder.T (41495%num)));(@Snode VarOrder.T 41814%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7967%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])));(@Snode VarOrder.T 41813%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41814%num)) (@Eref VarOrder.T (8009%num))));(@Snode VarOrder.T 41812%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7951%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T 41788%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41813%num)) (@Eref VarOrder.T (41812%num))));(@Snode VarOrder.T 41542%num (@Eref VarOrder.T (41788%num)));(@Snode VarOrder.T 41543%num (@Eref VarOrder.T (41542%num)));(@Snode VarOrder.T 41820%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7967%num)) (@Econst VarOrder.T (Fuint 1) [:: true])));(@Snode VarOrder.T 41819%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41820%num)) (@Eref VarOrder.T (8009%num))));(@Snode VarOrder.T 41818%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7951%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));(@Snode VarOrder.T 41792%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41819%num)) (@Eref VarOrder.T (41818%num))));(@Snode VarOrder.T 41572%num (@Eref VarOrder.T (41792%num)));(@Snode VarOrder.T 41573%num (@Eref VarOrder.T (41572%num)))].
Definition frontier valid flush a b c:seq(VarOrder.T*(fgtyp*bits)):=[::(7967%num,(Fuint 3,[::a;b;c]));(8009%num,(Fuint 1,[::valid]));(7951%num,(Fuint 1,[::flush]))].
Definition targets valid flush a b c:seq(VarOrder.T*(fgtyp*bits)):=[::(41496%num,(Fuint 1,[::valid&& ~~flush]));(41543%num,(Fuint 1,[::([::a;b;c]==from_nat 3 3)&&valid&& ~~flush]));(41573%num,(Fuint 1,[::([::a;b;c]==from_nat 3 1)&&valid&& ~~flush]))].
Lemma certificate valid flush a b c:all(fun target=>NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target target.1 target.2.1 target.2.2(NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier valid flush a b c)nodes))(targets valid flush a b c)=true.
Proof. destruct valid,flush,a,b,c;vm_compute;reflexivity. Qed.
Lemma three_bits (word:bits):size word= 3 ->exists a b c,word=[::a;b;c].
Proof. destruct word as[|a[|b[|c[|d rest]]]];cbn[size];move=>Width;try discriminate. exists a,b,c;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target.
Ltac member:=apply NutProof.CSRInstructionValidBindings.CSRInstructionValidBindings.pending;cbn[NutProof.CSRInstructionValidBindings.CSRInstructionValidBindings.statements List.In];tauto.
Ltac field:=apply NutProof.CSRInstructionValidBindings.CSRInstructionValidBindings.field_type;cbn[NutProof.CSRInstructionValidBindings.CSRInstructionValidBindings.fields List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma connection_as_node sink source:
 List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))NutProof.CSRInstructionValidBindings.CSRInstructionValidBindings.statements ->
 TE.vtyp sink(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->TE.vtyp source(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)sink(@Eref VarOrder.T source).
Proof.
 move=>Member Sink Source. split;first by cbn[LoFirrtl.type_of_fexpr];rewrite Sink Source.
 exists(Store.acc source(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)). split.
 - rewrite(firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value(@Eref VarOrder.T source)choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl). by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 - cbn[LoFirrtl.type_of_fexpr]. rewrite Source. exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source 1(NutProof.CSRInstructionValidBindings.CSRInstructionValidBindings.pending _ Member)Sink).
Qed.
Lemma equations:List.Forall(NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))nodes.
Proof.
 have T7967:TE.vtyp 7967%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by field.
 have T8009:TE.vtyp 8009%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have T7951:TE.vtyp 7951%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have N41799:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41799%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7951%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))ltac:(member).
 have T41799:=proj1 N41799. cbn[LoFirrtl.type_of_fexpr]in T41799.
 change(TE.vtyp 41799%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T41799.
 have N41495:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41495%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8009%num)) (@Eref VarOrder.T (41799%num)))ltac:(member).
 have T41495:=proj1 N41495. cbn[LoFirrtl.type_of_fexpr]in T41495.
 rewrite T8009 T41799 in T41495.
 change(TE.vtyp 41495%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T41495.
 have T41496:TE.vtyp 41496%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have N41496:=connection_as_node 41496%num 41495%num ltac:(cbn[NutProof.CSRInstructionValidBindings.CSRInstructionValidBindings.statements List.In];tauto)T41496 T41495.
 have N41814:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41814%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7967%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]))ltac:(member).
 have T41814:=proj1 N41814. cbn[LoFirrtl.type_of_fexpr]in T41814.
 change(TE.vtyp 41814%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T41814.
 have N41813:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41813%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41814%num)) (@Eref VarOrder.T (8009%num)))ltac:(member).
 have T41813:=proj1 N41813. cbn[LoFirrtl.type_of_fexpr]in T41813.
 rewrite T41814 T8009 in T41813.
 change(TE.vtyp 41813%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T41813.
 have N41812:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41812%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7951%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))ltac:(member).
 have T41812:=proj1 N41812. cbn[LoFirrtl.type_of_fexpr]in T41812.
 change(TE.vtyp 41812%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T41812.
 have N41788:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41788%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41813%num)) (@Eref VarOrder.T (41812%num)))ltac:(member).
 have T41788:=proj1 N41788. cbn[LoFirrtl.type_of_fexpr]in T41788.
 rewrite T41813 T41812 in T41788.
 change(TE.vtyp 41788%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T41788.
 have N41542:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41542%num (@Eref VarOrder.T (41788%num))ltac:(member).
 have T41542:=proj1 N41542. cbn[LoFirrtl.type_of_fexpr]in T41542.
 rewrite T41788 in T41542.
 change(TE.vtyp 41542%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T41542.
 have T41543:TE.vtyp 41543%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have N41543:=connection_as_node 41543%num 41542%num ltac:(cbn[NutProof.CSRInstructionValidBindings.CSRInstructionValidBindings.statements List.In];tauto)T41543 T41542.
 have N41820:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41820%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7967%num)) (@Econst VarOrder.T (Fuint 1) [:: true]))ltac:(member).
 have T41820:=proj1 N41820. cbn[LoFirrtl.type_of_fexpr]in T41820.
 change(TE.vtyp 41820%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T41820.
 have N41819:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41819%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41820%num)) (@Eref VarOrder.T (8009%num)))ltac:(member).
 have T41819:=proj1 N41819. cbn[LoFirrtl.type_of_fexpr]in T41819.
 rewrite T41820 T8009 in T41819.
 change(TE.vtyp 41819%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T41819.
 have N41818:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41818%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (7951%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))ltac:(member).
 have T41818:=proj1 N41818. cbn[LoFirrtl.type_of_fexpr]in T41818.
 change(TE.vtyp 41818%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T41818.
 have N41792:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41792%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41819%num)) (@Eref VarOrder.T (41818%num)))ltac:(member).
 have T41792:=proj1 N41792. cbn[LoFirrtl.type_of_fexpr]in T41792.
 rewrite T41819 T41818 in T41792.
 change(TE.vtyp 41792%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T41792.
 have N41572:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41572%num (@Eref VarOrder.T (41792%num))ltac:(member).
 have T41572:=proj1 N41572. cbn[LoFirrtl.type_of_fexpr]in T41572.
 rewrite T41792 in T41572.
 change(TE.vtyp 41572%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T41572.
 have T41573:TE.vtyp 41573%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have N41573:=connection_as_node 41573%num 41572%num ltac:(cbn[NutProof.CSRInstructionValidBindings.CSRInstructionValidBindings.statements List.In];tauto)T41573 T41572.
 apply List.Forall_forall. move=>st In. cbn[nodes List.In]in In. repeat destruct In as[Same|In];try contradiction;subst st;first[exact N41799|exact N41495|exact N41496|exact N41814|exact N41813|exact N41812|exact N41788|exact N41542|exact N41543|exact N41820|exact N41819|exact N41818|exact N41792|exact N41572|exact N41573].
Qed.
Theorem values valid flush a b c:
 Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::valid] ->Store.acc 7951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::flush] ->
 forall id value,List.In(id,(Fuint 1,value))(targets valid flush a b c) ->Store.acc id(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=value.
Proof.
 move=>Unit Valid Flush id value Member.
 have Front:NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier valid flush a b c).
 { constructor;[split;[field|exact Unit]|]. constructor;[split;[field|exact Valid]|]. constructor;[split;[field|exact Flush]|constructor]. }
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate valid flush a b c)Member.
 exact(proj2(NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound(frontier valid flush a b c)nodes id(Fuint 1)value choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Front equations Check)).
Qed.
Theorem inactive_ports:
 is_zero(Store.acc 41496%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 41543%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 41573%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Inactive.
 have[valid Valid]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 8009%num 7680%num ltac:(member)ltac:(field).
 have[flush Flush]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 7951%num 7950%num ltac:(member)ltac:(field).
 have Unit:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7967%num 7596%num 3 ltac:(member)ltac:(field).
 have Width:size(Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite Unit NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[a[b[c Encoding]]]:=three_bits _ Width.
 have EValid:=values valid flush a b c Encoding Valid Flush 41496%num[::valid&& ~~flush]ltac:(cbn[targets List.In];tauto).
 have ECSR:=values valid flush a b c Encoding Valid Flush 41543%num[::([::a;b;c]==from_nat 3 3)&&valid&& ~~flush]ltac:(cbn[targets List.In];tauto).
 have ELSU:=values valid flush a b c Encoding Valid Flush 41573%num[::([::a;b;c]==from_nat 3 1)&&valid&& ~~flush]ltac:(cbn[targets List.In];tauto).
 rewrite EValid in Inactive. rewrite ECSR ELSU.
 destruct valid,flush,a,b,c;try discriminate Inactive;split;reflexivity.
Qed.
End Actual.
End CSRInstructionValidPortGate.
Print Assumptions CSRInstructionValidPortGate.inactive_ports.
