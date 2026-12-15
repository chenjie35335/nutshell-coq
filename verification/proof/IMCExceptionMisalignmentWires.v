From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts TypeFlowCertificates DUTAdd64Membership OriginalX0Assertion.
From NutProof Require ParameterizedRFTransitionCone ActualRegisterLane NutCoreValidIfEdgeTypes
 MscratchWriteOwnerSignal MscratchWriteOwnerZero.
From NutProof Require IMCExceptionFaultOwnerValid IMCExceptionFaultOwnerPayload.
Module IMCExceptionMisalignmentWires.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition statements : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_19811;lo_module_0_stmt_19809;lo_module_0_stmt_19810;lo_module_0_stmt_21984;lo_module_0_stmt_21986;lo_module_0_stmt_18086;lo_module_0_stmt_18087;lo_module_0_stmt_17773;lo_module_0_stmt_17772;lo_module_0_stmt_17723;lo_module_0_stmt_17719;lo_module_0_stmt_17721;lo_module_0_stmt_17716;lo_module_0_stmt_17713;lo_module_0_stmt_18099;lo_module_0_stmt_18029;lo_module_0_stmt_17884;lo_module_0_stmt_17879;lo_module_0_stmt_21943;lo_module_0_stmt_21668;lo_module_0_stmt_21638;lo_module_0_stmt_21636;lo_module_0_stmt_21637;lo_module_0_stmt_21635;lo_module_0_stmt_56474;lo_module_0_stmt_56531;lo_module_0_stmt_22013].
Definition positions : seq nat := [::19811;19809;19810;21984;21986;18086;18087;17773;17772;17723;17719;17721;17716;17713;18099;18029;17884;17879;21943;21668;21638;21636;21637;21635;56474;56531;22013].
Definition fields : seq (VarOrder.T*fgtyp) := [::(44938%num,Fuint 3);(8009%num,Fuint 1);(7951%num,Fuint 1);(41496%num,Fuint 1);(41573%num,Fuint 1);(44959%num,Fuint 1);(44971%num,Fuint 1);(44972%num,Fuint 1);(41523%num,Fuint 1);(41524%num,Fuint 1);(41526%num,Fuint 1);(41527%num,Fuint 1)].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_types : all (fun f=>TE.find f.1 NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table==Some f.2) fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids TE.vtyp
 NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>In. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -slice in In. apply(selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions);last exact In.
   move=>i Member. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Member).
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags In).
Qed.
Local Opaque LoCircuit.LoCircuit.pending.
Ltac member := apply pending;cbn[statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Local Notation env := (ActualFlatEdgeView.ActualFlatEdgeView.view_types view).
Lemma field_type id w : (id,Fuint w) \in fields -> TE.vtyp id env=Fuint w.
Proof.
 move=>Member. apply(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_initial_agreement view).
 apply/eqP. apply(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ (id,Fuint w) initial_types).
 move:Member. clear. elim:fields=>[|a tail IH];first by [].
 rewrite in_cons. move/orP=>[/eqP E|H];first by subst a;left.
 right. exact(IH H).
Qed.
Lemma wire_bits dst src :
 List.In (@Sfcnct VarOrder.T dst (@Eref VarOrder.T src)) statements ->
 (dst,Fuint 1) \in fields ->
 Store.acc dst wires=[:: ~~is_zero (Store.acc dst wires)].
Proof.
 move=>In Typ. apply(IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.bit_value view dst).
 rewrite (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view dst src 1
   (pending _ In) (field_type _ _ Typ)) fit_uint_low size_low. reflexivity.
Qed.
Lemma wire_bit dst src b :
 List.In (@Sfcnct VarOrder.T dst (@Eref VarOrder.T src)) statements ->
 (dst,Fuint 1) \in fields -> Store.acc src wires=[::b] ->
 Store.acc dst wires=[::b].
Proof.
 move=>In Typ Word.
 rewrite (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view dst src 1
   (pending _ In) (field_type _ _ Typ)) Word fit_uint_low. reflexivity.
Qed.
Lemma ref_bit dst src b :
 List.In (@Snode VarOrder.T dst (@Eref VarOrder.T src)) statements ->
 TE.vtyp src env=Fuint 1 -> Store.acc src wires=[::b] ->
 TE.vtyp dst env=Fuint 1 /\ Store.acc dst wires=[::b].
Proof.
 move=>In Typ Word.
 have [T V]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (pending _ In)) Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in T. rewrite Typ in T.
 rewrite value_ref in V. change(Store.acc dst wires=LoCircuit.LoCircuit.fit (TE.vtyp src env) (Store.acc src wires)) in V.
 rewrite Typ Word fit_uint_low in V. exact(conj T V).
Qed.
Lemma source_bits :
 Store.acc 43598%num wires=[:: ~~is_zero (Store.acc 44972%num wires) ||
   ~~is_zero (Store.acc 44971%num wires)].
Proof.
 have L:=wire_bits 44971%num 45247%num ltac:(cbn[statements List.In];tauto) Logic.eq_refl.
 have S:=wire_bits 44972%num 45248%num ltac:(cbn[statements List.In];tauto) Logic.eq_refl.
 have L0:=wire_bit 41523%num 44971%num _ ltac:(cbn[statements List.In];tauto) Logic.eq_refl L.
 have L1:=wire_bit 41524%num 41523%num _ ltac:(cbn[statements List.In];tauto) Logic.eq_refl L0.
 have S0:=wire_bit 41526%num 44972%num _ ltac:(cbn[statements List.In];tauto) Logic.eq_refl S.
 have S1:=wire_bit 41527%num 41526%num _ ltac:(cbn[statements List.In];tauto) Logic.eq_refl S0.
 have [TL LV]:=ref_bit 43123%num 41524%num _ ltac:(cbn[statements List.In];tauto)
   (field_type 41524%num 1 Logic.eq_refl) L1.
 have [TS SV]:=ref_bit 43125%num 41527%num _ ltac:(cbn[statements List.In];tauto)
   (field_type 41527%num 1 Logic.eq_refl) S1.
 exact(proj2(IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.binary view false
   43598%num 43125%num 43123%num _ _ ltac:(member) TS TL SV LV)).
Qed.
Lemma inactive_input : is_zero (Store.acc 41496%num wires)=true ->
 is_zero (Store.acc 41573%num wires)=true.
Proof.
 move=>NoLive.
 have Vb:=wire_bits 8009%num 7680%num ltac:(cbn[statements List.In];tauto) Logic.eq_refl.
 have Fb:=wire_bits 7951%num 7950%num ltac:(cbn[statements List.In];tauto) Logic.eq_refl.
 have [TQ Q]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41820%num
   (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T 7967%num)
   (@Econst VarOrder.T (Fuint 1) [::true])) ltac:(member)) Logic.eq_refl.
 change(TE.vtyp 41820%num env=Fuint 1) in TQ.
 have Qb:Store.acc 41820%num wires=[:: ~~is_zero (Store.acc 41820%num wires)].
 { apply(IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.bit_value view 41820%num).
   by rewrite Q fit_uint_low size_low. }
 have [TF F]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41818%num
   (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T 7951%num)
   (@Econst VarOrder.T (Fuint 1) [::false])) ltac:(member)) Logic.eq_refl.
 change(TE.vtyp 41818%num env=Fuint 1) in TF.
 rewrite value_binary !value_ref !value_literal in F.
 cbn[LoFirrtl.type_of_fexpr] in F. rewrite(field_type 7951%num 1 Logic.eq_refl) Fb in F.
 have NotFlush:Store.acc 41818%num wires=[::is_zero(Store.acc 7951%num wires)].
 { rewrite F. case:(is_zero(Store.acc 7951%num wires));reflexivity. }
 have [T19 E19]:=IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.binary view true
   41819%num 41820%num 8009%num _ _ ltac:(member) TQ (field_type 8009%num 1 Logic.eq_refl) Qb Vb.
 have [T17 E17]:=IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.binary view true
   41792%num 41819%num 41818%num _ _ ltac:(member) T19 TF E19 NotFlush.
 have [_ Alias]:=ref_bit 41572%num 41792%num _ ltac:(cbn[statements List.In];tauto) T17 E17.
 have Input:=wire_bit 41573%num 41572%num _ ltac:(cbn[statements List.In];tauto) Logic.eq_refl Alias.
 case V:(is_zero(Store.acc 8009%num wires));case F0:(is_zero(Store.acc 7951%num wires));
   try by rewrite Input V F0 /= ?andbF.
 have Live:=IMCExceptionFaultOwnerPayload.IMCExceptionFaultOwnerPayload.active_to_live view
   ltac:(rewrite V in Vb;exact Vb) ltac:(rewrite F0 in Fb;exact Fb).
 by rewrite NoLive in Live.
Qed.
Lemma mux_zero dst guard a b :
 List.In (@Snode VarOrder.T dst (@Emux VarOrder.T (@Eref VarOrder.T guard)
   (@Eref VarOrder.T a) (@Eref VarOrder.T b))) statements ->
 (if is_zero(Store.acc guard wires) then is_zero(Store.acc b wires) else is_zero(Store.acc a wires))=true ->
 is_zero(Store.acc dst wires)=true.
Proof.
 move=>In Selected.
 have [_ V]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (pending _ In)) Logic.eq_refl.
 rewrite V. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 rewrite value_mux !value_ref. cbn[LoFirrtl.type_of_fexpr].
 destruct(TE.vtyp a env);destruct(TE.vtyp b env);try reflexivity;
 case Guard:(is_zero(Store.acc guard wires)) in Selected|-*;
 first[exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Selected)|
   exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ Selected)].
Qed.
Lemma inactive_idle_misalignment : Store.acc 44938%num wires=zeros 3 ->
 is_zero(Store.acc 41496%num wires)=true -> is_zero(Store.acc 43598%num wires)=true.
Proof.
 move=>Idle NoLive.
 have NoInput:=inactive_input NoLive.
 have [_ AtIdle]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44911%num
   (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [::false;false;false])
   (@Eref VarOrder.T 44938%num)) ltac:(member)) Logic.eq_refl.
 rewrite value_binary !value_ref !value_literal in AtIdle.
 cbn[LoFirrtl.type_of_fexpr] in AtIdle.
 rewrite(field_type 44938%num 3 Logic.eq_refl) Idle in AtIdle.
 change(Store.acc 44911%num wires=[::true]) in AtIdle.
 have G:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view
   45029%num 41573%num 45151%num ltac:(member) NoInput.
 have M:=mux_zero 44958%num 44911%num 45029%num 45028%num
   ltac:(cbn[statements List.In];tauto) ltac:(rewrite AtIdle;exact G).
 have I:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view
   44959%num 44958%num ltac:(member) M.
 have L0:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view
   45291%num 44959%num 45293%num ltac:(member) I.
 have L1:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view
   45247%num 45291%num 45290%num ltac:(member) L0.
 have L:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view
   44971%num 45247%num ltac:(member) L1.
 have S0:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view
   45300%num 44959%num 45301%num ltac:(member) I.
 have S1:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view
   45297%num 45300%num 45299%num ltac:(member) S0.
 have S2:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view
   45248%num 45297%num 45296%num ltac:(member) S1.
 have S:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view
   44972%num 45248%num ltac:(member) S2.
 by rewrite source_bits L S.
Qed.
End Actual.
Print Assumptions source_bits.
Print Assumptions inactive_input.
Print Assumptions inactive_idle_misalignment.
End IMCExceptionMisalignmentWires.
