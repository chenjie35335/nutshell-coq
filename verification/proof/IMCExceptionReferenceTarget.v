From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualRegisterLane DUTAdd64Membership
 FastLoSegments NutCoreSegmentCertificates LoExpressionFacts.
From NutProof Require ParameterizedRFTransitionCone MscratchWriteOwnerZero ValueFlowCertificates ValueFlowTypedTargets.

Module IMCExceptionReferenceTarget.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Import ValueFlowCertificates.ValueFlowCertificates.
Import ValueFlowTypedTargets.ValueFlowTypedTargets.

(* Direct-mode mtvec and the two XLEN selectors. *)
Definition cone := [::lo_module_0_stmt_45538;lo_module_0_stmt_45539;lo_module_0_stmt_51148;
 lo_module_0_stmt_51149;lo_module_0_stmt_51538;lo_module_0_stmt_51539].
Definition rest := [::lo_module_0_stmt_22796;lo_module_0_stmt_44148;lo_module_0_stmt_44278;
 lo_module_0_stmt_44145;lo_module_0_stmt_44146;lo_module_0_stmt_44147;lo_module_0_stmt_51546;
 lo_module_0_stmt_51551;lo_module_0_stmt_51556;lo_module_0_stmt_51569].
Definition positions : seq nat := [::45538;45539;51148;51149;51538;51539;
 22796;44148;44278;44145;44146;44147;51546;51551;51556;51569].
Definition frontier := [::(14551%num,(Fuint 8,from_nat 8 64));(14658%num,(Fuint 64,zeros 64))].
Definition fields := [::(9626%num,Fuint 2);(9632%num,Fuint 8);(9682%num,Fuint 64)].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=cone++rest.
Proof. vm_compute; reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute; reflexivity. Qed.
Lemma filters : all x0_pending_filter (cone++rest)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma initial_types : all (fun f=> TE.vtyp f.1 (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)==f.2) fields=true.
Proof. vm_compute; reflexivity. Qed.
Lemma frames : all (fun f=> all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1) lo_module_0_stmts) fields=true.
Proof. vm_compute; reflexivity. Qed.
Lemma check32 : check_typed_value_target 14895%num (Fuint 1) [::false] (run_value_flow frontier cone)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma check64 : check_typed_value_target 14904%num (Fuint 1) [::true] (run_value_flow frontier cone)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma direct : check_typed_value_target 14910%num (Fuint 1) [::true] (run_value_flow frontier cone)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma base : check_typed_value_target 14909%num (Fuint 64) (zeros 64) (run_value_flow frontier cone)=true.
Proof. vm_compute; reflexivity. Qed.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env TE.vtyp Store.acc.
Lemma pending st : List.In st (cone++rest) -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> In. unfold LoCircuit.LoCircuit.pending. apply List.filter_In; split.
 - rewrite -slice in In. apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions); last exact In.
   move=>n Member. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Member).
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters In).
Qed.
Lemma extra st : List.In st rest -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>In. apply pending. apply List.in_or_app. by right. Qed.
Ltac member := apply extra; cbn [rest List.In]; tauto.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Local Notation env := (ActualFlatEdgeView.ActualFlatEdgeView.view_types view).
Local Notation at_node := (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view).
Lemma field_type id typ : List.In (id,typ) fields -> TE.vtyp id env=typ.
Proof.
 move=>In. apply (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct.
   move/eqP:(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types In)=> Found. exact Found.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ frames In).
Qed.
Lemma equations : List.Forall (actual_node_equation choices phase [::] env wires) cone.
Proof.
 apply List.Forall_forall. move=>st In.
 have Tags:all (fun st=> match st with Snode _ _=>true | _=>false end) cone=true by reflexivity.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Tags In.
 have Full:List.In st (cone++rest) by apply List.in_or_app; left.
 have Bind:=pending st Full. destruct st; try discriminate Tag. exact (at_node _ _ Bind).
Qed.

(* Specialize the zero-preserving mux argument to these four selected
   nodes without importing the unrelated memory instruction closure. *)
Lemma selected_zero dst guard a b :
 List.In (@Snode VarOrder.T dst (@Emux VarOrder.T (@Eref VarOrder.T guard)
    (@Eref VarOrder.T a) (@Eref VarOrder.T b))) rest ->
 (if is_zero (Store.acc guard wires) then is_zero (Store.acc b wires) else is_zero (Store.acc a wires))=true ->
 is_zero (Store.acc dst wires)=true.
Proof.
 move=>In Selected.
 have [_ Value]:=node_legacy _ _ _ _ _ _ _ (at_node _ _ (extra _ In)) Logic.eq_refl.
 rewrite Value. apply zero_fit. rewrite value_mux !value_ref. cbn [LoFirrtl.type_of_fexpr].
 destruct (TE.vtyp a env); destruct (TE.vtyp b env); try reflexivity;
 case Guard:(is_zero (Store.acc guard wires)) in Selected|-*;
 first [exact (zero_zext _ _ Selected)|exact (zero_sext _ _ Selected)].
Qed.

Theorem machine_nondelegation :
 Store.acc 14667%num wires=from_nat 2 3 -> is_zero (Store.acc 14872%num wires)=true.
Proof.
 move=>Mode.
 have P:=proj1 (at_node 14667%num (@Eref VarOrder.T 9626%num) ltac:(member)).
 cbn [LoFirrtl.type_of_fexpr] in P. rewrite (field_type 9626%num (Fuint 2) ltac:(by left)) in P.
 have Left:=proj1 (at_node 22224%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T 22225%num)) ltac:(member)).
 change (TE.vtyp 22224%num env=Fuint 1) in Left.
 have [Right Value]:=node_legacy _ _ _ _ _ _ _
   (at_node 22223%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T 14667%num)
    (@Econst VarOrder.T (Fuint 2) [::true;true])) ltac:(member)) Logic.eq_refl.
 change (TE.vtyp 22223%num env=Fuint 1) in Right.
 rewrite value_binary value_ref value_literal in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite P Mode in Value. change (Store.acc 22223%num wires=[::false]) in Value.
 have [_ BandValue]:=node_legacy _ _ _ _ _ _ _
   (at_node 14872%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 22224%num)
    (@Eref VarOrder.T 22223%num)) ltac:(member)) Logic.eq_refl.
 rewrite BandValue. apply zero_fit. rewrite value_binary !value_ref.
 cbn [LoFirrtl.type_of_fexpr]. rewrite Left Right Value. apply zero_band_uint_right. reflexivity.
Qed.

Theorem machine_target_zero :
 Store.acc 14551%num wires=from_nat 8 64 ->
 Store.acc 14658%num wires=zeros 64 ->
 is_zero (Store.acc 14872%num wires)=true ->
 low 64 (Store.acc 14812%num wires)=zeros 64.
Proof.
 move=>Width Mtvec Machine.
 have W:=proj1 (at_node 14551%num (@Eref VarOrder.T 9632%num) ltac:(member)).
 have M:=proj1 (at_node 14658%num (@Eref VarOrder.T 9682%num) ltac:(member)).
 cbn [LoFirrtl.type_of_fexpr] in W,M.
 rewrite (field_type 9632%num (Fuint 8) ltac:(right; by left)) in W.
 rewrite (field_type 9682%num (Fuint 64) ltac:(right; right; by left)) in M.
 have Front:frontier_facts env wires frontier.
 { unfold frontier_facts,frontier. constructor; first exact (conj W Width).
   constructor; first exact (conj M Mtvec). constructor. }
 have X32:=proj2 (checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Front equations check32).
 have X64:=proj2 (checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Front equations check64).
 have Mode:=proj2 (checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Front equations direct).
 have Base:=proj2 (checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Front equations base).
 have Z1:=selected_zero 14903%num 14910%num 14909%num 14908%num ltac:(cbn [rest List.In]; tauto)
   ltac:(rewrite Mode Base; reflexivity).
 have Z2:=selected_zero 14893%num 14904%num 14903%num 14811%num ltac:(cbn [rest List.In]; tauto)
   ltac:(rewrite X64; exact Z1).
 have Z3:=selected_zero 14873%num 14895%num 14894%num 14893%num ltac:(cbn [rest List.In]; tauto)
   ltac:(rewrite X32; exact Z2).
 have Target:=selected_zero 14812%num 14872%num 14874%num 14873%num ltac:(cbn [rest List.In]; tauto)
   ltac:(rewrite Machine; exact Z3).
 by rewrite (is_zero_zeros Target) low_zeros.
Qed.
Theorem machine_mode_zero_vector :
 Store.acc 14667%num wires=from_nat 2 3 ->
 Store.acc 14551%num wires=from_nat 8 64 ->
 Store.acc 14658%num wires=zeros 64 ->
 low 64 (Store.acc 14812%num wires)=zeros 64.
Proof. move=>Mode Width Base. exact (machine_target_zero Width Base (machine_nondelegation Mode)). Qed.
End Actual.
Print Assumptions machine_nondelegation.
Print Assumptions machine_target_zero.
Print Assumptions machine_mode_zero_vector.
End IMCExceptionReferenceTarget.
