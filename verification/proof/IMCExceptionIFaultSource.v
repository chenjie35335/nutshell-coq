From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel OriginalX0Assertion FastLoSegments NutCoreSegmentCertificates LoRFRegisterFacts TLBRegisterProjection DUTAdd64Membership.
From NutProof Require ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require Import LoExpressionFacts.
From NutProof Require BooleanNodeZero .
Module IMCExceptionIFaultSource.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module E:=LoRFRegisterFacts.LoRFRegisterFacts.
Module NF:=LoFormalNodeEquations.LoFormalNodeEquations.

Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition positions : seq nat := [::59249;65020;58866;58867;58868;58903;58904;58909;58975;64545;15583;9572;15745;13867].
Definition statements : seq C.stmt := [::lo_module_0_stmt_59249;
 lo_module_0_stmt_65020;
 lo_module_0_stmt_58866;
 lo_module_0_stmt_58867;
 lo_module_0_stmt_58868;
 lo_module_0_stmt_58903;
 lo_module_0_stmt_58904;
 lo_module_0_stmt_58909;
 lo_module_0_stmt_58975;
 lo_module_0_stmt_64545;
 lo_module_0_stmt_15583;
 lo_module_0_stmt_9572;
 lo_module_0_stmt_15745;
 lo_module_0_stmt_13867].
Definition fields : seq (VarOrder.T*nat) := [::(161%num,1);(162%num,1);(5842%num,1);(1321%num,1);(1322%num,1);(46583%num,1);(46359%num,1);(46360%num,1)].
Lemma types : all (fun f => TE.vtyp f.1 (C.type_env lo_module_0_ports nut_segment_declarations) == Fuint f.2) fields.
Proof. vm_compute;reflexivity. Qed.
Lemma frames : all (fun f => all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1) lo_module_0_stmts) fields.
Proof. vm_compute;reflexivity. Qed.
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filtered:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma pending st:List.In st statements->List.In st(C.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold C.pending. apply List.filter_In. split.
 - rewrite -slice in Member. apply(selected_nth_member (@Sskip VarOrder.T)lo_module_0_stmts positions);last exact Member.
   move=>n In. exact(NF.all_list_member _ _ _ _ bounds In).
 - exact(NF.all_list_member _ _ _ _ filtered Member).
Qed.

Local Opaque C.pending C.type_env TE.vtyp.
Lemma field_type {choices phase previous inputs states} (view:edge_view choices phase previous inputs states) id w :
 (id,w) \in fields -> TE.vtyp id (view_types view) = Fuint w.
Proof.
 move=> In. apply (lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct.
   exact (eqP ((elimT allP types) (id,w) In)).
 - exact ((elimT allP frames) (id,w) In).
Qed.
Lemma statement n : n < size statements ->
 List.In (nth (@Sskip VarOrder.T) statements n) (C.pending lo_module_0_stmts).
Proof. intro Bound. apply pending. exact (nth_list_member _ _ _ _ Bound). Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation wires := (lane_store view).
Local Notation te := (view_types view).
(* The real sink 162 is driven by the literal false at 161. This
   eliminates 5843 without a premise about translation or privilege. *)
Lemma tied_off : Store.acc 162%num wires = [::false].
Proof.
 have [word [Eval Out]] := view_connections view 161%num (@Econst VarOrder.T (Fuint 1) [:: false]) (statement 0 Logic.eq_refl).
 change (Some [::false] = Some word) in Eval. injection Eval as Same.
 rewrite -Same (field_type view 161%num 1 Logic.eq_refl) in Out.
 by rewrite (lane_reference_connection view 162%num 161%num 1 (statement 1 Logic.eq_refl) (field_type view 162%num 1 Logic.eq_refl)) Out.
Qed.
Theorem itlb_zero :
 Store.acc 5843%num wires = [::false] /\ Store.acc 5780%num wires = [::false].
Proof.
 have T5842 := field_type view 5842%num 1 Logic.eq_refl.
 have T5867 := proj1 (view_nodes view 5867%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5868%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true])) (statement 2 Logic.eq_refl)).
 change (TE.vtyp 5867%num te = Fuint 1) in T5867.
 have T5866 := proj1 (view_nodes view 5866%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (168%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) (statement 3 Logic.eq_refl)).
 change (TE.vtyp 5866%num te = Fuint 1) in T5866.
 have T5845 := proj1 (view_nodes view 5845%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5867%num)) (@Eref VarOrder.T (5866%num))) (statement 4 Logic.eq_refl)).
 cbn [LoFirrtl.type_of_fexpr] in T5845. rewrite T5867 T5866 in T5845.
 change (TE.vtyp 5845%num te = Fuint 1) in T5845.
 have T5844 := proj1 (view_nodes view 5844%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5842%num)) (@Eref VarOrder.T (5845%num))) (statement 5 Logic.eq_refl)).
 cbn [LoFirrtl.type_of_fexpr] in T5844. rewrite T5842 T5845 in T5844.
 change (TE.vtyp 5844%num te = Fuint 1) in T5844.
 have Gate := BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] te wires
   5843%num 5844%num 162%num T5844 (field_type view 162%num 1 Logic.eq_refl)
   (or_intror tied_off) (view_nodes view 5843%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5844%num)) (@Eref VarOrder.T (162%num))) (statement 6 Logic.eq_refl)).
 split; first exact Gate.
 have [_ Value] := node_legacy choices phase [::] te wires _ _ (view_nodes view 5780%num (@Emux VarOrder.T (@Eref VarOrder.T (5843%num)) (@Eref VarOrder.T (5842%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) (statement 7 Logic.eq_refl)) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal Gate in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite T5842 in Value.
 exact Value.
Qed.

Theorem fetch_input :
 TE.vtyp 48283%num te = Fuint 1 /\ Store.acc 48283%num wires = [::false].
Proof.
 have [T E] := node_legacy choices phase [::] te wires _ _ (view_nodes view 48283%num (@Eref VarOrder.T (46360%num)) (statement 13 Logic.eq_refl)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T,E.
 have Last := field_type view 46360%num 1 Logic.eq_refl.
 rewrite Last in T. rewrite Last value_ref in E.
 split; first exact T. rewrite E.
 rewrite (lane_reference_connection view 46360%num 46359%num 1 (statement 12 Logic.eq_refl) (field_type view 46360%num 1 Logic.eq_refl)).
 rewrite (lane_reference_connection view 46359%num 46583%num 1 (statement 11 Logic.eq_refl) (field_type view 46359%num 1 Logic.eq_refl)).
 rewrite (lane_reference_connection view 46583%num 1322%num 1 (statement 10 Logic.eq_refl) (field_type view 46583%num 1 Logic.eq_refl)).
 rewrite (lane_reference_connection view 1322%num 1321%num 1 (statement 9 Logic.eq_refl) (field_type view 1322%num 1 Logic.eq_refl)).
 rewrite (lane_reference_connection view 1321%num 5780%num 1 (statement 8 Logic.eq_refl) (field_type view 1321%num 1 Logic.eq_refl)).
 by rewrite (proj2 itlb_zero).
Qed.
End Actual.
Print Assumptions itlb_zero.
Print Assumptions fetch_input.
End IMCExceptionIFaultSource.
