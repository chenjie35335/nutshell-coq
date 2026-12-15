From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel OriginalX0Assertion FastLoSegments NutCoreSegmentCertificates LoRFRegisterFacts TLBRegisterProjection DUTAdd64Membership.
From NutProof Require ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require Import LoExpressionFacts.
From NutProof Require BooleanNodeZero DUTMisalignmentExceptionBindings DUTMisalignmentException TypeFlowCertificates ImmediatePayloadNodeSemantics.
Module IMCExceptionSystemVector.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.

Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition positions : seq nat := [::20106;20092;20101;20098;20095;19765;19767;20108;20107;20111;20110;20115;20114;20118;20117;20123;20122;20126;20125;20130;20129;20133;20132;21980;21981;21982;21983;21984;21985;21986;21987;21988;21989;21990;21991;21992;21993;21994;21995;20109;20112;20113;20116;20119;20120;20121;20124;20127;20128;20131;20134;20135;20136;20137;20138;20139;20140;20141;20142;20143;20144;20145;20146;20147;20148;20149;20150;20151;20152;20153;20154;20173;20177;20175;20181;20163;20155;20165;20157;20167;20169;20171;20179;20159;20161].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_20106;
 lo_module_0_stmt_20092;
 lo_module_0_stmt_20101;
 lo_module_0_stmt_20098;
 lo_module_0_stmt_20095;
 lo_module_0_stmt_19765;
 lo_module_0_stmt_19767;
 lo_module_0_stmt_20108;
 lo_module_0_stmt_20107;
 lo_module_0_stmt_20111;
 lo_module_0_stmt_20110;
 lo_module_0_stmt_20115;
 lo_module_0_stmt_20114;
 lo_module_0_stmt_20118;
 lo_module_0_stmt_20117;
 lo_module_0_stmt_20123;
 lo_module_0_stmt_20122;
 lo_module_0_stmt_20126;
 lo_module_0_stmt_20125;
 lo_module_0_stmt_20130;
 lo_module_0_stmt_20129;
 lo_module_0_stmt_20133;
 lo_module_0_stmt_20132;
 lo_module_0_stmt_21980;
 lo_module_0_stmt_21981;
 lo_module_0_stmt_21982;
 lo_module_0_stmt_21983;
 lo_module_0_stmt_21984;
 lo_module_0_stmt_21985;
 lo_module_0_stmt_21986;
 lo_module_0_stmt_21987;
 lo_module_0_stmt_21988;
 lo_module_0_stmt_21989;
 lo_module_0_stmt_21990;
 lo_module_0_stmt_21991;
 lo_module_0_stmt_21992;
 lo_module_0_stmt_21993;
 lo_module_0_stmt_21994;
 lo_module_0_stmt_21995;
 lo_module_0_stmt_20109;
 lo_module_0_stmt_20112;
 lo_module_0_stmt_20113;
 lo_module_0_stmt_20116;
 lo_module_0_stmt_20119;
 lo_module_0_stmt_20120;
 lo_module_0_stmt_20121;
 lo_module_0_stmt_20124;
 lo_module_0_stmt_20127;
 lo_module_0_stmt_20128;
 lo_module_0_stmt_20131;
 lo_module_0_stmt_20134;
 lo_module_0_stmt_20135;
 lo_module_0_stmt_20136;
 lo_module_0_stmt_20137;
 lo_module_0_stmt_20138;
 lo_module_0_stmt_20139;
 lo_module_0_stmt_20140;
 lo_module_0_stmt_20141;
 lo_module_0_stmt_20142;
 lo_module_0_stmt_20143;
 lo_module_0_stmt_20144;
 lo_module_0_stmt_20145;
 lo_module_0_stmt_20146;
 lo_module_0_stmt_20147;
 lo_module_0_stmt_20148;
 lo_module_0_stmt_20149;
 lo_module_0_stmt_20150;
 lo_module_0_stmt_20151;
 lo_module_0_stmt_20152;
 lo_module_0_stmt_20153;
 lo_module_0_stmt_20154;
 lo_module_0_stmt_20173;
 lo_module_0_stmt_20177;
 lo_module_0_stmt_20175;
 lo_module_0_stmt_20181;
 lo_module_0_stmt_20163;
 lo_module_0_stmt_20155;
 lo_module_0_stmt_20165;
 lo_module_0_stmt_20157;
 lo_module_0_stmt_20167;
 lo_module_0_stmt_20169;
 lo_module_0_stmt_20171;
 lo_module_0_stmt_20179;
 lo_module_0_stmt_20159;
 lo_module_0_stmt_20161].
Definition fields : seq (VarOrder.T*nat) := [::(41531%num,1);(41530%num,1);(41529%num,1);(41528%num,1);(41527%num,1);(41525%num,1);(41524%num,1);(41522%num,1);(41521%num,1);(41520%num,1);(41519%num,1);(41518%num,1);(41517%num,1);(41516%num,1);(41515%num,1);(41514%num,1)].
Lemma types : all (fun f => TE.vtyp f.1 (LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations) == Fuint f.2) fields.
Proof. vm_compute;reflexivity. Qed.
Lemma frames : all (fun f => all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1) lo_module_0_stmts) fields.
Proof. vm_compute;reflexivity. Qed.
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filtered:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st:List.In st statements->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -slice in Member. apply(selected_nth_member (@Sskip VarOrder.T)lo_module_0_stmts positions);last exact Member.
   move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds In).
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filtered Member).
Qed.

Local Opaque LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma field_type {choices phase previous inputs states} (view:edge_view choices phase previous inputs states) id w :
 (id,w) \in fields -> TE.vtyp id (view_types view) = Fuint w.
Proof.
 move=> In. apply (lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct.
   exact (eqP ((elimT allP types) (id,w) In)).
 - exact ((elimT allP frames) (id,w) In).
Qed.
Lemma statement n : n < size statements ->
 List.In (nth (@Sskip VarOrder.T) statements n) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. intro Bound. apply pending. exact (nth_list_member _ _ _ _ Bound). Qed.

Definition targets : seq VarOrder.T := [::43310%num;43311%num;43302%num;43303%num;43301%num;43129%num;43127%num].
Lemma source_types : TypeFlowCertificates.check_type_targets targets (Fuint 1)
 (TypeFlowCertificates.propagate_node_types DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes
  (TypeFlowCertificates.frontier_type_table DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation wires := (lane_store view).
Local Notation te := (view_types view).
Definition high (id:VarOrder.T) := ~~is_zero (Store.acc id wires).
Definition word id n bs := TE.vtyp id te=Fuint n /\ Store.acc id wires=bs /\ size bs=n.

Lemma one id : TE.vtyp id te=Fuint 1 -> size (Store.acc id wires)= 1 ->
 word id 1 [::high id].
Proof.
 move=> T W. split; first exact T. split; last reflexivity.
 unfold high. move: W. destruct (Store.acc id wires) as [|b [|h rest]]; intro Width; try discriminate Width.
 destruct b;reflexivity.
Qed.

Lemma alias sink src : word src 1 [::high src] ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te wires sink (@Eref VarOrder.T src) ->
 word sink 1 [::high src].
Proof.
 move=> [T [V S]] Eq.
 have [Ty Value] := node_legacy choices phase [::] te wires _ _ Eq Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Ty,Value. rewrite T in Ty,Value.
 split; first exact Ty. split; last reflexivity.
 by rewrite Value value_ref V (fit_at_width _ _ S).
Qed.

Lemma zero sink :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te wires sink (@Econst VarOrder.T (Fuint 1) [::false]) ->
 word sink 1 [::false].
Proof.
 move=> Eq. have [Ty Value] := node_legacy choices phase [::] te wires _ _ Eq Logic.eq_refl.
 exact (conj Ty (conj Value Logic.eq_refl)).
Qed.

Lemma join sink a b u v x y : word a u x -> word b v y ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te wires sink
  (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T a) (@Eref VarOrder.T b)) ->
 word sink (u+v) (y++x).
Proof.
 move=> [TA [VA SA]] [TB [VB SB]] Eq.
 have [T E] := ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node
   choices phase [::] _ _ sink (@Eref VarOrder.T a) (@Eref VarOrder.T b)
   u v x y Logic.eq_refl Logic.eq_refl TA TB VA VB SA SB Eq.
 split; first exact T. split; first exact E. by rewrite size_cat SA SB addnC.
Qed.
Definition internal : bits := [::false;false;high 43310%num;high 43311%num;false;false;false;false;high 43302%num;high 43303%num;false;high 43301%num;false;high 43129%num;false;high 43127%num].
Definition payload : bits := [::high 41531%num;high 41530%num;high 41529%num;high 41528%num;high 41527%num;high 41525%num;high 41524%num;high 41522%num;high 41521%num;high 41520%num;high 41519%num;high 41518%num;high 41517%num;high 41516%num;high 41515%num;high 41514%num].
Lemma assembled :
 word 43278%num 16 internal /\ word 43277%num 16 payload.
Proof.
 have T43310 := DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 _ source_types 43310%num Logic.eq_refl.
 have W43310 := one _ T43310 (DUTMisalignmentException.DUTMisalignmentException.node_width view 43310%num
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43313%num)) (@Eref VarOrder.T (43312%num))) 1 (statement 0 Logic.eq_refl) T43310).
 have T43311 := DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 _ source_types 43311%num Logic.eq_refl.
 have W43311 := one _ T43311 (DUTMisalignmentException.DUTMisalignmentException.node_width view 43311%num
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41543%num)) (@Eref VarOrder.T (43326%num))) 1 (statement 1 Logic.eq_refl) T43311).
 have T43302 := DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 _ source_types 43302%num Logic.eq_refl.
 have W43302 := one _ T43302 (DUTMisalignmentException.DUTMisalignmentException.node_width view 43302%num
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43320%num)) (@Eref VarOrder.T (43319%num))) 1 (statement 2 Logic.eq_refl) T43302).
 have T43303 := DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 _ source_types 43303%num Logic.eq_refl.
 have W43303 := one _ T43303 (DUTMisalignmentException.DUTMisalignmentException.node_width view 43303%num
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43322%num)) (@Eref VarOrder.T (43319%num))) 1 (statement 3 Logic.eq_refl) T43303).
 have T43301 := DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 _ source_types 43301%num Logic.eq_refl.
 have W43301 := one _ T43301 (DUTMisalignmentException.DUTMisalignmentException.node_width view 43301%num
  (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43324%num)) (@Eref VarOrder.T (43319%num))) 1 (statement 4 Logic.eq_refl) T43301).
 have T43129 := DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 _ source_types 43129%num Logic.eq_refl.
 have W43129 := one _ T43129 (DUTMisalignmentException.DUTMisalignmentException.node_width view 43129%num
  (@Eref VarOrder.T (41490%num)) 1 (statement 5 Logic.eq_refl) T43129).
 have T43127 := DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 _ source_types 43127%num Logic.eq_refl.
 have W43127 := one _ T43127 (DUTMisalignmentException.DUTMisalignmentException.node_width view 43127%num
  (@Eref VarOrder.T (41489%num)) 1 (statement 6 Logic.eq_refl) T43127).
 have W43223 := zero 43223%num (view_nodes view 43223%num (@Econst VarOrder.T (Fuint 1) [:: false]) (statement 7 Logic.eq_refl)).
 have W43224 := zero 43224%num (view_nodes view 43224%num (@Econst VarOrder.T (Fuint 1) [:: false]) (statement 8 Logic.eq_refl)).
 have W43221 := alias 43221%num _ W43310 (view_nodes view 43221%num (@Eref VarOrder.T (43310%num)) (statement 9 Logic.eq_refl)).
 have W43222 := alias 43222%num _ W43311 (view_nodes view 43222%num (@Eref VarOrder.T (43311%num)) (statement 10 Logic.eq_refl)).
 have W43217 := zero 43217%num (view_nodes view 43217%num (@Econst VarOrder.T (Fuint 1) [:: false]) (statement 11 Logic.eq_refl)).
 have W43218 := zero 43218%num (view_nodes view 43218%num (@Econst VarOrder.T (Fuint 1) [:: false]) (statement 12 Logic.eq_refl)).
 have W43215 := zero 43215%num (view_nodes view 43215%num (@Econst VarOrder.T (Fuint 1) [:: false]) (statement 13 Logic.eq_refl)).
 have W43216 := zero 43216%num (view_nodes view 43216%num (@Econst VarOrder.T (Fuint 1) [:: false]) (statement 14 Logic.eq_refl)).
 have W43209 := alias 43209%num _ W43302 (view_nodes view 43209%num (@Eref VarOrder.T (43302%num)) (statement 15 Logic.eq_refl)).
 have W43210 := alias 43210%num _ W43303 (view_nodes view 43210%num (@Eref VarOrder.T (43303%num)) (statement 16 Logic.eq_refl)).
 have W43207 := zero 43207%num (view_nodes view 43207%num (@Econst VarOrder.T (Fuint 1) [:: false]) (statement 17 Logic.eq_refl)).
 have W43208 := alias 43208%num _ W43301 (view_nodes view 43208%num (@Eref VarOrder.T (43301%num)) (statement 18 Logic.eq_refl)).
 have W43203 := zero 43203%num (view_nodes view 43203%num (@Econst VarOrder.T (Fuint 1) [:: false]) (statement 19 Logic.eq_refl)).
 have W43204 := alias 43204%num _ W43129 (view_nodes view 43204%num (@Eref VarOrder.T (43129%num)) (statement 20 Logic.eq_refl)).
 have W43201 := zero 43201%num (view_nodes view 43201%num (@Econst VarOrder.T (Fuint 1) [:: false]) (statement 21 Logic.eq_refl)).
 have W43202 := alias 43202%num _ W43127 (view_nodes view 43202%num (@Eref VarOrder.T (43127%num)) (statement 22 Logic.eq_refl)).
 have T41531 := field_type view 41531%num 1 Logic.eq_refl.
 have W41531 := one _ T41531 (DUTMisalignmentException.DUTMisalignmentException.wire_width view 41531%num
  8002%num 1 (statement 23 Logic.eq_refl) T41531).
 have T41530 := field_type view 41530%num 1 Logic.eq_refl.
 have W41530 := one _ T41530 (DUTMisalignmentException.DUTMisalignmentException.wire_width view 41530%num
  8001%num 1 (statement 24 Logic.eq_refl) T41530).
 have T41529 := field_type view 41529%num 1 Logic.eq_refl.
 have W41529 := one _ T41529 (DUTMisalignmentException.DUTMisalignmentException.wire_width view 41529%num
  8000%num 1 (statement 25 Logic.eq_refl) T41529).
 have T41528 := field_type view 41528%num 1 Logic.eq_refl.
 have W41528 := one _ T41528 (DUTMisalignmentException.DUTMisalignmentException.wire_width view 41528%num
  7999%num 1 (statement 26 Logic.eq_refl) T41528).
 have T41527 := field_type view 41527%num 1 Logic.eq_refl.
 have W41527 := one _ T41527 (DUTMisalignmentException.DUTMisalignmentException.wire_width view 41527%num
  41526%num 1 (statement 27 Logic.eq_refl) T41527).
 have T41525 := field_type view 41525%num 1 Logic.eq_refl.
 have W41525 := one _ T41525 (DUTMisalignmentException.DUTMisalignmentException.wire_width view 41525%num
  7997%num 1 (statement 28 Logic.eq_refl) T41525).
 have T41524 := field_type view 41524%num 1 Logic.eq_refl.
 have W41524 := one _ T41524 (DUTMisalignmentException.DUTMisalignmentException.wire_width view 41524%num
  41523%num 1 (statement 29 Logic.eq_refl) T41524).
 have T41522 := field_type view 41522%num 1 Logic.eq_refl.
 have W41522 := one _ T41522 (DUTMisalignmentException.DUTMisalignmentException.wire_width view 41522%num
  7995%num 1 (statement 30 Logic.eq_refl) T41522).
 have T41521 := field_type view 41521%num 1 Logic.eq_refl.
 have W41521 := one _ T41521 (DUTMisalignmentException.DUTMisalignmentException.wire_width view 41521%num
  7994%num 1 (statement 31 Logic.eq_refl) T41521).
 have T41520 := field_type view 41520%num 1 Logic.eq_refl.
 have W41520 := one _ T41520 (DUTMisalignmentException.DUTMisalignmentException.wire_width view 41520%num
  7993%num 1 (statement 32 Logic.eq_refl) T41520).
 have T41519 := field_type view 41519%num 1 Logic.eq_refl.
 have W41519 := one _ T41519 (DUTMisalignmentException.DUTMisalignmentException.wire_width view 41519%num
  7992%num 1 (statement 33 Logic.eq_refl) T41519).
 have T41518 := field_type view 41518%num 1 Logic.eq_refl.
 have W41518 := one _ T41518 (DUTMisalignmentException.DUTMisalignmentException.wire_width view 41518%num
  7991%num 1 (statement 34 Logic.eq_refl) T41518).
 have T41517 := field_type view 41517%num 1 Logic.eq_refl.
 have W41517 := one _ T41517 (DUTMisalignmentException.DUTMisalignmentException.wire_width view 41517%num
  7990%num 1 (statement 35 Logic.eq_refl) T41517).
 have T41516 := field_type view 41516%num 1 Logic.eq_refl.
 have W41516 := one _ T41516 (DUTMisalignmentException.DUTMisalignmentException.wire_width view 41516%num
  7989%num 1 (statement 36 Logic.eq_refl) T41516).
 have T41515 := field_type view 41515%num 1 Logic.eq_refl.
 have W41515 := one _ T41515 (DUTMisalignmentException.DUTMisalignmentException.wire_width view 41515%num
  7988%num 1 (statement 37 Logic.eq_refl) T41515).
 have T41514 := field_type view 41514%num 1 Logic.eq_refl.
 have W41514 := one _ T41514 (DUTMisalignmentException.DUTMisalignmentException.wire_width view 41514%num
  7987%num 1 (statement 38 Logic.eq_refl) T41514).
 have W43308 := join 43308%num _ _ _ _ _ _ W43224 W43223 (view_nodes view 43308%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43224%num)) (@Eref VarOrder.T (43223%num))) (statement 39 Logic.eq_refl)).
 have W43309 := join 43309%num _ _ _ _ _ _ W43222 W43221 (view_nodes view 43309%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43222%num)) (@Eref VarOrder.T (43221%num))) (statement 40 Logic.eq_refl)).
 have W43304 := join 43304%num _ _ _ _ _ _ W43309 W43308 (view_nodes view 43304%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43309%num)) (@Eref VarOrder.T (43308%num))) (statement 41 Logic.eq_refl)).
 have W43306 := join 43306%num _ _ _ _ _ _ W43218 W43217 (view_nodes view 43306%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43218%num)) (@Eref VarOrder.T (43217%num))) (statement 42 Logic.eq_refl)).
 have W43307 := join 43307%num _ _ _ _ _ _ W43216 W43215 (view_nodes view 43307%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43216%num)) (@Eref VarOrder.T (43215%num))) (statement 43 Logic.eq_refl)).
 have W43305 := join 43305%num _ _ _ _ _ _ W43307 W43306 (view_nodes view 43305%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43307%num)) (@Eref VarOrder.T (43306%num))) (statement 44 Logic.eq_refl)).
 have W43293 := join 43293%num _ _ _ _ _ _ W43305 W43304 (view_nodes view 43293%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43305%num)) (@Eref VarOrder.T (43304%num))) (statement 45 Logic.eq_refl)).
 have W43299 := join 43299%num _ _ _ _ _ _ W43210 W43209 (view_nodes view 43299%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43210%num)) (@Eref VarOrder.T (43209%num))) (statement 46 Logic.eq_refl)).
 have W43300 := join 43300%num _ _ _ _ _ _ W43208 W43207 (view_nodes view 43300%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43208%num)) (@Eref VarOrder.T (43207%num))) (statement 47 Logic.eq_refl)).
 have W43295 := join 43295%num _ _ _ _ _ _ W43300 W43299 (view_nodes view 43295%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43300%num)) (@Eref VarOrder.T (43299%num))) (statement 48 Logic.eq_refl)).
 have W43297 := join 43297%num _ _ _ _ _ _ W43204 W43203 (view_nodes view 43297%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43204%num)) (@Eref VarOrder.T (43203%num))) (statement 49 Logic.eq_refl)).
 have W43298 := join 43298%num _ _ _ _ _ _ W43202 W43201 (view_nodes view 43298%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43202%num)) (@Eref VarOrder.T (43201%num))) (statement 50 Logic.eq_refl)).
 have W43296 := join 43296%num _ _ _ _ _ _ W43298 W43297 (view_nodes view 43296%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43298%num)) (@Eref VarOrder.T (43297%num))) (statement 51 Logic.eq_refl)).
 have W43294 := join 43294%num _ _ _ _ _ _ W43296 W43295 (view_nodes view 43294%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43296%num)) (@Eref VarOrder.T (43295%num))) (statement 52 Logic.eq_refl)).
 have W43278 := join 43278%num _ _ _ _ _ _ W43294 W43293 (view_nodes view 43278%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43294%num)) (@Eref VarOrder.T (43293%num))) (statement 53 Logic.eq_refl)).
 have W43291 := join 43291%num _ _ _ _ _ _ W41530 W41531 (view_nodes view 43291%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41530%num)) (@Eref VarOrder.T (41531%num))) (statement 54 Logic.eq_refl)).
 have W43292 := join 43292%num _ _ _ _ _ _ W41528 W41529 (view_nodes view 43292%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41528%num)) (@Eref VarOrder.T (41529%num))) (statement 55 Logic.eq_refl)).
 have W43287 := join 43287%num _ _ _ _ _ _ W43292 W43291 (view_nodes view 43287%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43292%num)) (@Eref VarOrder.T (43291%num))) (statement 56 Logic.eq_refl)).
 have W43289 := join 43289%num _ _ _ _ _ _ W41525 W41527 (view_nodes view 43289%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41525%num)) (@Eref VarOrder.T (41527%num))) (statement 57 Logic.eq_refl)).
 have W43290 := join 43290%num _ _ _ _ _ _ W41522 W41524 (view_nodes view 43290%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41522%num)) (@Eref VarOrder.T (41524%num))) (statement 58 Logic.eq_refl)).
 have W43288 := join 43288%num _ _ _ _ _ _ W43290 W43289 (view_nodes view 43288%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43290%num)) (@Eref VarOrder.T (43289%num))) (statement 59 Logic.eq_refl)).
 have W43279 := join 43279%num _ _ _ _ _ _ W43288 W43287 (view_nodes view 43279%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43288%num)) (@Eref VarOrder.T (43287%num))) (statement 60 Logic.eq_refl)).
 have W43285 := join 43285%num _ _ _ _ _ _ W41520 W41521 (view_nodes view 43285%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41520%num)) (@Eref VarOrder.T (41521%num))) (statement 61 Logic.eq_refl)).
 have W43286 := join 43286%num _ _ _ _ _ _ W41518 W41519 (view_nodes view 43286%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41518%num)) (@Eref VarOrder.T (41519%num))) (statement 62 Logic.eq_refl)).
 have W43281 := join 43281%num _ _ _ _ _ _ W43286 W43285 (view_nodes view 43281%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43286%num)) (@Eref VarOrder.T (43285%num))) (statement 63 Logic.eq_refl)).
 have W43283 := join 43283%num _ _ _ _ _ _ W41516 W41517 (view_nodes view 43283%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41516%num)) (@Eref VarOrder.T (41517%num))) (statement 64 Logic.eq_refl)).
 have W43284 := join 43284%num _ _ _ _ _ _ W41514 W41515 (view_nodes view 43284%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41514%num)) (@Eref VarOrder.T (41515%num))) (statement 65 Logic.eq_refl)).
 have W43282 := join 43282%num _ _ _ _ _ _ W43284 W43283 (view_nodes view 43282%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43284%num)) (@Eref VarOrder.T (43283%num))) (statement 66 Logic.eq_refl)).
 have W43280 := join 43280%num _ _ _ _ _ _ W43282 W43281 (view_nodes view 43280%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43282%num)) (@Eref VarOrder.T (43281%num))) (statement 67 Logic.eq_refl)).
 have W43277 := join 43277%num _ _ _ _ _ _ W43280 W43279 (view_nodes view 43277%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43280%num)) (@Eref VarOrder.T (43279%num))) (statement 68 Logic.eq_refl)).
 exact (conj W43278 W43277).
Qed.

Theorem combined : TE.vtyp 43251%num te=Fuint 16 /\
 Store.acc 43251%num wires=orB internal payload.
Proof.
 have [[LT [LV LW]] [RT [RV RW]]] := assembled.
 have [T V] := node_legacy choices phase [::] te wires _ _ (view_nodes view 43251%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (43278%num)) (@Eref VarOrder.T (43277%num))) (statement 69 Logic.eq_refl)) Logic.eq_refl.
 rewrite value_binary in V. cbn [LoFirrtl.type_of_fexpr] in T,V.
 rewrite LT RT in T,V. split; first exact T.
 rewrite !value_ref LV RV in V.
 cbn [LoFirrtl.ebinop_op Nat.max] in V. rewrite ?maxnn ?subnn ?zext0 in V.
 change (Store.acc 43251%num wires=LoCircuit.LoCircuit.fit (Fuint 16) (orB internal payload)) in V.
 have Size : size (orB internal payload)= 16 by rewrite size_orB LW RW maxnn.
 by rewrite V (fit_at_width _ _ Size).
Qed.

Theorem raised :
 Store.acc 42038%num wires=[::~~is_zero (orB internal payload)].
Proof.
 have [_ V] := node_legacy choices phase [::] te wires _ _ (view_nodes view 42038%num (@Eprim_unop VarOrder.T Uorr (@Eref VarOrder.T (43251%num))) (statement 70 Logic.eq_refl)) Logic.eq_refl.
 change (Store.acc 42038%num wires=LoCircuit.LoCircuit.fit (Fuint 1) [::foldr orb false (Store.acc 43251%num wires)]) in V.
 rewrite (proj2 combined) DUTMisalignmentException.DUTMisalignmentException.fold_or_zero in V.
 exact V.
Qed.
Theorem guard0 : Store.acc 43259%num wires=[::high 41531%num].
Proof.
 have [_ V] := ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te wires 43259%num 43251%num 0 0 (view_nodes view 43259%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (43251%num))) (statement 71 Logic.eq_refl)).
 rewrite (proj2 combined) in V. exact V.
Qed.
Theorem guard1 : Store.acc 43255%num wires=[::high 41530%num].
Proof.
 have [_ V] := ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te wires 43255%num 43251%num 1 1 (view_nodes view 43255%num (@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (43251%num))) (statement 72 Logic.eq_refl)).
 rewrite (proj2 combined) in V. exact V.
Qed.
Theorem guard2 : Store.acc 43257%num wires=[::high 43310%num || high 41529%num].
Proof.
 have [_ V] := ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te wires 43257%num 43251%num 2 2 (view_nodes view 43257%num (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (43251%num))) (statement 73 Logic.eq_refl)).
 rewrite (proj2 combined) in V. exact V.
Qed.
Theorem guard3 : Store.acc 43250%num wires=[::high 43311%num || high 41528%num].
Proof.
 have [_ V] := ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te wires 43250%num 43251%num 3 3 (view_nodes view 43250%num (@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (43251%num))) (statement 74 Logic.eq_refl)).
 rewrite (proj2 combined) in V. exact V.
Qed.
Theorem guard4 : Store.acc 43269%num wires=[::high 41527%num].
Proof.
 have [_ V] := ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te wires 43269%num 43251%num 4 4 (view_nodes view 43269%num (@Eprim_unop VarOrder.T (Uextr 4 4) (@Eref VarOrder.T (43251%num))) (statement 75 Logic.eq_refl)).
 rewrite (proj2 combined) in V. exact V.
Qed.
Theorem guard5 : Store.acc 43276%num wires=[::high 41525%num].
Proof.
 have [_ V] := ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te wires 43276%num 43251%num 5 5 (view_nodes view 43276%num (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (43251%num))) (statement 76 Logic.eq_refl)).
 rewrite (proj2 combined) in V. exact V.
Qed.
Theorem guard6 : Store.acc 43267%num wires=[::high 41524%num].
Proof.
 have [_ V] := ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te wires 43267%num 43251%num 6 6 (view_nodes view 43267%num (@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (43251%num))) (statement 77 Logic.eq_refl)).
 rewrite (proj2 combined) in V. exact V.
Qed.
Theorem guard7 : Store.acc 43275%num wires=[::high 41522%num].
Proof.
 have [_ V] := ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te wires 43275%num 43251%num 7 7 (view_nodes view 43275%num (@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (43251%num))) (statement 78 Logic.eq_refl)).
 rewrite (proj2 combined) in V. exact V.
Qed.
Theorem guard8 : Store.acc 43265%num wires=[::high 43302%num || high 41521%num].
Proof.
 have [_ V] := ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te wires 43265%num 43251%num 8 8 (view_nodes view 43265%num (@Eprim_unop VarOrder.T (Uextr 8 8) (@Eref VarOrder.T (43251%num))) (statement 79 Logic.eq_refl)).
 rewrite (proj2 combined) in V. exact V.
Qed.
Theorem guard9 : Store.acc 43263%num wires=[::high 43303%num || high 41520%num].
Proof.
 have [_ V] := ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te wires 43263%num 43251%num 9 9 (view_nodes view 43263%num (@Eprim_unop VarOrder.T (Uextr 9 9) (@Eref VarOrder.T (43251%num))) (statement 80 Logic.eq_refl)).
 rewrite (proj2 combined) in V. exact V.
Qed.
Theorem guard11 : Store.acc 43261%num wires=[::high 43301%num || high 41518%num].
Proof.
 have [_ V] := ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te wires 43261%num 43251%num 11 11 (view_nodes view 43261%num (@Eprim_unop VarOrder.T (Uextr 11 11) (@Eref VarOrder.T (43251%num))) (statement 81 Logic.eq_refl)).
 rewrite (proj2 combined) in V. exact V.
Qed.
Theorem guard12 : Store.acc 43253%num wires=[::high 41517%num].
Proof.
 have [_ V] := ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te wires 43253%num 43251%num 12 12 (view_nodes view 43253%num (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T (43251%num))) (statement 82 Logic.eq_refl)).
 rewrite (proj2 combined) in V. exact V.
Qed.
Theorem guard13 : Store.acc 43273%num wires=[::high 43129%num || high 41516%num].
Proof.
 have [_ V] := ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te wires 43273%num 43251%num 13 13 (view_nodes view 43273%num (@Eprim_unop VarOrder.T (Uextr 13 13) (@Eref VarOrder.T (43251%num))) (statement 83 Logic.eq_refl)).
 rewrite (proj2 combined) in V. exact V.
Qed.
Theorem guard15 : Store.acc 43271%num wires=[::high 43127%num || high 41514%num].
Proof.
 have [_ V] := ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node
   choices phase [::] te wires 43271%num 43251%num 15 15 (view_nodes view 43271%num (@Eprim_unop VarOrder.T (Uextr 15 15) (@Eref VarOrder.T (43251%num))) (statement 84 Logic.eq_refl)).
 rewrite (proj2 combined) in V. exact V.
Qed.
End Actual.
Print Assumptions combined.
Print Assumptions raised.
Print Assumptions guard2.
Print Assumptions guard3.
Print Assumptions guard11.
End IMCExceptionSystemVector.
