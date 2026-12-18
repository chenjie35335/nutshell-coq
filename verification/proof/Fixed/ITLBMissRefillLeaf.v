From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBTypeQuery ITLBMissRefillMaskCone TLBAccessedBits.
Module ITLBMissRefillLeaf.

Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition positions : seq nat := [::95744].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_95744].
Definition pending_filter st := match st with
 | Sskip | Swire _ _ | Sreg _ => false
 | Sfcnct v _ | Sinvalid v => ~~ (v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end.
Lemma selected_statements : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute; reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute; reflexivity. Qed.
Lemma checked : all pending_filter statements.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma member st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> InList. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Present := InList. rewrite -selected_statements in Present.
   apply (selected_nth_member (@Sskip VarOrder.T) _ positions); last exact Present.
   move=> i I. exact (N.all_list_member _ _ _ _ bounds I).
 - exact (N.all_list_member _ _ _ _ checked InList).
Qed.
Lemma input_wire : check_wire S.table S.base 5762%num 4.
Proof. vm_compute; reflexivity. Qed.
Lemma flags_checked : ITLBTypeQuery.ITLBTypeQuery.checked 6845%num(Fuint 8)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma node_member : List.In (@Snode VarOrder.T 6836%num
 (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T 6846%num)(@Eref VarOrder.T 6845%num)))statements.
Proof. unfold statements; by left. Qed.
Theorem accessed choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs previous -> nth false (Store.acc 6836%num(lane_store view)) 6=true.
Proof.
 move=> Init Trace.
 have Command:=ITLBRequestCommandHistory.ITLBRequestCommandHistory.actual choices init start xs phase previous sample states view Init Trace.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have InputType:=wire Snap 5762%num 4 input_wire.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(view_types view)(lane_store view)ITLBMissRefillMaskCone.ITLBMissRefillMaskCone.frontier.
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,ITLBMissRefillMaskCone.ITLBMissRefillMaskCone.frontier.
   constructor; last constructor. exact(conj InputType Command). }
 have[MaskType Mask]:=ITLBMissRefillMaskCone.ITLBMissRefillMaskCone.control_value view 6846%num(Fuint 8)
 TLBAccessedBits.TLBAccessedBits.accessed_mask Front ltac:(unfold ITLBMissRefillMaskCone.ITLBMissRefillMaskCone.targets; by left).
 have FlagsType:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 6845%num(Fuint 8)flags_checked.
 have[_ Word]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::]
 (view_types view)(lane_store view)6836%num _ (view_nodes view _ _ (member _ node_member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Word. rewrite MaskType FlagsType in Word.
 rewrite LoExpressionFacts.value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Word.
 cbn[LoFirrtl.type_of_fexpr]in Word. rewrite MaskType FlagsType Mask in Word.
 exact(Logic.eq_trans(f_equal(fun w=>nth false w 6)Word)(TLBAccessedBits.TLBAccessedBits.masked_accessed _)).
Qed.
Print Assumptions accessed.
End ITLBMissRefillLeaf.
