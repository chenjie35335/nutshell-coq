From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
From NutProof Require DUTMemoryInstructionRowsBindings ReferenceMemoryWidthByClass.
Module ReferenceMemoryInstructionRowsBindings.


Definition wires : seq (VarOrder.T * fgtyp) := [::].
Lemma initial_types : all OX_T.wire_initial_check wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma outside_full : all (fun kv=>all (OX_X.type_node_outside kv.1) lo_module_0_stmts) wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma outside_pending : all (fun kv=>all (OX_X.type_node_outside kv.1) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)) wires = true.
Proof.
 apply (@OX_T.all_implication (VarOrder.T * fgtyp)
  (fun kv=>all (OX_X.type_node_outside kv.1) lo_module_0_stmts)
  (fun kv=>all (OX_X.type_node_outside kv.1) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)) wires); [|exact outside_full].
 intros kv Outside. unfold firrtl.LoCircuit.LoCircuit.pending.
 exact (@OX_T.all_filter_preserve firrtl.LoCircuit.LoCircuit.stmt (OX_X.type_node_outside kv.1) _ lo_module_0_stmts Outside).
Qed.
Record selector := { guard_id:VarOrder.T; mask_id:VarOrder.T; source_id:VarOrder.T;
 mask_width:nat; mask_bits:bits; literal_width:nat; literal_bits:bits; class_guard:VarOrder.T; reference_width:nat; partner:option(VarOrder.T*VarOrder.T) }.
Definition selector_nodes r : seq firrtl.LoCircuit.LoCircuit.stmt := [::
 @Snode VarOrder.T (mask_id r) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (source_id r)) (@Econst VarOrder.T (Fuint (mask_width r)) (mask_bits r)));
 @Snode VarOrder.T (guard_id r) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint (literal_width r)) (literal_bits r)) (@Eref VarOrder.T (mask_id r)))].
Definition extra_nodes r : seq firrtl.LoCircuit.LoCircuit.stmt := match partner r with
 | None=>[::]
 | Some(p,field)=>[::
 @Snode VarOrder.T p (@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T field)(@Econst VarOrder.T(Fuint 1)[::false]));
 @Snode VarOrder.T(class_guard r)(@Eprim_binop VarOrder.T Band (@Eref VarOrder.T(guard_id r))(@Eref VarOrder.T p))]
 end.
Definition selector_all_nodes r := selector_nodes r ++ extra_nodes r.
Definition selectors : seq selector := [::{|guard_id:=30795%num;mask_id:=40397%num;source_id:=14936%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=6;literal_bits:=[:: true; true; false; false; false; true];class_guard:=30795%num;reference_width:=8;partner:=None|};
{|guard_id:=30547%num;mask_id:=40398%num;source_id:=14936%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=13;literal_bits:=[:: true; true; false; false; false; true; false; false; false; false; false; false; true];class_guard:=30547%num;reference_width:=16;partner:=None|};
{|guard_id:=30298%num;mask_id:=40399%num;source_id:=14936%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=14;literal_bits:=[:: true; true; false; false; false; true; false; false; false; false; false; false; false; true];class_guard:=30298%num;reference_width:=32;partner:=None|};
{|guard_id:=28098%num;mask_id:=40419%num;source_id:=14936%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=14;literal_bits:=[:: true; true; false; false; false; true; false; false; false; false; false; false; true; true];class_guard:=28098%num;reference_width:=64;partner:=None|};
{|guard_id:=27562%num;mask_id:=39792%num;source_id:=14936%num;mask_width:=16;mask_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];literal_width:=16;literal_bits:=[:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true];class_guard:=27562%num;reference_width:=32;partner:=None|};
{|guard_id:=26844%num;mask_id:=39813%num;source_id:=14936%num;mask_width:=16;mask_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];literal_width:=16;literal_bits:=[:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true];class_guard:=26844%num;reference_width:=32;partner:=None|};
{|guard_id:=24549%num;mask_id:=40004%num;source_id:=14936%num;mask_width:=16;mask_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];literal_width:=16;literal_bits:=[:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];class_guard:=24549%num;reference_width:=64;partner:=None|};
{|guard_id:=23905%num;mask_id:=40025%num;source_id:=14936%num;mask_width:=16;mask_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];literal_width:=16;literal_bits:=[:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true];class_guard:=23905%num;reference_width:=64;partner:=None|};
{|guard_id:=32400%num;mask_id:=40392%num;source_id:=14936%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=2;literal_bits:=[:: true; true];class_guard:=32400%num;reference_width:=8;partner:=None|};
{|guard_id:=32041%num;mask_id:=40393%num;source_id:=14936%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=13;literal_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; true];class_guard:=32041%num;reference_width:=16;partner:=None|};
{|guard_id:=31682%num;mask_id:=40394%num;source_id:=14936%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=14;literal_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true];class_guard:=31682%num;reference_width:=32;partner:=None|};
{|guard_id:=31377%num;mask_id:=40395%num;source_id:=14936%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=15;literal_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; false; true];class_guard:=31377%num;reference_width:=8;partner:=None|};
{|guard_id:=31021%num;mask_id:=40396%num;source_id:=14936%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=15;literal_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; true; false; true];class_guard:=31021%num;reference_width:=16;partner:=None|};
{|guard_id:=28704%num;mask_id:=40418%num;source_id:=14936%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=15;literal_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true];class_guard:=28704%num;reference_width:=32;partner:=None|};
{|guard_id:=28347%num;mask_id:=40512%num;source_id:=14936%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=14;literal_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; true; true];class_guard:=28347%num;reference_width:=64;partner:=None|};
{|guard_id:=40691%num;mask_id:=40693%num;source_id:=14936%num;mask_width:=16;mask_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];literal_width:=15;literal_bits:=[:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true];class_guard:=27790%num;reference_width:=32;partner:=Some(40690%num,40692%num)|};
{|guard_id:=27167%num;mask_id:=40871%num;source_id:=14936%num;mask_width:=16;mask_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];literal_width:=15;literal_bits:=[:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true];class_guard:=27167%num;reference_width:=32;partner:=None|};
{|guard_id:=41050%num;mask_id:=41052%num;source_id:=14936%num;mask_width:=16;mask_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];literal_width:=15;literal_bits:=[:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true];class_guard:=24778%num;reference_width:=64;partner:=Some(41049%num,41051%num)|};
{|guard_id:=24204%num;mask_id:=41230%num;source_id:=14936%num;mask_width:=16;mask_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];literal_width:=15;literal_bits:=[:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true];class_guard:=24204%num;reference_width:=64;partner:=None|}].
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := flatten(map selector_all_nodes selectors).
Definition positions : seq nat := [::24123;24124;24118;24119;24113;24114;24022;24023;24828;24829;24804;24805;24594;24595;24570;24571;24144;24145;24140;24141;24136;24137;24132;24133;24128;24129;24029;24030;23783;23784;23574;23575;23577;23578;23368;23369;23159;23160;23162;23163;22950;22951].
Lemma selected_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_bounds : all (fun i=>i<size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_filter : all x0_pending_filter statements = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma selected_nth_member {A : Type} (default : A) xs indices :
 (forall i, List.In i indices -> (i < size xs)%nat) ->
 forall x, List.In x (map (nth default xs) indices) -> List.In x xs.
Proof.
 intros Bounds x Member. apply List.in_map_iff in Member as [i [Equal Member]].
 subst x. exact (nth_list_member _ _ _ _ (Bounds i Member)).
Qed.
Lemma member_pending st : List.In st statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Member' := Member. rewrite <- selected_slice in Member'.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + intros i In. exact (OX_N.all_list_member _ _ _ _ selected_bounds In).
   + exact Member'.
 - exact (OX_N.all_list_member _ _ _ _ selected_filter Member).
Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.pending.
Ltac member := apply member_pending; cbn [statements List.In]; tauto.
Lemma wire_type choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier width :
 List.In (identifier,Fuint width) wires -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width.
Proof.
 move=> Member.
 have Initial:=OX_N.all_list_member _ _ _ _ initial_types Member.
 have Outside:=OX_N.all_list_member _ _ _ _ outside_pending Member.
 cbn [OX_T.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 have Frame:TE.find identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=TE.find identifier (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply OX_X.x0_settle_type_frame; [exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_settle view)|exact Outside]. }
 have Converted:=type_find_congruence identifier _ _ Frame.
 by rewrite Converted Initial.
Qed.
Print Assumptions wire_type.
Record row_facts (r:selector) : Prop := {
 mask_bound:mask_width r <= 32;
 mask_size:size(mask_bits r)=mask_width r;
 literal_bound:literal_width r <= 32;
 literal_size:size(literal_bits r)=literal_width r;
 mask_padded_size:size(zext(32-mask_width r)(mask_bits r))=32;
 literal_padded_size:size(zext(32-literal_width r)(literal_bits r))=32;
 mask_low:low 32(zext(32-mask_width r)(mask_bits r))=zext(32-mask_width r)(mask_bits r);
 literal_low:low 32(zext(32-literal_width r)(literal_bits r))=zext(32-literal_width r)(literal_bits r);
 source_identifier:source_id r = 14936%num;
 class_shape:match partner r with None=>class_guard r=guard_id r|Some _=>True end
}.
Lemma selectors_facts : List.Forall row_facts selectors.
Proof. unfold selectors. repeat(apply List.Forall_cons;[constructor;vm_compute;intuition congruence|]). constructor. Qed.
Lemma guard_width_table : map(fun r=>(class_guard r,reference_width r)) selectors=ReferenceMemoryWidthByClass.ReferenceMemoryWidthByClass.guard_widths.
Proof. vm_compute. reflexivity. Qed.

Definition selected_width d := match Nat.modulo (NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.function_tag d) 4 with 0=>8|1=>16|2=>32|_=>64 end.
Lemma selected_width_legal d : List.In(selected_width d)[::8;16;32;64].
Proof. unfold selected_width. destruct(Nat.modulo (NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.function_tag d) 4) as [|[|[|n]]];cbn[List.In];tauto. Qed.
Definition compatible d r := (reference_width r == selected_width d) ||
 (andB (zext(32-NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_width d)(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_bits d))(zext(32-mask_width r)(mask_bits r)) !=
  andB (zext(32-literal_width r)(literal_bits r))(zext(32-NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_width d)(NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_bits d))).
Lemma compatibility : all(fun d=>all(compatible d) selectors) NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors=true.
Proof. vm_compute. reflexivity. Qed.
Lemma row_node_pending r statement : List.In r selectors -> List.In statement(selector_all_nodes r) -> List.In statement(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 intros Row Node. apply member_pending.
 unfold statements, flatten. apply List.in_concat. exists(selector_all_nodes r). split; last exact Node.
 exact(List.in_map _ _ _ Row).
Qed.
Lemma selector_node_pending r st : List.In r selectors -> List.In st(selector_nodes r) -> List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. intros Row Node. apply(row_node_pending r); first exact Row. unfold selector_all_nodes. apply List.in_or_app. left. exact Node. Qed.
Lemma extra_node_pending r st : List.In r selectors -> List.In st(extra_nodes r) -> List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. intros Row Node. apply(row_node_pending r); first exact Row. unfold selector_all_nodes. apply List.in_or_app. right. exact Node. Qed.
End ReferenceMemoryInstructionRowsBindings.
