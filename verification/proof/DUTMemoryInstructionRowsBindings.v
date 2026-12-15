From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
From NutProof Require DUTMemoryFunctionSelection.
Module DUTMemoryInstructionRowsBindings.


Definition wires : seq (VarOrder.T * fgtyp) := [::(48390%num,Fuint 64)].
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
 mask_width:nat; mask_bits:bits; literal_width:nat; literal_bits:bits; function_tag:nat }.
Definition selector_nodes r : seq firrtl.LoCircuit.LoCircuit.stmt := [::
 @Snode VarOrder.T (mask_id r) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (source_id r)) (@Econst VarOrder.T (Fuint (mask_width r)) (mask_bits r)));
 @Snode VarOrder.T (guard_id r) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint (literal_width r)) (literal_bits r)) (@Eref VarOrder.T (mask_id r)))].
Definition selectors : seq selector := [::{|guard_id:=50721%num;mask_id:=51249%num;source_id:=48390%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=2;literal_bits:=[:: true; true];function_tag:=0|};
{|guard_id:=50723%num;mask_id:=51248%num;source_id:=48390%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=13;literal_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; true];function_tag:=1|};
{|guard_id:=50725%num;mask_id:=51247%num;source_id:=48390%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=14;literal_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true];function_tag:=2|};
{|guard_id:=50727%num;mask_id:=51246%num;source_id:=48390%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=15;literal_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; false; true];function_tag:=4|};
{|guard_id:=50729%num;mask_id:=51245%num;source_id:=48390%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=15;literal_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; true; false; true];function_tag:=5|};
{|guard_id:=50731%num;mask_id:=51244%num;source_id:=48390%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=6;literal_bits:=[:: true; true; false; false; false; true];function_tag:=8|};
{|guard_id:=50733%num;mask_id:=51243%num;source_id:=48390%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=13;literal_bits:=[:: true; true; false; false; false; true; false; false; false; false; false; false; true];function_tag:=9|};
{|guard_id:=50735%num;mask_id:=51242%num;source_id:=48390%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=14;literal_bits:=[:: true; true; false; false; false; true; false; false; false; false; false; false; false; true];function_tag:=10|};
{|guard_id:=50755%num;mask_id:=51232%num;source_id:=48390%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=15;literal_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true];function_tag:=6|};
{|guard_id:=50757%num;mask_id:=51231%num;source_id:=48390%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=14;literal_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; true; true];function_tag:=3|};
{|guard_id:=50759%num;mask_id:=51230%num;source_id:=48390%num;mask_width:=15;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true];literal_width:=14;literal_bits:=[:: true; true; false; false; false; true; false; false; false; false; false; false; true; true];function_tag:=11|};
{|guard_id:=50793%num;mask_id:=51213%num;source_id:=48390%num;mask_width:=16;mask_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];literal_width:=15;literal_bits:=[:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true];function_tag:=2|};
{|guard_id:=50795%num;mask_id:=51212%num;source_id:=48390%num;mask_width:=16;mask_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];literal_width:=15;literal_bits:=[:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true];function_tag:=3|};
{|guard_id:=50797%num;mask_id:=51211%num;source_id:=48390%num;mask_width:=16;mask_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];literal_width:=16;literal_bits:=[:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true];function_tag:=10|};
{|guard_id:=50799%num;mask_id:=51210%num;source_id:=48390%num;mask_width:=16;mask_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];literal_width:=16;literal_bits:=[:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true];function_tag:=11|};
{|guard_id:=50839%num;mask_id:=51190%num;source_id:=48390%num;mask_width:=16;mask_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];literal_width:=15;literal_bits:=[:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true];function_tag:=2|};
{|guard_id:=50841%num;mask_id:=51189%num;source_id:=48390%num;mask_width:=16;mask_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];literal_width:=15;literal_bits:=[:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true];function_tag:=3|};
{|guard_id:=50853%num;mask_id:=51183%num;source_id:=48390%num;mask_width:=16;mask_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];literal_width:=16;literal_bits:=[:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true];function_tag:=10|};
{|guard_id:=50855%num;mask_id:=51182%num;source_id:=48390%num;mask_width:=16;mask_bits:=[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];literal_width:=16;literal_bits:=[:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true];function_tag:=11|}].
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := flatten(map selector_nodes selectors).
Definition positions : seq nat := [::10388;10389;10390;10391;10392;10393;10394;10395;10396;10397;10398;10399;10400;10401;10402;10403;10422;10423;10424;10425;10426;10427;10460;10461;10462;10463;10464;10465;10466;10467;10506;10507;10508;10509;10520;10521;10522;10523].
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
 mask_bound:mask_width r <= 64;
 mask_size:size(mask_bits r)=mask_width r;
 literal_bound:literal_width r <= 64;
 literal_size:size(literal_bits r)=literal_width r;
 mask_bound32:mask_width r <= 32;
 literal_bound32:literal_width r <= 32;
 mask_project:low 32(zext(64-mask_width r)(mask_bits r))=zext(32-mask_width r)(mask_bits r);
 literal_project:low 32(zext(64-literal_width r)(literal_bits r))=zext(32-literal_width r)(literal_bits r);
 source_member:List.In(source_id r,Fuint 64) wires;
 source_identifier:source_id r=48390%num
}.
Lemma selectors_facts : List.Forall row_facts selectors.
Proof.
 unfold selectors.
 repeat (apply List.Forall_cons; [constructor;vm_compute;intuition congruence|]).
 constructor.
Qed.
Lemma memory_row_table : map(fun r=>(guard_id r,function_tag r)) selectors=
 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.memory_rows.
Proof. vm_compute. reflexivity. Qed.
Lemma selector_node_pending r statement : List.In r selectors -> List.In statement(selector_nodes r) -> List.In statement(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 intros Row Node. apply member_pending.
 unfold statements, flatten. apply List.in_concat. exists(selector_nodes r). split; last exact Node.
 exact(List.in_map _ _ _ Row).
Qed.
End DUTMemoryInstructionRowsBindings.
