From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
Module DUTLSUAtomicSelectorBindings.


Definition wires : seq (VarOrder.T * fgtyp) := [::(48390%num,Fuint 64);(48345%num,Fuint 64)].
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
 mask_width:nat; mask_bits:bits; literal_width:nat; literal_bits:bits }.
Definition selector_nodes r : seq firrtl.LoCircuit.LoCircuit.stmt := [::
 @Snode VarOrder.T (mask_id r) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (source_id r)) (@Econst VarOrder.T (Fuint (mask_width r)) (mask_bits r)));
 @Snode VarOrder.T (guard_id r) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint (literal_width r)) (literal_bits r)) (@Eref VarOrder.T (mask_id r)))].
Definition selectors : seq selector := [::{|guard_id:=(50871%num);mask_id:=(51174%num);source_id:=(48390%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; true; true; true; true; true; false; false; true; true; true; true; true];literal_width:=29;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]|};
{|guard_id:=(50873%num);mask_id:=(51173%num);source_id:=(48390%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; true; true; true; true; true; false; false; true; true; true; true; true];literal_width:=29;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]|};
{|guard_id:=(50875%num);mask_id:=(51172%num);source_id:=(48390%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=29;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true]|};
{|guard_id:=(50877%num);mask_id:=(51171%num);source_id:=(48390%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=29;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true]|};
{|guard_id:=(50879%num);mask_id:=(51170%num);source_id:=(48390%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=28;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true]|};
{|guard_id:=(50881%num);mask_id:=(51169%num);source_id:=(48390%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=14;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true]|};
{|guard_id:=(50883%num);mask_id:=(51168%num);source_id:=(48390%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=30;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]|};
{|guard_id:=(50885%num);mask_id:=(51167%num);source_id:=(48390%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=31;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true]|};
{|guard_id:=(50887%num);mask_id:=(51166%num);source_id:=(48390%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=31;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]|};
{|guard_id:=(50889%num);mask_id:=(51165%num);source_id:=(48390%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=32;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]|};
{|guard_id:=(50891%num);mask_id:=(51164%num);source_id:=(48390%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=32;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; true]|};
{|guard_id:=(50893%num);mask_id:=(51163%num);source_id:=(48390%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=32;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true]|};
{|guard_id:=(50895%num);mask_id:=(51162%num);source_id:=(48390%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=32;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true]|};
{|guard_id:=(49486%num);mask_id:=(49789%num);source_id:=(48345%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; true; true; true; true; true; false; false; true; true; true; true; true];literal_width:=29;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]|};
{|guard_id:=(49488%num);mask_id:=(49788%num);source_id:=(48345%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; true; true; true; true; true; false; false; true; true; true; true; true];literal_width:=29;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]|};
{|guard_id:=(49490%num);mask_id:=(49787%num);source_id:=(48345%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=29;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true]|};
{|guard_id:=(49492%num);mask_id:=(49786%num);source_id:=(48345%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=29;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true]|};
{|guard_id:=(49494%num);mask_id:=(49785%num);source_id:=(48345%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=28;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true]|};
{|guard_id:=(49496%num);mask_id:=(49784%num);source_id:=(48345%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=14;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true]|};
{|guard_id:=(49498%num);mask_id:=(49783%num);source_id:=(48345%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=30;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]|};
{|guard_id:=(49500%num);mask_id:=(49782%num);source_id:=(48345%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=31;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true]|};
{|guard_id:=(49502%num);mask_id:=(49781%num);source_id:=(48345%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=31;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]|};
{|guard_id:=(49504%num);mask_id:=(49780%num);source_id:=(48345%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=32;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]|};
{|guard_id:=(49506%num);mask_id:=(49779%num);source_id:=(48345%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=32;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; true]|};
{|guard_id:=(49508%num);mask_id:=(49778%num);source_id:=(48345%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=32;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true]|};
{|guard_id:=(49510%num);mask_id:=(49777%num);source_id:=(48345%num);mask_width:=32;mask_bits:=[:: true; true; true; true; true; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true];literal_width:=32;literal_bits:=[:: true; true; true; true; false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true]|}].
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := flatten(map selector_nodes selectors).
Definition positions : seq nat := [::10538;10539;10540;10541;10542;10543;10544;10545;10546;10547;10548;10549;10550;10551;10552;10553;10554;10555;10556;10557;10558;10559;10560;10561;10562;10563;12085;12086;12087;12088;12089;12090;12091;12092;12093;12094;12095;12096;12097;12098;12099;12100;12101;12102;12103;12104;12105;12106;12107;12108;12109;12110].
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
Lemma selector_facts : List.Forall (fun r =>
 mask_width r <= 64 /\ size(mask_bits r)=mask_width r /\
 literal_width r <= 64 /\ size(literal_bits r)=literal_width r /\
 low 7 (zext (64-mask_width r)(mask_bits r))=ones 7 /\
 low 7 (zext (64-literal_width r)(literal_bits r))=from_nat 7 47 /\
 List.In(source_id r,Fuint 64) wires) selectors.
Proof. unfold selectors. repeat (apply List.Forall_cons; [vm_compute; intuition congruence|]). constructor. Qed.
Lemma selector_node_pending r statement : List.In r selectors -> List.In statement(selector_nodes r) -> List.In statement(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 intros Row Node. apply member_pending.
 unfold statements, flatten. apply List.in_concat. exists(selector_nodes r). split; last exact Node.
 exact(List.in_map _ _ _ Row).
Qed.
End DUTLSUAtomicSelectorBindings.
