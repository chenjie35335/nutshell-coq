From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts TypeFlowCertificates DUTAdd64Membership.
From NutProof Require ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane NutCoreValidIfEdgeTypes.
From NutProof Require IMCExceptionPriority.
Module IMCExceptionPriorityPrefix.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionPriority.IMCExceptionPriority.
Definition fields : seq (VarOrder.T*fgtyp) := [::(43274%num,Fuint 3);(41363%num,Fuint 6);(43272%num,Fuint 3);(37985%num,Fuint 6);(43270%num,Fuint 4);(36493%num,Fuint 6);(43268%num,Fuint 4);(36323%num,Fuint 6);(43266%num,Fuint 4);(36299%num,Fuint 6);(43264%num,Fuint 4);(36291%num,Fuint 6);(43262%num,Fuint 4);(36284%num,Fuint 6);(43260%num,Fuint 4);(36278%num,Fuint 6);(43258%num,Fuint 4);(36073%num,Fuint 6);(43256%num,Fuint 4);(35028%num,Fuint 6);(43254%num,Fuint 4);(35025%num,Fuint 6);(43252%num,Fuint 4);(35019%num,Fuint 6);(43249%num,Fuint 4);(35014%num,Fuint 6);(42652%num,Fuint 4);(14917%num,Fuint 6)].
Definition result := propagate_node_types nodes NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table.
Definition checked := match result with
 | Some table=>all (fun f=>TE.find f.1 table==Some f.2) fields
 | None=>false end.
Lemma certificate : checked=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts nodes TE.vtyp
 NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table.
Lemma pending st : List.In st nodes -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>In. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -slice in In. apply(selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions);last exact In.
   move=>i Member. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Member).
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags In).
Qed.
Local Opaque LoCircuit.LoCircuit.pending.
Section Types.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma equations : List.Forall (type_node_equation (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) nodes.
Proof.
 apply List.Forall_forall. move=>st In.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags In.
 destruct st;try discriminate. exact(proj1(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (pending _ In))).
Qed.
Theorem field_type id w : (id,Fuint w) \in fields ->
 TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint w.
Proof.
 move=>Member. have Check:=certificate. unfold checked in Check.
 case Run:result=>[table|] in Check;last discriminate.
 unfold result in Run.
 have Agree:=propagated_types_agree nodes (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) equations
   NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table table
   (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_initial_agreement view) Run.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ (id,Fuint w) Check.
 apply Agree. apply/eqP. apply Found.
 move:Member. clear. elim: fields=>[|a tail IH];first by [].
 rewrite in_cons. move/orP=>[/eqP E|H];first by subst a;left.
 right. exact(IH H).
Qed.
End Types.
Section Actual.
Context {choices p q older i s later j t}
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p older i s)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices q later j t).
Local Notation d := (ActualRegisterLane.ActualRegisterLane.lane_store dut).
Local Notation r := (ActualRegisterLane.ActualRegisterLane.lane_store reference).
(* A selected stage ignores the entire lower-priority tail. Only types,
   actual active guards and the two selected literal encodings are needed. *)
Theorem winning_stage x y g h dx ry u w width data literal :
 List.In (@Snode VarOrder.T x (@Emux VarOrder.T (@Eref VarOrder.T g)
   (@Econst VarOrder.T (Fuint width) data) (@Eref VarOrder.T dx))) (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 List.In (@Snode VarOrder.T y (@Emux VarOrder.T (@Eref VarOrder.T h)
   (@Econst VarOrder.T (Fuint 5) literal) (@Eref VarOrder.T ry))) (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp dx (ActualFlatEdgeView.ActualFlatEdgeView.view_types dut)=Fuint u ->
 TE.vtyp ry (ActualFlatEdgeView.ActualFlatEdgeView.view_types reference)=Fuint 6 ->
 maxn width u=w -> Nat.max width u=w ->
 coded 5 literal 6=zext (6-w) (coded width data w) ->
 is_zero(Store.acc g d)=false -> is_zero(Store.acc h r)=false ->
 paired dut reference x y w /\ Store.acc y r=coded 5 literal 6.
Proof.
 move=>D R DT RT Max Op Code OnD OnR.
 have [TX VX]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes dut _ _ D) Logic.eq_refl.
 have [TY VY]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes reference _ _ R) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in VX.
 rewrite value_mux !value_ref value_literal in VY.
 cbn[LoFirrtl.type_of_fexpr] in TX, TY, VX, VY.
 rewrite DT Max in TX. rewrite DT Max Op in VX.
 rewrite RT in TY. rewrite RT in VY.
 rewrite fit_uint_low in VX. rewrite fit_uint_low in VY.
 split.
 - unfold paired. split;first exact TX. split;first exact TY.
   split;first by rewrite VX size_low.
   rewrite VX VY OnD OnR. exact Code.
 - rewrite VY OnR. reflexivity.
Qed.
(* Inactive higher-priority stages pass on the established pair. No
   relation between their unselected literal arms is required. *)
Theorem clear_stage x y g h dx ry u w width data literal {selected:bits} :
 List.In (@Snode VarOrder.T x (@Emux VarOrder.T (@Eref VarOrder.T g)
   (@Econst VarOrder.T (Fuint width) data) (@Eref VarOrder.T dx))) (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 List.In (@Snode VarOrder.T y (@Emux VarOrder.T (@Eref VarOrder.T h)
   (@Econst VarOrder.T (Fuint 5) literal) (@Eref VarOrder.T ry))) (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 maxn width u=w -> Nat.max width u=w ->
 u+(w-u)=w -> u+(6-u)=6 -> (6-w)+(w-u)=6-u ->
 is_zero(Store.acc g d)=true -> is_zero(Store.acc h r)=true ->
 (paired dut reference dx ry u /\ Store.acc ry r=selected) ->
 paired dut reference x y w /\ Store.acc y r=selected.
Proof.
 move=>D R Max Op Add Pad Sum OffD OffR [[DT [RT [Size Link]]] Value].
 have [TX VX]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes dut _ _ D) Logic.eq_refl.
 have [TY VY]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes reference _ _ R) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in VX.
 rewrite value_mux !value_ref value_literal in VY.
 cbn[LoFirrtl.type_of_fexpr] in TX, TY, VX, VY.
 rewrite DT Max in TX. rewrite DT Max Op in VX.
 rewrite RT in TY. rewrite RT in VY.
 rewrite fit_uint_low in VX. rewrite fit_uint_low in VY.
 have WD:size(zext (w-u) (Store.acc dx d))=w by rewrite size_zext Size.
 have WR:size(Store.acc ry r)=6 by rewrite Link size_zext Size.
 have LD:low w (zext (w-u) (Store.acc dx d))=zext (w-u) (Store.acc dx d)
   by rewrite -{1}WD low_size.
 have LR:low 6 (Store.acc ry r)=Store.acc ry r by rewrite -{1}WR low_size.
 split.
 - unfold paired. split;first exact TX. split;first exact TY.
   split;first by rewrite VX size_low.
   rewrite VX VY OffD OffR.
   change(low 6 (zext 0 (Store.acc ry r))=zext (6-w) (low w (zext (w-u) (Store.acc dx d)))).
   by rewrite zext0 LR LD Link zext_zext Sum.
 - rewrite VY OffR. change(low 6 (zext 0 (Store.acc ry r))=selected).
   by rewrite zext0 LR Value.
Qed.
Theorem word_from_pair : paired dut reference 42652%num 14917%num 4 ->
 zext 60 (low 4 (Store.acc 42652%num d))=zext 58 (low 6 (Store.acc 14917%num r)).
Proof.
 move=>[_ [_ [WD Link]]].
 have WR:size(Store.acc 14917%num r)=6 by rewrite Link size_zext WD.
 have LD:low 4 (Store.acc 42652%num d)=Store.acc 42652%num d by rewrite -WD low_size.
 have LR:low 6 (Store.acc 14917%num r)=Store.acc 14917%num r by rewrite -WR low_size.
 by rewrite LD LR Link zext_zext.
Qed.
End Actual.
Print Assumptions field_type.
Print Assumptions winning_stage.
Print Assumptions clear_stage.
Print Assumptions word_from_pair.
End IMCExceptionPriorityPrefix.
