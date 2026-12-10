From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTDecoderTableBindings RVCRegisterLookupSemantics SourceKindTableSemantics ParameterizedRFTransitionCone.
Module DUTDecoderFieldViews.
Lemma node_width {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id body width :
 List.In (@Snode VarOrder.T id body) DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes ->
 TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width -> size (Store.acc id (ActualRegisterLane.ActualRegisterLane.lane_store view))=width.
Proof.
 intros Member Typed.
 have [Typ [word [_ Value]]]:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_equation view id body Member.
 rewrite -Typ Typed in Value.
 by rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma field_49988 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49988%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\ size (Store.acc (49988%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type1 view (49988%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets1; do 0 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (49988%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49989%num)) (@Econst VarOrder.T (Fuint 6) [:: true; true; true; false; true; true])) 1); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11633 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 0 right. left. reflexivity.
Qed.
Lemma field_48603 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48603%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\ size (Store.acc (48603%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type1 view (48603%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets1; do 1 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48603%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (48604%num)) (@Econst VarOrder.T (Fuint 6) [:: true; true; true; false; true; true])) 1); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_13180 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 1 right. left. reflexivity.
Qed.
Lemma field_49987 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49987%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\ size (Store.acc (49987%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type1 view (49987%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets1; do 2 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (49987%num) (@Eref VarOrder.T (50261%num)) 1); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11359 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 17 right. left. reflexivity.
Qed.
Lemma field_49911 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49911%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\ size (Store.acc (49911%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type1 view (49911%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets1; do 3 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (49911%num) (@Emux VarOrder.T (@Eref VarOrder.T (49988%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49987%num))) 1); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11634 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 18 right. left. reflexivity.
Qed.
Lemma field_49910 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49910%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\ size (Store.acc (49910%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type1 view (49910%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets1; do 4 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (49910%num) (@Eref VarOrder.T (50259%num)) 1); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11362 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 34 right. left. reflexivity.
Qed.
Lemma field_50260 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50260%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\ size (Store.acc (50260%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type1 view (50260%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets1; do 5 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (50260%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49987%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) 1); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11360 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 35 right. left. reflexivity.
Qed.
Lemma field_50258 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50258%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\ size (Store.acc (50258%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type1 view (50258%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets1; do 6 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (50258%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (49910%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) 1); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11363 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 36 right. left. reflexivity.
Qed.
Lemma field_48602 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48602%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\ size (Store.acc (48602%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type1 view (48602%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets1; do 7 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48602%num) (@Eref VarOrder.T (48876%num)) 1); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_12906 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 52 right. left. reflexivity.
Qed.
Lemma field_48525 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48525%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\ size (Store.acc (48525%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type1 view (48525%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets1; do 8 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48525%num) (@Emux VarOrder.T (@Eref VarOrder.T (48603%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (48602%num))) 1); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_13181 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 53 right. left. reflexivity.
Qed.
Lemma field_48524 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48524%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\ size (Store.acc (48524%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type1 view (48524%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets1; do 9 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48524%num) (@Eref VarOrder.T (48874%num)) 1); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_12909 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 69 right. left. reflexivity.
Qed.
Lemma field_48875 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48875%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\ size (Store.acc (48875%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type1 view (48875%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets1; do 10 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48875%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (48602%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) 1); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_12907 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 70 right. left. reflexivity.
Qed.
Lemma field_48873 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48873%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\ size (Store.acc (48873%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type1 view (48873%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets1; do 11 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48873%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (48524%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) 1); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_12910 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 71 right. left. reflexivity.
Qed.
Lemma field_50332 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50332%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\ size (Store.acc (50332%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type3 view (50332%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets3; do 0 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (50332%num) (@Emux VarOrder.T (@Eref VarOrder.T (50458%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50522%num))) 3); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11128 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 104 right. left. reflexivity.
Qed.
Lemma field_48947 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48947%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\ size (Store.acc (48947%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type3 view (48947%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets3; do 1 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48947%num) (@Emux VarOrder.T (@Eref VarOrder.T (49073%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49137%num))) 3); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_12675 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 137 right. left. reflexivity.
Qed.
Lemma field_49965 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49965%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\ size (Store.acc (49965%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 4.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (49965%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; do 0 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (49965%num) (@Emux VarOrder.T (@Eref VarOrder.T (50659%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (50658%num))) 4); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_10955 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 262 right. left. reflexivity.
Qed.
Lemma field_48580 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48580%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\ size (Store.acc (48580%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 4.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (48580%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; do 1 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48580%num) (@Emux VarOrder.T (@Eref VarOrder.T (49274%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (49273%num))) 4); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_12502 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 387 right. left. reflexivity.
Qed.
Lemma field_50363 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50363%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\ size (Store.acc (50363%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 4.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (50363%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; do 2 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (50363%num) (@Emux VarOrder.T (@Eref VarOrder.T (50458%num)) (@Econst VarOrder.T (Fuint 4) [:: true; false; false; true]) (@Eref VarOrder.T (50554%num))) 4); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11095 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 420 right. left. reflexivity.
Qed.
Lemma field_48978 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48978%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\ size (Store.acc (48978%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 4.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (48978%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; do 3 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48978%num) (@Emux VarOrder.T (@Eref VarOrder.T (49073%num)) (@Econst VarOrder.T (Fuint 4) [:: true; false; false; true]) (@Eref VarOrder.T (49169%num))) 4); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_12642 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 453 right. left. reflexivity.
Qed.
Lemma field_50293 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50293%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\ size (Store.acc (50293%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 4.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (50293%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; do 4 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (50293%num) (@Eref VarOrder.T (50356%num)) 4); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11280 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 469 right. left. reflexivity.
Qed.
Lemma field_50291 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50291%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\ size (Store.acc (50291%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 4.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (50291%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; do 5 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (50291%num) (@Eref VarOrder.T (50354%num)) 4); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11282 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 485 right. left. reflexivity.
Qed.
Lemma field_48908 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48908%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\ size (Store.acc (48908%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 4.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (48908%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; do 6 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48908%num) (@Eref VarOrder.T (48971%num)) 4); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_12827 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 501 right. left. reflexivity.
Qed.
Lemma field_48906 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48906%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\ size (Store.acc (48906%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 4.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type4 view (48906%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets4; do 7 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48906%num) (@Eref VarOrder.T (48969%num)) 4); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_12829 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 517 right. left. reflexivity.
Qed.
Lemma field_50268 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50268%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\ size (Store.acc (50268%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type5 view (50268%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets5; do 0 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (50268%num) (@Eprim_unop VarOrder.T (Uextr 19 15) (@Eref VarOrder.T (48390%num))) 5); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11208 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 518 right. left. reflexivity.
Qed.
Lemma field_50265 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50265%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\ size (Store.acc (50265%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type5 view (50265%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets5; do 1 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (50265%num) (@Eprim_unop VarOrder.T (Uextr 24 20) (@Eref VarOrder.T (48390%num))) 5); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11209 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 519 right. left. reflexivity.
Qed.
Lemma field_50262 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50262%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\ size (Store.acc (50262%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type5 view (50262%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets5; do 2 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (50262%num) (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (48390%num))) 5); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11210 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 520 right. left. reflexivity.
Qed.
Lemma field_50297 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50297%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\ size (Store.acc (50297%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type5 view (50297%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets5; do 3 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (50297%num) (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (48390%num))) 5); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11211 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 521 right. left. reflexivity.
Qed.
Lemma field_50295 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50295%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\ size (Store.acc (50295%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type5 view (50295%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets5; do 4 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (50295%num) (@Eprim_unop VarOrder.T (Uextr 6 2) (@Eref VarOrder.T (48390%num))) 5); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11212 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 522 right. left. reflexivity.
Qed.
Lemma field_48883 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48883%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\ size (Store.acc (48883%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type5 view (48883%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets5; do 5 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48883%num) (@Eprim_unop VarOrder.T (Uextr 19 15) (@Eref VarOrder.T (48345%num))) 5); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_12755 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 523 right. left. reflexivity.
Qed.
Lemma field_48880 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48880%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\ size (Store.acc (48880%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type5 view (48880%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets5; do 6 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48880%num) (@Eprim_unop VarOrder.T (Uextr 24 20) (@Eref VarOrder.T (48345%num))) 5); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_12756 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 524 right. left. reflexivity.
Qed.
Lemma field_48877 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48877%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\ size (Store.acc (48877%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type5 view (48877%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets5; do 7 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48877%num) (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (48345%num))) 5); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_12757 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 525 right. left. reflexivity.
Qed.
Lemma field_48912 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48912%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\ size (Store.acc (48912%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type5 view (48912%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets5; do 8 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48912%num) (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T (48345%num))) 5); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_12758 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 526 right. left. reflexivity.
Qed.
Lemma field_48910 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48910%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\ size (Store.acc (48910%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type5 view (48910%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets5; do 9 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48910%num) (@Eprim_unop VarOrder.T (Uextr 6 2) (@Eref VarOrder.T (48345%num))) 5); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_12759 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 527 right. left. reflexivity.
Qed.
Lemma field_50269 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50269%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\ size (Store.acc (50269%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type5 view (50269%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets5; do 10 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (50269%num) (@Eref VarOrder.T (50270%num)) 5); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11353 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 547 right. left. reflexivity.
Qed.
Lemma field_50266 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50266%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\ size (Store.acc (50266%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type5 view (50266%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets5; do 11 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (50266%num) (@Eref VarOrder.T (50267%num)) 5); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11355 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 567 right. left. reflexivity.
Qed.
Lemma field_48884 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48884%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\ size (Store.acc (48884%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type5 view (48884%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets5; do 12 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48884%num) (@Eref VarOrder.T (48885%num)) 5); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_12900 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 587 right. left. reflexivity.
Qed.
Lemma field_48881 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48881%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\ size (Store.acc (48881%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 5.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type5 view (48881%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets5; do 13 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48881%num) (@Eref VarOrder.T (48882%num)) 5); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_12902 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 607 right. left. reflexivity.
Qed.
Lemma field_49989 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49989%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\ size (Store.acc (49989%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 7.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type7 view (49989%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets7; do 0 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (49989%num) (@Eprim_unop VarOrder.T (Uextr 6 0) (@Eref VarOrder.T (48390%num))) 7); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_11632 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 608 right. left. reflexivity.
Qed.
Lemma field_48604 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (48604%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 /\ size (Store.acc (48604%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 7.
Proof.
 have Typed:=DUTDecoderTableBindings.DUTDecoderTableBindings.node_type7 view (48604%num) ltac:(unfold DUTDecoderTableBindings.DUTDecoderTableBindings.targets7; do 1 right; left; reflexivity).
 split; first exact Typed.
 apply (node_width view (48604%num) (@Eprim_unop VarOrder.T (Uextr 6 0) (@Eref VarOrder.T (48345%num))) 7); last exact Typed.
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.all_nodes. apply List.in_or_app. left.
 change (List.In NutCoreModel.lo_module_0_stmt_13179 DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes).
 unfold DUTDecoderTableBindings.DUTDecoderTableBindings.type_nodes. do 609 right. left. reflexivity.
Qed.
Definition tag_id which := nth (0%num) RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.tags which.
Definition leaf_id which field := nth (0%num) (nth [::] RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.leaf_ids which) field.
Definition leaf_width field := if field<5 then 5 else 4.
Theorem tag_view {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) which : which<4 ->
 TE.vtyp (tag_id which) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint (RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.tag_width which) /\
 size (Store.acc (tag_id which) (ActualRegisterLane.ActualRegisterLane.lane_store view))=RVCRegisterLookupSemantics.RVCRegisterLookupSemantics.tag_width which.
Proof.
 destruct which as [|[|[|[|which]]]]; intro Bound; try discriminate Bound.
 - exact (field_50363 view).
 - exact (field_50332 view).
 - exact (field_48978 view).
 - exact (field_48947 view).
Qed.
Theorem leaf_view {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) which field : which<4 -> field<7 ->
 TE.vtyp (leaf_id which field) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint (leaf_width field) /\
 size (Store.acc (leaf_id which field) (ActualRegisterLane.ActualRegisterLane.lane_store view))=leaf_width field.
Proof.
 destruct which as [|[|[|[|which]]]]; intros Bound; try discriminate Bound.
 all: destruct field as [|[|[|[|[|[|[|field]]]]]]]; intro Field; try discriminate Field.
 all: first [exact (field_50268 view)|exact (field_50265 view)|exact (field_50262 view)|exact (field_50297 view)|exact (field_50295 view)|exact (field_50293 view)|exact (field_50291 view)|exact (field_48883 view)|exact (field_48880 view)|exact (field_48877 view)|exact (field_48912 view)|exact (field_48910 view)|exact (field_48908 view)|exact (field_48906 view)].
Qed.
Lemma encoded_word word width : size word=width ->
 to_nat word < 2^width /\ word=from_nat width (to_nat word).
Proof.
 intro Width. split.
 - have Bound:=to_nat_bounded word. by rewrite Width in Bound.
 - have Encoding:=from_nat_to_nat word. rewrite Width in Encoding. symmetry. exact Encoding.
Qed.
Print Assumptions tag_view.
Print Assumptions leaf_view.
End DUTDecoderFieldViews.
