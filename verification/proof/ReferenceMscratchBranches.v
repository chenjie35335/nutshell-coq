From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMscratchCertificates ReferenceMscratchTypes ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module ReferenceMscratchBranches.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma selected_node id : List.In id NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids -> exists body,
 List.In (@Snode VarOrder.T id body) NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
Proof.
 move=> Member. unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids in Member.

destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 1! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 2! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 3! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 4! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 5! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 6! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 7! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 8! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 9! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 10! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 11! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 12! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 13! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 14! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 15! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 16! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 17! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 18! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 19! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 20! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 21! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 22! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 23! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 24! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 25! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 26! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 27! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 28! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 29! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 30! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 31! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 32! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 33! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 34! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 35! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 36! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 37! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 38! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 39! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 40! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 41! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 42! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 43! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 44! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 45! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 46! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 47! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 48! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 49! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 50! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 51! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 52! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 53! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 54! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 55! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 56! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 57! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 58! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 59! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 60! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 61! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 62! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 63! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 64! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 65! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 66! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 67! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 68! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 69! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 70! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 71! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 72! right. left. reflexivity. }
destruct Member as [Equal|Member].
{ subst id. eexists. unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 73! right. left. reflexivity. }
destruct Member.
Qed.
Lemma selected_width {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids -> size (Store.acc id (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 64.
Proof.
 move=> Id. have [body Member] := selected_node id Id.
 have [Typ [word [Formal Saved]]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view id body (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ Member).
 have Typed := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view id Id.
 rewrite -Typ Typed in Saved. by rewrite Saved NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma alias {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source :
 List.In (@Snode VarOrder.T sink (@Eref VarOrder.T source)) NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements ->
 List.In source NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids ->
 Store.acc sink (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc source (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Member Source. have Node := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ Member).
 have [_ Value] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite (NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view source Source) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 by rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (selected_width view source Source)) in Value.
Qed.
Lemma mux {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink gate left right :
 List.In (@Snode VarOrder.T sink (@Emux VarOrder.T (@Eref VarOrder.T gate) (@Eref VarOrder.T left) (@Eref VarOrder.T right))) NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements ->
 List.In left NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids -> List.In right NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids ->
 Store.acc sink (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
 if is_zero (Store.acc gate (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) then Store.acc right (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc left (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Member Left Right.
 have Node := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ Member).
 have [_ Value] := NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ Node Logic.eq_refl.
 have LT := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view left Left. have RT := NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.selected_type view right Right.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite LT RT in Value.
 change (Store.acc sink (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 64)
 (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T gate) (@Eref VarOrder.T left) (@Eref VarOrder.T right)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))) in Value.
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64 (@Eref VarOrder.T gate) (@Eref VarOrder.T left) (@Eref VarOrder.T right) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) LT RT) !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 case Zero: (is_zero (Store.acc gate (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Zero (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (selected_width view right Right)) in Value.
 - by rewrite Zero (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (selected_width view left Left)) in Value.
Qed.

Definition choice_14660 (_:Store.t) : VarOrder.T := (14660%num).
Definition choice_15800 (_:Store.t) : VarOrder.T := (15800%num).
Definition choice_16729 (_:Store.t) : VarOrder.T := (16729%num).
Definition choice_17629 (_:Store.t) : VarOrder.T := (17629%num).
Definition choice_18588 (_:Store.t) : VarOrder.T := (18588%num).
Definition choice_19514 (_:Store.t) : VarOrder.T := (19514%num).
Definition choice_20416 (_:Store.t) : VarOrder.T := (20416%num).
Definition choice_20093 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (20417%num) store) then choice_14660 store else choice_20416 store.
Definition choice_20035 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (20071%num) store) then choice_14660 store else choice_20093 store.
Definition choice_19940 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (20013%num) store) then choice_14660 store else choice_20035 store.
Definition choice_19035 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (19917%num) store) then choice_14660 store else choice_19940 store.
Definition choice_19216 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (19515%num) store) then choice_19035 store else choice_19514 store.
Definition choice_19190 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (19194%num) store) then choice_19035 store else choice_19216 store.
Definition choice_19132 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (19168%num) store) then choice_19035 store else choice_19190 store.
Definition choice_19036 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (19110%num) store) then choice_19035 store else choice_19132 store.
Definition choice_18109 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (18992%num) store) then choice_19035 store else choice_19036 store.
Definition choice_18290 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (18589%num) store) then choice_18109 store else choice_18588 store.
Definition choice_18264 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (18268%num) store) then choice_18109 store else choice_18290 store.
Definition choice_18206 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (18242%num) store) then choice_18109 store else choice_18264 store.
Definition choice_18110 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (18184%num) store) then choice_18109 store else choice_18206 store.
Definition choice_17176 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (18066%num) store) then choice_18109 store else choice_18110 store.
Definition choice_17331 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (17630%num) store) then choice_17176 store else choice_17629 store.
Definition choice_17273 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (17309%num) store) then choice_17176 store else choice_17331 store.
Definition choice_17177 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (17251%num) store) then choice_17176 store else choice_17273 store.
Definition choice_16250 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (17133%num) store) then choice_17176 store else choice_17177 store.
Definition choice_16431 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (16730%num) store) then choice_16250 store else choice_16729 store.
Definition choice_16405 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (16409%num) store) then choice_16250 store else choice_16431 store.
Definition choice_16347 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (16383%num) store) then choice_16250 store else choice_16405 store.
Definition choice_16251 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (16325%num) store) then choice_16250 store else choice_16347 store.
Definition choice_15319 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (16207%num) store) then choice_16250 store else choice_16251 store.
Definition choice_15501 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (15801%num) store) then choice_15319 store else choice_15800 store.
Definition choice_15475 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (15479%num) store) then choice_15319 store else choice_15501 store.
Definition choice_15417 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (15453%num) store) then choice_15319 store else choice_15475 store.
Definition choice_15320 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (15395%num) store) then choice_15319 store else choice_15417 store.
Definition choice_14661 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (15276%num) store) then choice_15319 store else choice_15320 store.
Definition choice_14573 (store:Store.t) : VarOrder.T := if is_zero (Store.acc (9772%num) store) then choice_14660 store else choice_14661 store.
Definition choice_10198 (store:Store.t) : VarOrder.T := choice_14573 store.
Definition reference_choice := choice_10198.
Theorem actual_next {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9834%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (reference_choice (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
have E14660 : Store.acc (14660%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_14660 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) by reflexivity.
have E15800 : Store.acc (15800%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_15800 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) by reflexivity.
have E16729 : Store.acc (16729%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_16729 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) by reflexivity.
have E17629 : Store.acc (17629%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_17629 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) by reflexivity.
have E18588 : Store.acc (18588%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_18588 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) by reflexivity.
have E19514 : Store.acc (19514%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_19514 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) by reflexivity.
have E20416 : Store.acc (20416%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_20416 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) by reflexivity.
have M20093 : List.In lo_module_0_stmt_46041 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 37! right. left. reflexivity. }
have E20093 : Store.acc (20093%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_20093 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (20093%num) (20417%num) (20416%num) (14660%num) M20093 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 36! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 67! right; left; reflexivity).
rewrite E20416 E14660 in Raw. unfold choice_20093.
case Guard: (is_zero (Store.acc (20417%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M20035 : List.In lo_module_0_stmt_46385 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 38! right. left. reflexivity. }
have E20035 : Store.acc (20035%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_20035 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (20035%num) (20071%num) (20093%num) (14660%num) M20035 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 37! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 67! right; left; reflexivity).
rewrite E20093 E14660 in Raw. unfold choice_20035.
case Guard: (is_zero (Store.acc (20071%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M19940 : List.In lo_module_0_stmt_46442 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 39! right. left. reflexivity. }
have E19940 : Store.acc (19940%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_19940 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (19940%num) (20013%num) (20035%num) (14660%num) M19940 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 38! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 67! right; left; reflexivity).
rewrite E20035 E14660 in Raw. unfold choice_19940.
case Guard: (is_zero (Store.acc (20013%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M19035 : List.In lo_module_0_stmt_46501 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 40! right. left. reflexivity. }
have E19035 : Store.acc (19035%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_19035 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (19035%num) (19917%num) (19940%num) (14660%num) M19035 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 39! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 67! right; left; reflexivity).
rewrite E19940 E14660 in Raw. unfold choice_19035.
case Guard: (is_zero (Store.acc (19917%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M19216 : List.In lo_module_0_stmt_46960 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 41! right. left. reflexivity. }
have E19216 : Store.acc (19216%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_19216 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (19216%num) (19515%num) (19514%num) (19035%num) M19216 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 29! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 40! right; left; reflexivity).
rewrite E19514 E19035 in Raw. unfold choice_19216.
case Guard: (is_zero (Store.acc (19515%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M19190 : List.In lo_module_0_stmt_47279 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 42! right. left. reflexivity. }
have E19190 : Store.acc (19190%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_19190 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (19190%num) (19194%num) (19216%num) (19035%num) M19190 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 41! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 40! right; left; reflexivity).
rewrite E19216 E19035 in Raw. unfold choice_19190.
case Guard: (is_zero (Store.acc (19194%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M19132 : List.In lo_module_0_stmt_47304 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 43! right. left. reflexivity. }
have E19132 : Store.acc (19132%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_19132 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (19132%num) (19168%num) (19190%num) (19035%num) M19132 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 42! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 40! right; left; reflexivity).
rewrite E19190 E19035 in Raw. unfold choice_19132.
case Guard: (is_zero (Store.acc (19168%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M19036 : List.In lo_module_0_stmt_47361 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 44! right. left. reflexivity. }
have E19036 : Store.acc (19036%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_19036 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (19036%num) (19110%num) (19132%num) (19035%num) M19036 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 43! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 40! right; left; reflexivity).
rewrite E19132 E19035 in Raw. unfold choice_19036.
case Guard: (is_zero (Store.acc (19110%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M18109 : List.In lo_module_0_stmt_47420 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 45! right. left. reflexivity. }
have E18109 : Store.acc (18109%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_18109 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (18109%num) (18992%num) (19036%num) (19035%num) M18109 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 44! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 40! right; left; reflexivity).
rewrite E19036 E19035 in Raw. unfold choice_18109.
case Guard: (is_zero (Store.acc (18992%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M18290 : List.In lo_module_0_stmt_47879 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 46! right. left. reflexivity. }
have E18290 : Store.acc (18290%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_18290 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (18290%num) (18589%num) (18588%num) (18109%num) M18290 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 23! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 45! right; left; reflexivity).
rewrite E18588 E18109 in Raw. unfold choice_18290.
case Guard: (is_zero (Store.acc (18589%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M18264 : List.In lo_module_0_stmt_48198 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 47! right. left. reflexivity. }
have E18264 : Store.acc (18264%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_18264 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (18264%num) (18268%num) (18290%num) (18109%num) M18264 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 46! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 45! right; left; reflexivity).
rewrite E18290 E18109 in Raw. unfold choice_18264.
case Guard: (is_zero (Store.acc (18268%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M18206 : List.In lo_module_0_stmt_48223 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 48! right. left. reflexivity. }
have E18206 : Store.acc (18206%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_18206 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (18206%num) (18242%num) (18264%num) (18109%num) M18206 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 47! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 45! right; left; reflexivity).
rewrite E18264 E18109 in Raw. unfold choice_18206.
case Guard: (is_zero (Store.acc (18242%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M18110 : List.In lo_module_0_stmt_48280 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 49! right. left. reflexivity. }
have E18110 : Store.acc (18110%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_18110 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (18110%num) (18184%num) (18206%num) (18109%num) M18110 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 48! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 45! right; left; reflexivity).
rewrite E18206 E18109 in Raw. unfold choice_18110.
case Guard: (is_zero (Store.acc (18184%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M17176 : List.In lo_module_0_stmt_48339 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 50! right. left. reflexivity. }
have E17176 : Store.acc (17176%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_17176 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (17176%num) (18066%num) (18110%num) (18109%num) M17176 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 49! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 45! right; left; reflexivity).
rewrite E18110 E18109 in Raw. unfold choice_17176.
case Guard: (is_zero (Store.acc (18066%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M17331 : List.In lo_module_0_stmt_48831 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 51! right. left. reflexivity. }
have E17331 : Store.acc (17331%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_17331 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (17331%num) (17630%num) (17629%num) (17176%num) M17331 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 17! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 50! right; left; reflexivity).
rewrite E17629 E17176 in Raw. unfold choice_17331.
case Guard: (is_zero (Store.acc (17630%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M17273 : List.In lo_module_0_stmt_49150 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 52! right. left. reflexivity. }
have E17273 : Store.acc (17273%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_17273 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (17273%num) (17309%num) (17331%num) (17176%num) M17273 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 51! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 50! right; left; reflexivity).
rewrite E17331 E17176 in Raw. unfold choice_17273.
case Guard: (is_zero (Store.acc (17309%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M17177 : List.In lo_module_0_stmt_49207 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 53! right. left. reflexivity. }
have E17177 : Store.acc (17177%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_17177 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (17177%num) (17251%num) (17273%num) (17176%num) M17177 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 52! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 50! right; left; reflexivity).
rewrite E17273 E17176 in Raw. unfold choice_17177.
case Guard: (is_zero (Store.acc (17251%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M16250 : List.In lo_module_0_stmt_49266 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 54! right. left. reflexivity. }
have E16250 : Store.acc (16250%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_16250 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (16250%num) (17133%num) (17177%num) (17176%num) M16250 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 53! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 50! right; left; reflexivity).
rewrite E17177 E17176 in Raw. unfold choice_16250.
case Guard: (is_zero (Store.acc (17133%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M16431 : List.In lo_module_0_stmt_49725 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 55! right. left. reflexivity. }
have E16431 : Store.acc (16431%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_16431 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (16431%num) (16730%num) (16729%num) (16250%num) M16431 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 11! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 54! right; left; reflexivity).
rewrite E16729 E16250 in Raw. unfold choice_16431.
case Guard: (is_zero (Store.acc (16730%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M16405 : List.In lo_module_0_stmt_50044 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 56! right. left. reflexivity. }
have E16405 : Store.acc (16405%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_16405 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (16405%num) (16409%num) (16431%num) (16250%num) M16405 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 55! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 54! right; left; reflexivity).
rewrite E16431 E16250 in Raw. unfold choice_16405.
case Guard: (is_zero (Store.acc (16409%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M16347 : List.In lo_module_0_stmt_50069 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 57! right. left. reflexivity. }
have E16347 : Store.acc (16347%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_16347 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (16347%num) (16383%num) (16405%num) (16250%num) M16347 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 56! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 54! right; left; reflexivity).
rewrite E16405 E16250 in Raw. unfold choice_16347.
case Guard: (is_zero (Store.acc (16383%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M16251 : List.In lo_module_0_stmt_50126 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 58! right. left. reflexivity. }
have E16251 : Store.acc (16251%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_16251 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (16251%num) (16325%num) (16347%num) (16250%num) M16251 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 57! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 54! right; left; reflexivity).
rewrite E16347 E16250 in Raw. unfold choice_16251.
case Guard: (is_zero (Store.acc (16325%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M15319 : List.In lo_module_0_stmt_50185 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 59! right. left. reflexivity. }
have E15319 : Store.acc (15319%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_15319 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (15319%num) (16207%num) (16251%num) (16250%num) M15319 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 58! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 54! right; left; reflexivity).
rewrite E16251 E16250 in Raw. unfold choice_15319.
case Guard: (is_zero (Store.acc (16207%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M15501 : List.In lo_module_0_stmt_50644 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 60! right. left. reflexivity. }
have E15501 : Store.acc (15501%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_15501 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (15501%num) (15801%num) (15800%num) (15319%num) M15501 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 5! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 59! right; left; reflexivity).
rewrite E15800 E15319 in Raw. unfold choice_15501.
case Guard: (is_zero (Store.acc (15801%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M15475 : List.In lo_module_0_stmt_50963 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 61! right. left. reflexivity. }
have E15475 : Store.acc (15475%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_15475 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (15475%num) (15479%num) (15501%num) (15319%num) M15475 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 60! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 59! right; left; reflexivity).
rewrite E15501 E15319 in Raw. unfold choice_15475.
case Guard: (is_zero (Store.acc (15479%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M15417 : List.In lo_module_0_stmt_50988 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 62! right. left. reflexivity. }
have E15417 : Store.acc (15417%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_15417 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (15417%num) (15453%num) (15475%num) (15319%num) M15417 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 61! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 59! right; left; reflexivity).
rewrite E15475 E15319 in Raw. unfold choice_15417.
case Guard: (is_zero (Store.acc (15453%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M15320 : List.In lo_module_0_stmt_51045 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 63! right. left. reflexivity. }
have E15320 : Store.acc (15320%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_15320 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (15320%num) (15395%num) (15417%num) (15319%num) M15320 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 62! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 59! right; left; reflexivity).
rewrite E15417 E15319 in Raw. unfold choice_15320.
case Guard: (is_zero (Store.acc (15395%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M14661 : List.In lo_module_0_stmt_51104 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 64! right. left. reflexivity. }
have E14661 : Store.acc (14661%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_14661 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (14661%num) (15276%num) (15320%num) (15319%num) M14661 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 63! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 59! right; left; reflexivity).
rewrite E15320 E15319 in Raw. unfold choice_14661.
case Guard: (is_zero (Store.acc (15276%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M14573 : List.In lo_module_0_stmt_51690 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 65! right. left. reflexivity. }
have E14573 : Store.acc (14573%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_14573 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := mux view (14573%num) (9772%num) (14661%num) (14660%num) M14573 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 64! right; left; reflexivity) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 67! right; left; reflexivity).
rewrite E14661 E14660 in Raw. unfold choice_14573.
case Guard: (is_zero (Store.acc (9772%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite Guard in Raw.
 - by rewrite Guard in Raw.
}
have M10198 : List.In lo_module_0_stmt_51757 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 66! right. left. reflexivity. }
have E10198 : Store.acc (10198%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (choice_10198 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
{
have Raw := alias view (10198%num) (14573%num) M10198 ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 65! right; left; reflexivity).
by rewrite E14573 in Raw.
}
have OutputMember : List.In lo_module_0_stmt_54067 NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements.
{ unfold NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.statements. do 74! right. left. reflexivity. }
have OutputType := NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view (9834%num) (Fuint 64) NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.output_type NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.output_frame.
have Output := NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9834%num) (10198%num) 64 (NutProof.ReferenceMscratchCertificates.ReferenceMscratchCertificates.pending _ OutputMember) OutputType.
rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (selected_width view (10198%num) ltac:(unfold NutProof.ReferenceMscratchTypes.ReferenceMscratchTypes.ids; do 66! right; left; reflexivity))) E10198 in Output. exact Output.
Qed.
Lemma invalid_holds {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (9772%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = true ->
 Store.acc (9834%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = Store.acc (14660%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Invalid. rewrite actual_next /reference_choice /choice_10198 /choice_14573 Invalid. reflexivity.
Qed.
(* The six outer instruction-family guards bypass all address/data cones.
   These are actual reference nodes, not caller-supplied effect functions. *)
Lemma non_csr_holds {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 let store := NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view in
 is_zero (Store.acc (15276%num) store) = true ->
 is_zero (Store.acc (16207%num) store) = true ->
 is_zero (Store.acc (17133%num) store) = true ->
 is_zero (Store.acc (18066%num) store) = true ->
 is_zero (Store.acc (18992%num) store) = true ->
 is_zero (Store.acc (19917%num) store) = true ->
 Store.acc (9834%num) store = Store.acc (14660%num) store.
Proof.
 cbn zeta. move=> G1 G2 G3 G4 G5 G6.
 rewrite actual_next /reference_choice /choice_10198 /choice_14573.
 case Valid: (is_zero (Store.acc (9772%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))); first reflexivity.
 by rewrite /choice_14661 G1 /choice_15319 G2 /choice_16250 G3
   /choice_17176 G4 /choice_18109 G5 /choice_19035 G6.
Qed.
(* CSRRCI is the first decoded family in this actual mux chain.  Its
   exception/address controls remain explicit until the decoder/CSR adapter. *)
Lemma csrrci_selected {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 let store := NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view in
 is_zero (Store.acc (9772%num) store) = false ->
 is_zero (Store.acc (15276%num) store) = false ->
 is_zero (Store.acc (15395%num) store) = false ->
 is_zero (Store.acc (15453%num) store) = false ->
 is_zero (Store.acc (15479%num) store) = false ->
 is_zero (Store.acc (15801%num) store) = false ->
 Store.acc (9834%num) store = Store.acc (15800%num) store.
Proof.
 cbn zeta. move=> Valid Family G1 G2 G3 Address.
 by rewrite actual_next /reference_choice /choice_10198 /choice_14573 Valid
  /choice_14661 Family /choice_15320 G1 /choice_15417 G2
  /choice_15475 G3 /choice_15501 Address /choice_15800.
Qed.
Print Assumptions csrrci_selected.
Print Assumptions non_csr_holds.
Print Assumptions actual_next.
Print Assumptions invalid_holds.
End ReferenceMscratchBranches.
