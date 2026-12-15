From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership LoExpressionFacts.
From NutProof Require ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.

From NutProof Require NutCoreValidIfEdgeTypes.
From NutProof Require IMCExceptionFaultOwnerValid IMCExceptionSupervisorTval.
Module IMCExceptionTvalClear.
Import IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ActualRegisterLane.ActualRegisterLane.
Import ActualFlatEdgeView.ActualFlatEdgeView.

Definition positions : seq nat := [::19764;19765;19767;19809;19810;20091;19766;19768;19811;20305;20306;20307;20308;20309;20310].
Definition nodes : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_19764;lo_module_0_stmt_19765;lo_module_0_stmt_19767;lo_module_0_stmt_19809;lo_module_0_stmt_19810;lo_module_0_stmt_20091;lo_module_0_stmt_19766;lo_module_0_stmt_19768;lo_module_0_stmt_19811;lo_module_0_stmt_20305;lo_module_0_stmt_20306;lo_module_0_stmt_20307;lo_module_0_stmt_20308;lo_module_0_stmt_20309;lo_module_0_stmt_20310].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun n=>n<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all x0_pending_filter nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids TE.vtyp.
Lemma member i : i<size nodes ->
 List.In (nth (@Sskip VarOrder.T) nodes i) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Bound. have In:=nth_list_member _ (@Sskip VarOrder.T) nodes i Bound.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=>n At. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds At).
   + by rewrite slice.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags In).
Qed.
Local Opaque LoCircuit.LoCircuit.pending.
Definition wires:seq VarOrder.T:=[::43130%num;43129%num;43127%num;43125%num;43123%num;42657%num].
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).

Lemma wire_type id : List.In id wires -> TE.vtyp id (view_types view)=Fuint 1.
Proof.
 move=>Member. apply (IMCExceptionSupervisorTval.IMCExceptionTvalFields.field_type view id 1).
 cbn [wires List.In] in Member. destruct Member as [E|[E|[E|[E|[E|[E|Empty]]]]]];try contradiction;subst id;reflexivity.
Qed.
Lemma leaf i id body :
 i<size nodes -> nth (@Sskip VarOrder.T) nodes i=@Snode VarOrder.T id body ->
 List.In id wires ->
 TE.vtyp id (view_types view)=Fuint 1 /\ Store.acc id s=[:: ~~is_zero (Store.acc id s)].
Proof.
 move=>Bound Shape Member.
 have In:=member i Bound. rewrite Shape in In.
 have [T [word [_ Fit]]]:=view_nodes view _ _ In.
 have TypeId:=wire_type id Member. split;first exact TypeId.
 apply (bit_value view id). by rewrite Fit -T TypeId fit_uint_low size_low.
Qed.

(* The writer selector and the trap-value clear decision duplicate
   parts of the same logic. Derive the identity on the real sinks
   without assuming a particular trap cause or disabling interrupts. *)
Theorem clear_policy :
 Store.acc 42807%num s=[::(is_zero (Store.acc 43618%num s) && is_zero (Store.acc 43598%num s)) ||
   ~~is_zero (Store.acc 42657%num s)].
Proof.
 have [T43130 V43130]:=leaf 0 43130%num (@Eref VarOrder.T 43654%num) Logic.eq_refl Logic.eq_refl
   ltac:(unfold wires;left;reflexivity).
 have [T43129 V43129]:=leaf 1 43129%num (@Eref VarOrder.T 41490%num) Logic.eq_refl Logic.eq_refl
   ltac:(unfold wires;do 1 right;left;reflexivity).
 have [T43127 V43127]:=leaf 2 43127%num (@Eref VarOrder.T 41489%num) Logic.eq_refl Logic.eq_refl
   ltac:(unfold wires;do 2 right;left;reflexivity).
 have [T43125 V43125]:=leaf 3 43125%num (@Eref VarOrder.T 41527%num) Logic.eq_refl Logic.eq_refl
   ltac:(unfold wires;do 3 right;left;reflexivity).
 have [T43123 V43123]:=leaf 4 43123%num (@Eref VarOrder.T 41524%num) Logic.eq_refl Logic.eq_refl
   ltac:(unfold wires;do 4 right;left;reflexivity).
 have [T42657 V42657]:=leaf 5 42657%num (@Eprim_unop VarOrder.T Uorr (@Eref VarOrder.T 43327%num)) Logic.eq_refl Logic.eq_refl
   ltac:(unfold wires;do 5 right;left;reflexivity).
 have [T43653 V43653]:=binary view false 43653%num 43130%num 43129%num _ _
   (member 6 Logic.eq_refl) T43130 T43129 V43130 V43129.
 have [T43618 V43618]:=binary view false 43618%num 43653%num 43127%num _ _
   (member 7 Logic.eq_refl) T43653 T43127 V43653 V43127.
 have [T43598 V43598]:=binary view false 43598%num 43125%num 43123%num _ _
   (member 8 Logic.eq_refl) T43125 T43123 V43125 V43123.
 have [T43128 V43128]:=binary view false 43128%num 43130%num 43129%num _ _
   (member 9 Logic.eq_refl) T43130 T43129 V43130 V43129.
 have [T43126 V43126]:=binary view false 43126%num 43128%num 43127%num _ _
   (member 10 Logic.eq_refl) T43128 T43127 V43128 V43127.
 have [T43124 V43124]:=binary view false 43124%num 43126%num 43125%num _ _
   (member 11 Logic.eq_refl) T43126 T43125 V43126 V43125.
 have [T43122 V43122]:=binary view false 43122%num 43124%num 43123%num _ _
   (member 12 Logic.eq_refl) T43124 T43123 V43124 V43123.
 have [T43121 X]:=node_legacy _ _ _ _ _ 43121%num _
   (view_nodes view 43121%num (@Eprim_binop VarOrder.T (Bcomp Beq)
    (@Eref VarOrder.T 43122%num) (@Econst VarOrder.T (Fuint 1) [::false]))
    (member 13 Logic.eq_refl)) Logic.eq_refl.
 have V43121:Store.acc 43121%num s=[::is_zero (Store.acc 43122%num s)].
 { rewrite value_binary value_ref value_literal in X. cbn[LoFirrtl.type_of_fexpr] in X.
   rewrite T43122 V43122 in X. rewrite V43122.
   case:((((~~is_zero (Store.acc 43130%num s) || ~~is_zero (Store.acc 43129%num s)) ||
     ~~is_zero (Store.acc 43127%num s)) || ~~is_zero (Store.acc 43125%num s)) ||
     ~~is_zero (Store.acc 43123%num s)) in X |- *;exact X. }
 have [T42807 V42807]:=binary view false 42807%num 43121%num 42657%num _ _
   (member 14 Logic.eq_refl) T43121 T42657 V43121 V42657.
 rewrite V42807 V43122 V43618 V43598.
 case:((~~is_zero (Store.acc 43130%num s) || ~~is_zero (Store.acc 43129%num s)) ||
       ~~is_zero (Store.acc 43127%num s));
 case:(~~is_zero (Store.acc 43125%num s));case:(~~is_zero (Store.acc 43123%num s));reflexivity.
Qed.

Theorem synchronous_clear :
 Store.acc 42657%num s=[::false] -> is_zero (Store.acc 43618%num s)=true ->
 is_zero (Store.acc 42807%num s)= ~~is_zero (Store.acc 43598%num s).
Proof.
 move=>IRQ Page. rewrite clear_policy IRQ Page. by case:(is_zero (Store.acc 43598%num s)).
Qed.
End Actual.
Print Assumptions clear_policy.
Print Assumptions synchronous_clear.
End IMCExceptionTvalClear.
