From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMCExceptionTrapBindings IMCExceptionTrapUpdate.
Module IMCExceptionTrapMachine.
Import IMCExceptionTrapBindings.IMCExceptionTrapBindings.
Import IMCExceptionTrapUpdate.IMCExceptionTrapUpdate.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Local Notation typed := (field_type view).
Local Notation at_node := (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view).

Lemma unary_ref op id store te :
 LoCircuit.LoCircuit.value (@Eprim_unop VarOrder.T op (@Eref VarOrder.T id)) store te =
 LoFirrtl.eunop_op op (TE.vtyp id te) (Store.acc id store).
Proof. reflexivity. Qed.

(* The MOU arbitration in EX is a later step. *)
Theorem machine_target :
 is_zero (Store.acc 43136%num wires)=true ->
 is_zero (Store.acc 42680%num wires)=false ->
 is_zero (Store.acc 42784%num wires)=true ->
 Store.acc 42045%num wires = low 39 (Store.acc 41897%num wires).
Proof.
 move=>Satp Trap Machine.
 have Alias:List.In lo_module_0_stmt_20203 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
   by exact(member 286 Logic.eq_refl).
 have Slice:List.In lo_module_0_stmt_20202 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
   by exact(member 284 Logic.eq_refl).
 unfold lo_module_0_stmt_20203 in Alias. unfold lo_module_0_stmt_20202 in Slice.
 have [_ A]:=node_legacy _ _ _ _ _ _ _ (at_node _ _ Alias) Logic.eq_refl.
 have [_ S]:=node_legacy _ _ _ _ _ _ _ (at_node _ _ Slice) Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in A.
 rewrite (typed 43235%num 39 Logic.eq_refl) value_ref fit_uint_low in A.
 rewrite unary_ref in S.
 change (Store.acc 43235%num wires = LoCircuit.LoCircuit.fit (Fuint 39) (extract 38 0 (Store.acc 43236%num wires))) in S.
 rewrite fit_uint_low -(@low_as_extract 39 _ Logic.eq_refl) in S.
 rewrite (mux view 297 39 42045%num 43136%num 43226%num 43225%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) Satp
         (mux view 294 39 43225%num 42680%num 43228%num 43227%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) Trap A S
         (mux view 285 64 43236%num 42784%num 41875%num 41897%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) Machine.
 by rewrite !(low_low _ (leqnn 39)) (low_low _ (Logic.eq_refl true:39<=64)).
Qed.

Theorem synchronous_cause :
 Store.acc 42657%num wires=[::false] -> Store.acc 42795%num wires = zext 60 (low 4 (Store.acc 42652%num wires)).
Proof.
 move=>Irq.
 have Shift:List.In lo_module_0_stmt_20183 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
   by exact(member 3 Logic.eq_refl).
 have Cause:List.In lo_module_0_stmt_20185 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
   by exact(member 28 Logic.eq_refl).
 unfold lo_module_0_stmt_20183 in Shift. unfold lo_module_0_stmt_20185 in Cause.
 have [_ S]:=node_legacy _ _ _ _ _ _ _ (at_node _ _ Shift) Logic.eq_refl.
 have [_ C]:=node_legacy _ _ _ _ _ _ _ (at_node _ _ Cause) Logic.eq_refl.
 rewrite unary_ref in S.
 cbn[LoFirrtl.type_of_fexpr] in S. rewrite (typed 42657%num 1 Logic.eq_refl) Irq in S.
 change (Store.acc 43248%num wires=zeros 64) in S.
 rewrite value_binary !value_ref in C. cbn[LoFirrtl.type_of_fexpr] in C.
 rewrite (typed 43248%num 64 Logic.eq_refl) (typed 43247%num 4 Logic.eq_refl) S
         (mux view 27 4 43247%num 42657%num 42654%num 42652%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) Irq in C.
 set word := zext 60 (low 4 (Store.acc 42652%num wires)).
 change (Store.acc 42795%num wires = LoCircuit.LoCircuit.fit (Fuint 64) (orB (zeros 64) word)) in C.
 have Width:size word=64 by rewrite /word size_zext size_low.
 by rewrite C fit_uint_low -Width (or0B word) low_size.
Qed.

End Actual.
Print Assumptions machine_target.
Print Assumptions synchronous_cause.
End IMCExceptionTrapMachine.
