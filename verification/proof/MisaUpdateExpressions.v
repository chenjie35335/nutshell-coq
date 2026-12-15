From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ParameterizedRFTransitionCone.
Module MisaUpdateExpressions.


Definition write_select : fexpr VarOrder.T :=
 match lo_module_0_stmt_19479 with
 | Snode _ body => body
 | _ => @Econst VarOrder.T (Fuint 64) [::]
 end.
Lemma write_select_actual : lo_module_0_stmt_19479 = @Snode VarOrder.T (41985%num) write_select.
Proof. reflexivity. Qed.
Lemma write_select_value store te :
 TE.vtyp (43902%num) te = Fuint 64 ->
 TE.vtyp (41911%num) te = Fuint 64 ->
 firrtl.LoCircuit.LoCircuit.value write_select store te =
 if is_zero (Store.acc (43903%num) store)
 then Store.acc (41911%num) store else Store.acc (43902%num) store.
Proof.
 move=> Left Right. unfold write_select.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64; assumption.
Qed.
Print Assumptions write_select_value.
Definition reset_select : fexpr VarOrder.T :=
 match lo_module_0_stmt_21456 with
 | Sfcnct _ body => body
 | _ => @Econst VarOrder.T (Fuint 64) [::]
 end.
Lemma reset_select_actual : lo_module_0_stmt_21456 = @Sfcnct VarOrder.T (41911%num) reset_select.
Proof. reflexivity. Qed.
Lemma reset_select_value store te :
 TE.vtyp (41986%num) te = Fuint 64 ->
 TE.vtyp (41985%num) te = Fuint 64 ->
 firrtl.LoCircuit.LoCircuit.value reset_select store te =
 if is_zero (Store.acc (41544%num) store)
 then Store.acc (41985%num) store else Store.acc (41986%num) store.
Proof.
 move=> Left Right. unfold reset_select.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64; assumption.
Qed.
Print Assumptions reset_select_value.
Definition reference_valid_select : fexpr VarOrder.T :=
 match lo_module_0_stmt_51689 with
 | Snode _ body => body
 | _ => @Econst VarOrder.T (Fuint 64) [::]
 end.
Lemma reference_valid_select_actual : lo_module_0_stmt_51689 = @Snode VarOrder.T (14580%num) reference_valid_select.
Proof. reflexivity. Qed.
Lemma reference_valid_select_value store te :
 TE.vtyp (14663%num) te = Fuint 64 ->
 TE.vtyp (14662%num) te = Fuint 64 ->
 firrtl.LoCircuit.LoCircuit.value reference_valid_select store te =
 if is_zero (Store.acc (9772%num) store)
 then Store.acc (14662%num) store else Store.acc (14663%num) store.
Proof.
 move=> Left Right. unfold reference_valid_select.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64; assumption.
Qed.
Print Assumptions reference_valid_select_value.
Definition reference_reset_select : fexpr VarOrder.T :=
 match lo_module_0_stmt_54562 with
 | Sfcnct _ body => body
 | _ => @Econst VarOrder.T (Fuint 64) [::]
 end.
Lemma reference_reset_select_actual : lo_module_0_stmt_54562 = @Sfcnct VarOrder.T (9697%num) reference_reset_select.
Proof. reflexivity. Qed.
Lemma reference_reset_select_value store te :
 TE.vtyp (9849%num) te = Fuint 64 ->
 TE.vtyp (9848%num) te = Fuint 64 ->
 firrtl.LoCircuit.LoCircuit.value reference_reset_select store te =
 if is_zero (Store.acc (8902%num) store)
 then Store.acc (9848%num) store else Store.acc (9849%num) store.
Proof.
 move=> Left Right. unfold reference_reset_select.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64; assumption.
Qed.
Print Assumptions reference_reset_select_value.
End MisaUpdateExpressions.
