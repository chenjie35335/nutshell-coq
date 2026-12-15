From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceMemoryForwardValidAlignment.
Module IMCExceptionReferenceByte.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).
Local Notation equation := (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view).

(* The address bits in the unselected arms are unrestricted. The access
   size selectors are constants, so byte alignment always succeeds. *)
Theorem off_31677: Store.acc 31677%num s=[::false].
Proof.
 have T36348:=proj1 (equation (223,89) 36348%num _ Logic.eq_refl Logic.eq_refl).
 change(TE.vtyp 36348%num te=Fuint 1)in T36348.
 have T36346:=proj1 (equation (223,86) 36346%num _ Logic.eq_refl Logic.eq_refl).
 change(TE.vtyp 36346%num te=Fuint 1)in T36346.
 have T36343:=proj1 (equation (223,83) 36343%num _ Logic.eq_refl Logic.eq_refl).
 change(TE.vtyp 36343%num te=Fuint 1)in T36343.
 have [_ V36349]:=node_legacy _ _ _ _ _ _ _ (equation (223,87) 36349%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change(Store.acc 36349%num s=[::false])in V36349.
 have [T36345 V36345]:=node_legacy _ _ _ _ _ _ _ (equation (223,90) 36345%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref ?value_literal in V36345.
 cbn[LoFirrtl.type_of_fexpr]in T36345,V36345.
 rewrite T36348 in T36345.
 change(TE.vtyp 36345%num te=Fuint 1)in T36345.
 rewrite T36348 V36349 in V36345.
 change(Store.acc 36345%num s=[::true])in V36345.
 have [_ V36347]:=node_legacy _ _ _ _ _ _ _ (equation (223,84) 36347%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change(Store.acc 36347%num s=[::false])in V36347.
 have [T36342 V36342]:=node_legacy _ _ _ _ _ _ _ (equation (223,91) 36342%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref ?value_literal in V36342.
 cbn[LoFirrtl.type_of_fexpr]in T36342,V36342.
 rewrite T36346 T36345 in T36342.
 change(TE.vtyp 36342%num te=Fuint 1)in T36342.
 rewrite T36346 T36345 V36345 V36347 in V36342.
 change(Store.acc 36342%num s=[::true])in V36342.
 have [_ V36344]:=node_legacy _ _ _ _ _ _ _ (equation (222,103) 36344%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change(Store.acc 36344%num s=[::false])in V36344.
 have [T36341 V36341]:=node_legacy _ _ _ _ _ _ _ (equation (223,92) 36341%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref ?value_literal in V36341.
 cbn[LoFirrtl.type_of_fexpr]in T36341,V36341.
 rewrite T36343 T36342 in T36341.
 change(TE.vtyp 36341%num te=Fuint 1)in T36341.
 rewrite T36343 T36342 V36342 V36344 in V36341.
 change(Store.acc 36341%num s=[::true])in V36341.
 have [_ Compare]:=node_legacy _ _ _ _ _ _ _ (equation (223,93) 31677%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in Compare.
 cbn[LoFirrtl.type_of_fexpr]in Compare. rewrite T36341 V36341 in Compare. exact Compare.
Qed.
Theorem off_31016: Store.acc 31016%num s=[::false].
Proof.
 have T36318:=proj1 (equation (223,120) 36318%num _ Logic.eq_refl Logic.eq_refl).
 change(TE.vtyp 36318%num te=Fuint 1)in T36318.
 have T36316:=proj1 (equation (223,117) 36316%num _ Logic.eq_refl Logic.eq_refl).
 change(TE.vtyp 36316%num te=Fuint 1)in T36316.
 have T36313:=proj1 (equation (223,114) 36313%num _ Logic.eq_refl Logic.eq_refl).
 change(TE.vtyp 36313%num te=Fuint 1)in T36313.
 have [_ V36319]:=node_legacy _ _ _ _ _ _ _ (equation (223,118) 36319%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change(Store.acc 36319%num s=[::false])in V36319.
 have [T36315 V36315]:=node_legacy _ _ _ _ _ _ _ (equation (223,121) 36315%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref ?value_literal in V36315.
 cbn[LoFirrtl.type_of_fexpr]in T36315,V36315.
 rewrite T36318 in T36315.
 change(TE.vtyp 36315%num te=Fuint 1)in T36315.
 rewrite T36318 V36319 in V36315.
 change(Store.acc 36315%num s=[::true])in V36315.
 have [_ V36317]:=node_legacy _ _ _ _ _ _ _ (equation (223,115) 36317%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change(Store.acc 36317%num s=[::false])in V36317.
 have [T36312 V36312]:=node_legacy _ _ _ _ _ _ _ (equation (223,122) 36312%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref ?value_literal in V36312.
 cbn[LoFirrtl.type_of_fexpr]in T36312,V36312.
 rewrite T36316 T36315 in T36312.
 change(TE.vtyp 36312%num te=Fuint 1)in T36312.
 rewrite T36316 T36315 V36315 V36317 in V36312.
 change(Store.acc 36312%num s=[::true])in V36312.
 have [_ V36314]:=node_legacy _ _ _ _ _ _ _ (equation (223,112) 36314%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change(Store.acc 36314%num s=[::false])in V36314.
 have [T36311 V36311]:=node_legacy _ _ _ _ _ _ _ (equation (223,123) 36311%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref ?value_literal in V36311.
 cbn[LoFirrtl.type_of_fexpr]in T36311,V36311.
 rewrite T36313 T36312 in T36311.
 change(TE.vtyp 36311%num te=Fuint 1)in T36311.
 rewrite T36313 T36312 V36312 V36314 in V36311.
 change(Store.acc 36311%num s=[::true])in V36311.
 have [_ Compare]:=node_legacy _ _ _ _ _ _ _ (equation (223,124) 31016%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in Compare.
 cbn[LoFirrtl.type_of_fexpr]in Compare. rewrite T36311 V36311 in Compare. exact Compare.
Qed.
Theorem flags :
 is_zero(Store.acc 32486%num s)=false /\ is_zero(Store.acc 31677%num s)=true /\
 is_zero(Store.acc 31016%num s)=true.
Proof.
 rewrite (ReferenceMemoryForwardValidAlignment.ReferenceMemoryForwardValidAlignment.aligned_32486 view)
   off_31677 off_31016. split;first reflexivity. by split.
Qed.
End Actual.
Print Assumptions flags.
End IMCExceptionReferenceByte.
