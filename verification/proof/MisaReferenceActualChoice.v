From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaReferenceAllMaskedValues MisaReferenceNext MisaReferenceNextBindings ReferenceMisaCSRRWICommit MisaReferenceOutputBindings ParameterizedRFTransitionCone.
Module MisaReferenceActualChoice.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=MisaReferenceNextBindings.MisaReferenceNextBindings.
Module N:=MisaReferenceNext.MisaReferenceNext.
Module M:=MisaReferenceAllMaskedValues.MisaReferenceAllMaskedValues.
Inductive operation:=RW|RS|RC|RWI|RSI|RCI.
Definition data_id op:VarOrder.T:=match op with RW=>20102%num|RS=>19224%num|RC=>18298%num|RWI=>17339%num|RSI=>16439%num|RCI=>15509%num end.
Definition payload store selected:=match selected with None=>Store.acc 14662%num store|Some op=>Store.acc(data_id op)store end.
Definition choice_14662(store:Store.t):option operation:=None.
Definition choice_20545(store:Store.t):option operation:=Some RW.
Definition choice_19641(store:Store.t):option operation:=Some RS.
Definition choice_18715(store:Store.t):option operation:=Some RC.
Definition choice_17756(store:Store.t):option operation:=Some RWI.
Definition choice_16856(store:Store.t):option operation:=Some RSI.
Definition choice_15927(store:Store.t):option operation:=Some RCI.
Definition choice_20095(store:Store.t):option operation:=if is_zero(Store.acc 20546%num store)then choice_14662 store else choice_20545 store.
Definition choice_20037(store:Store.t):option operation:=if is_zero(Store.acc 20071%num store)then choice_14662 store else choice_20095 store.
Definition choice_19943(store:Store.t):option operation:=if is_zero(Store.acc 20013%num store)then choice_14662 store else choice_20037 store.
Definition choice_19039(store:Store.t):option operation:=if is_zero(Store.acc 19917%num store)then choice_14662 store else choice_19943 store.
Definition choice_19218(store:Store.t):option operation:=if is_zero(Store.acc 19642%num store)then choice_19039 store else choice_19641 store.
Definition choice_19192(store:Store.t):option operation:=if is_zero(Store.acc 19194%num store)then choice_19039 store else choice_19218 store.
Definition choice_19134(store:Store.t):option operation:=if is_zero(Store.acc 19168%num store)then choice_19039 store else choice_19192 store.
Definition choice_19040(store:Store.t):option operation:=if is_zero(Store.acc 19110%num store)then choice_19039 store else choice_19134 store.
Definition choice_18113(store:Store.t):option operation:=if is_zero(Store.acc 18992%num store)then choice_19039 store else choice_19040 store.
Definition choice_18292(store:Store.t):option operation:=if is_zero(Store.acc 18716%num store)then choice_18113 store else choice_18715 store.
Definition choice_18266(store:Store.t):option operation:=if is_zero(Store.acc 18268%num store)then choice_18113 store else choice_18292 store.
Definition choice_18208(store:Store.t):option operation:=if is_zero(Store.acc 18242%num store)then choice_18113 store else choice_18266 store.
Definition choice_18114(store:Store.t):option operation:=if is_zero(Store.acc 18184%num store)then choice_18113 store else choice_18208 store.
Definition choice_17180(store:Store.t):option operation:=if is_zero(Store.acc 18066%num store)then choice_18113 store else choice_18114 store.
Definition choice_17333(store:Store.t):option operation:=if is_zero(Store.acc 17757%num store)then choice_17180 store else choice_17756 store.
Definition choice_17275(store:Store.t):option operation:=if is_zero(Store.acc 17309%num store)then choice_17180 store else choice_17333 store.
Definition choice_17181(store:Store.t):option operation:=if is_zero(Store.acc 17251%num store)then choice_17180 store else choice_17275 store.
Definition choice_16254(store:Store.t):option operation:=if is_zero(Store.acc 17133%num store)then choice_17180 store else choice_17181 store.
Definition choice_16433(store:Store.t):option operation:=if is_zero(Store.acc 16857%num store)then choice_16254 store else choice_16856 store.
Definition choice_16407(store:Store.t):option operation:=if is_zero(Store.acc 16409%num store)then choice_16254 store else choice_16433 store.
Definition choice_16349(store:Store.t):option operation:=if is_zero(Store.acc 16383%num store)then choice_16254 store else choice_16407 store.
Definition choice_16255(store:Store.t):option operation:=if is_zero(Store.acc 16325%num store)then choice_16254 store else choice_16349 store.
Definition choice_15323(store:Store.t):option operation:=if is_zero(Store.acc 16207%num store)then choice_16254 store else choice_16255 store.
Definition choice_15503(store:Store.t):option operation:=if is_zero(Store.acc 15928%num store)then choice_15323 store else choice_15927 store.
Definition choice_15477(store:Store.t):option operation:=if is_zero(Store.acc 15479%num store)then choice_15323 store else choice_15503 store.
Definition choice_15419(store:Store.t):option operation:=if is_zero(Store.acc 15453%num store)then choice_15323 store else choice_15477 store.
Definition choice_15324(store:Store.t):option operation:=if is_zero(Store.acc 15395%num store)then choice_15323 store else choice_15419 store.
Definition choice_14663(store:Store.t):option operation:=if is_zero(Store.acc 15276%num store)then choice_15323 store else choice_15324 store.
Definition choice_14580(store:Store.t):option operation:=if is_zero(Store.acc 9772%num store)then choice_14662 store else choice_14663 store.
Definition choice_10205(store:Store.t):option operation:=choice_14580 store.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma mux_choice sink guard left right sl sr:
 TE.vtyp left(V.view_types view)=Fuint 64 ->TE.vtyp right(V.view_types view)=Fuint 64 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](V.view_types view)(A.lane_store view)sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 C.fit(Fuint 64)(Store.acc left(A.lane_store view))=C.fit(Fuint 64)(payload(A.lane_store view)sl) ->
 C.fit(Fuint 64)(Store.acc right(A.lane_store view))=C.fit(Fuint 64)(payload(A.lane_store view)sr) ->
 Store.acc sink(A.lane_store view)=C.fit(Fuint 64)(payload(A.lane_store view)(if is_zero(Store.acc guard(A.lane_store view))then sr else sl)).
Proof.
 move=>TL TR Node Left Right.
 have[_ Saved]:=P.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 rewrite P.value_mux !P.value_ref in Saved. cbn[LoFirrtl.type_of_fexpr]in Saved.
 rewrite TL TR in Saved.
 cbn[Nat.max Nat.sub]in Saved. rewrite ?zext0 in Saved.
 case Guard:(is_zero(Store.acc guard(A.lane_store view)))in Saved |- *.
 - exact(Logic.eq_trans Saved Right).
 - exact(Logic.eq_trans Saved Left).
Qed.
Theorem actual_selected_payload:
 Store.acc 10205%num(A.lane_store view)=C.fit(Fuint 64)(payload(A.lane_store view)(choice_10205(A.lane_store view))).
Proof.
 have Value20545:=M.masked_csrrw view.
 have Value19641:=M.masked_csrrs view.
 have Value18715:=M.masked_csrrc view.
 have Value17756:=M.masked_csrrwi view.
 have Value16856:=M.masked_csrrsi view.
 have Value15927:=M.masked_csrrci view.
 have Value20095:=mux_choice 20095%num 20546%num 20545%num 14662%num (choice_20545(A.lane_store view))(choice_14662(A.lane_store view)) (N.actual_type64 view 20545%num ltac:(unfold B.targets64;do 6 right;left;reflexivity)) (N.actual_type64 view 14662%num ltac:(unfold B.targets64;do 67 right;left;reflexivity)) (V.view_nodes view 20095%num _ ltac:(apply B.pending;unfold B.statements;do 7 right;left;reflexivity)) ltac:(rewrite Value20545 P.fit_idempotent;reflexivity) ltac:(reflexivity).
 have Value20037:=mux_choice 20037%num 20071%num 20095%num 14662%num (choice_20095(A.lane_store view))(choice_14662(A.lane_store view)) (N.actual_type64 view 20095%num ltac:(unfold B.targets64;do 7 right;left;reflexivity)) (N.actual_type64 view 14662%num ltac:(unfold B.targets64;do 67 right;left;reflexivity)) (V.view_nodes view 20037%num _ ltac:(apply B.pending;unfold B.statements;do 8 right;left;reflexivity)) ltac:(rewrite Value20095 P.fit_idempotent;reflexivity) ltac:(reflexivity).
 have Value19943:=mux_choice 19943%num 20013%num 20037%num 14662%num (choice_20037(A.lane_store view))(choice_14662(A.lane_store view)) (N.actual_type64 view 20037%num ltac:(unfold B.targets64;do 8 right;left;reflexivity)) (N.actual_type64 view 14662%num ltac:(unfold B.targets64;do 67 right;left;reflexivity)) (V.view_nodes view 19943%num _ ltac:(apply B.pending;unfold B.statements;do 9 right;left;reflexivity)) ltac:(rewrite Value20037 P.fit_idempotent;reflexivity) ltac:(reflexivity).
 have Value19039:=mux_choice 19039%num 19917%num 19943%num 14662%num (choice_19943(A.lane_store view))(choice_14662(A.lane_store view)) (N.actual_type64 view 19943%num ltac:(unfold B.targets64;do 9 right;left;reflexivity)) (N.actual_type64 view 14662%num ltac:(unfold B.targets64;do 67 right;left;reflexivity)) (V.view_nodes view 19039%num _ ltac:(apply B.pending;unfold B.statements;do 10 right;left;reflexivity)) ltac:(rewrite Value19943 P.fit_idempotent;reflexivity) ltac:(reflexivity).
 have Value19218:=mux_choice 19218%num 19642%num 19641%num 19039%num (choice_19641(A.lane_store view))(choice_19039(A.lane_store view)) (N.actual_type64 view 19641%num ltac:(unfold B.targets64;do 16 right;left;reflexivity)) (N.actual_type64 view 19039%num ltac:(unfold B.targets64;do 10 right;left;reflexivity)) (V.view_nodes view 19218%num _ ltac:(apply B.pending;unfold B.statements;do 17 right;left;reflexivity)) ltac:(rewrite Value19641 P.fit_idempotent;reflexivity) ltac:(rewrite Value19039 P.fit_idempotent;reflexivity).
 have Value19192:=mux_choice 19192%num 19194%num 19218%num 19039%num (choice_19218(A.lane_store view))(choice_19039(A.lane_store view)) (N.actual_type64 view 19218%num ltac:(unfold B.targets64;do 17 right;left;reflexivity)) (N.actual_type64 view 19039%num ltac:(unfold B.targets64;do 10 right;left;reflexivity)) (V.view_nodes view 19192%num _ ltac:(apply B.pending;unfold B.statements;do 18 right;left;reflexivity)) ltac:(rewrite Value19218 P.fit_idempotent;reflexivity) ltac:(rewrite Value19039 P.fit_idempotent;reflexivity).
 have Value19134:=mux_choice 19134%num 19168%num 19192%num 19039%num (choice_19192(A.lane_store view))(choice_19039(A.lane_store view)) (N.actual_type64 view 19192%num ltac:(unfold B.targets64;do 18 right;left;reflexivity)) (N.actual_type64 view 19039%num ltac:(unfold B.targets64;do 10 right;left;reflexivity)) (V.view_nodes view 19134%num _ ltac:(apply B.pending;unfold B.statements;do 19 right;left;reflexivity)) ltac:(rewrite Value19192 P.fit_idempotent;reflexivity) ltac:(rewrite Value19039 P.fit_idempotent;reflexivity).
 have Value19040:=mux_choice 19040%num 19110%num 19134%num 19039%num (choice_19134(A.lane_store view))(choice_19039(A.lane_store view)) (N.actual_type64 view 19134%num ltac:(unfold B.targets64;do 19 right;left;reflexivity)) (N.actual_type64 view 19039%num ltac:(unfold B.targets64;do 10 right;left;reflexivity)) (V.view_nodes view 19040%num _ ltac:(apply B.pending;unfold B.statements;do 20 right;left;reflexivity)) ltac:(rewrite Value19134 P.fit_idempotent;reflexivity) ltac:(rewrite Value19039 P.fit_idempotent;reflexivity).
 have Value18113:=mux_choice 18113%num 18992%num 19040%num 19039%num (choice_19040(A.lane_store view))(choice_19039(A.lane_store view)) (N.actual_type64 view 19040%num ltac:(unfold B.targets64;do 20 right;left;reflexivity)) (N.actual_type64 view 19039%num ltac:(unfold B.targets64;do 10 right;left;reflexivity)) (V.view_nodes view 18113%num _ ltac:(apply B.pending;unfold B.statements;do 21 right;left;reflexivity)) ltac:(rewrite Value19040 P.fit_idempotent;reflexivity) ltac:(rewrite Value19039 P.fit_idempotent;reflexivity).
 have Value18292:=mux_choice 18292%num 18716%num 18715%num 18113%num (choice_18715(A.lane_store view))(choice_18113(A.lane_store view)) (N.actual_type64 view 18715%num ltac:(unfold B.targets64;do 27 right;left;reflexivity)) (N.actual_type64 view 18113%num ltac:(unfold B.targets64;do 21 right;left;reflexivity)) (V.view_nodes view 18292%num _ ltac:(apply B.pending;unfold B.statements;do 28 right;left;reflexivity)) ltac:(rewrite Value18715 P.fit_idempotent;reflexivity) ltac:(rewrite Value18113 P.fit_idempotent;reflexivity).
 have Value18266:=mux_choice 18266%num 18268%num 18292%num 18113%num (choice_18292(A.lane_store view))(choice_18113(A.lane_store view)) (N.actual_type64 view 18292%num ltac:(unfold B.targets64;do 28 right;left;reflexivity)) (N.actual_type64 view 18113%num ltac:(unfold B.targets64;do 21 right;left;reflexivity)) (V.view_nodes view 18266%num _ ltac:(apply B.pending;unfold B.statements;do 29 right;left;reflexivity)) ltac:(rewrite Value18292 P.fit_idempotent;reflexivity) ltac:(rewrite Value18113 P.fit_idempotent;reflexivity).
 have Value18208:=mux_choice 18208%num 18242%num 18266%num 18113%num (choice_18266(A.lane_store view))(choice_18113(A.lane_store view)) (N.actual_type64 view 18266%num ltac:(unfold B.targets64;do 29 right;left;reflexivity)) (N.actual_type64 view 18113%num ltac:(unfold B.targets64;do 21 right;left;reflexivity)) (V.view_nodes view 18208%num _ ltac:(apply B.pending;unfold B.statements;do 30 right;left;reflexivity)) ltac:(rewrite Value18266 P.fit_idempotent;reflexivity) ltac:(rewrite Value18113 P.fit_idempotent;reflexivity).
 have Value18114:=mux_choice 18114%num 18184%num 18208%num 18113%num (choice_18208(A.lane_store view))(choice_18113(A.lane_store view)) (N.actual_type64 view 18208%num ltac:(unfold B.targets64;do 30 right;left;reflexivity)) (N.actual_type64 view 18113%num ltac:(unfold B.targets64;do 21 right;left;reflexivity)) (V.view_nodes view 18114%num _ ltac:(apply B.pending;unfold B.statements;do 31 right;left;reflexivity)) ltac:(rewrite Value18208 P.fit_idempotent;reflexivity) ltac:(rewrite Value18113 P.fit_idempotent;reflexivity).
 have Value17180:=mux_choice 17180%num 18066%num 18114%num 18113%num (choice_18114(A.lane_store view))(choice_18113(A.lane_store view)) (N.actual_type64 view 18114%num ltac:(unfold B.targets64;do 31 right;left;reflexivity)) (N.actual_type64 view 18113%num ltac:(unfold B.targets64;do 21 right;left;reflexivity)) (V.view_nodes view 17180%num _ ltac:(apply B.pending;unfold B.statements;do 32 right;left;reflexivity)) ltac:(rewrite Value18114 P.fit_idempotent;reflexivity) ltac:(rewrite Value18113 P.fit_idempotent;reflexivity).
 have Value17333:=mux_choice 17333%num 17757%num 17756%num 17180%num (choice_17756(A.lane_store view))(choice_17180(A.lane_store view)) (N.actual_type64 view 17756%num ltac:(unfold B.targets64;do 38 right;left;reflexivity)) (N.actual_type64 view 17180%num ltac:(unfold B.targets64;do 32 right;left;reflexivity)) (V.view_nodes view 17333%num _ ltac:(apply B.pending;unfold B.statements;do 40 right;left;reflexivity)) ltac:(rewrite Value17756 P.fit_idempotent;reflexivity) ltac:(rewrite Value17180 P.fit_idempotent;reflexivity).
 have Value17275:=mux_choice 17275%num 17309%num 17333%num 17180%num (choice_17333(A.lane_store view))(choice_17180(A.lane_store view)) (N.actual_type64 view 17333%num ltac:(unfold B.targets64;do 39 right;left;reflexivity)) (N.actual_type64 view 17180%num ltac:(unfold B.targets64;do 32 right;left;reflexivity)) (V.view_nodes view 17275%num _ ltac:(apply B.pending;unfold B.statements;do 41 right;left;reflexivity)) ltac:(rewrite Value17333 P.fit_idempotent;reflexivity) ltac:(rewrite Value17180 P.fit_idempotent;reflexivity).
 have Value17181:=mux_choice 17181%num 17251%num 17275%num 17180%num (choice_17275(A.lane_store view))(choice_17180(A.lane_store view)) (N.actual_type64 view 17275%num ltac:(unfold B.targets64;do 40 right;left;reflexivity)) (N.actual_type64 view 17180%num ltac:(unfold B.targets64;do 32 right;left;reflexivity)) (V.view_nodes view 17181%num _ ltac:(apply B.pending;unfold B.statements;do 42 right;left;reflexivity)) ltac:(rewrite Value17275 P.fit_idempotent;reflexivity) ltac:(rewrite Value17180 P.fit_idempotent;reflexivity).
 have Value16254:=mux_choice 16254%num 17133%num 17181%num 17180%num (choice_17181(A.lane_store view))(choice_17180(A.lane_store view)) (N.actual_type64 view 17181%num ltac:(unfold B.targets64;do 41 right;left;reflexivity)) (N.actual_type64 view 17180%num ltac:(unfold B.targets64;do 32 right;left;reflexivity)) (V.view_nodes view 16254%num _ ltac:(apply B.pending;unfold B.statements;do 43 right;left;reflexivity)) ltac:(rewrite Value17181 P.fit_idempotent;reflexivity) ltac:(rewrite Value17180 P.fit_idempotent;reflexivity).
 have Value16433:=mux_choice 16433%num 16857%num 16856%num 16254%num (choice_16856(A.lane_store view))(choice_16254(A.lane_store view)) (N.actual_type64 view 16856%num ltac:(unfold B.targets64;do 48 right;left;reflexivity)) (N.actual_type64 view 16254%num ltac:(unfold B.targets64;do 42 right;left;reflexivity)) (V.view_nodes view 16433%num _ ltac:(apply B.pending;unfold B.statements;do 50 right;left;reflexivity)) ltac:(rewrite Value16856 P.fit_idempotent;reflexivity) ltac:(rewrite Value16254 P.fit_idempotent;reflexivity).
 have Value16407:=mux_choice 16407%num 16409%num 16433%num 16254%num (choice_16433(A.lane_store view))(choice_16254(A.lane_store view)) (N.actual_type64 view 16433%num ltac:(unfold B.targets64;do 49 right;left;reflexivity)) (N.actual_type64 view 16254%num ltac:(unfold B.targets64;do 42 right;left;reflexivity)) (V.view_nodes view 16407%num _ ltac:(apply B.pending;unfold B.statements;do 51 right;left;reflexivity)) ltac:(rewrite Value16433 P.fit_idempotent;reflexivity) ltac:(rewrite Value16254 P.fit_idempotent;reflexivity).
 have Value16349:=mux_choice 16349%num 16383%num 16407%num 16254%num (choice_16407(A.lane_store view))(choice_16254(A.lane_store view)) (N.actual_type64 view 16407%num ltac:(unfold B.targets64;do 50 right;left;reflexivity)) (N.actual_type64 view 16254%num ltac:(unfold B.targets64;do 42 right;left;reflexivity)) (V.view_nodes view 16349%num _ ltac:(apply B.pending;unfold B.statements;do 52 right;left;reflexivity)) ltac:(rewrite Value16407 P.fit_idempotent;reflexivity) ltac:(rewrite Value16254 P.fit_idempotent;reflexivity).
 have Value16255:=mux_choice 16255%num 16325%num 16349%num 16254%num (choice_16349(A.lane_store view))(choice_16254(A.lane_store view)) (N.actual_type64 view 16349%num ltac:(unfold B.targets64;do 51 right;left;reflexivity)) (N.actual_type64 view 16254%num ltac:(unfold B.targets64;do 42 right;left;reflexivity)) (V.view_nodes view 16255%num _ ltac:(apply B.pending;unfold B.statements;do 53 right;left;reflexivity)) ltac:(rewrite Value16349 P.fit_idempotent;reflexivity) ltac:(rewrite Value16254 P.fit_idempotent;reflexivity).
 have Value15323:=mux_choice 15323%num 16207%num 16255%num 16254%num (choice_16255(A.lane_store view))(choice_16254(A.lane_store view)) (N.actual_type64 view 16255%num ltac:(unfold B.targets64;do 52 right;left;reflexivity)) (N.actual_type64 view 16254%num ltac:(unfold B.targets64;do 42 right;left;reflexivity)) (V.view_nodes view 15323%num _ ltac:(apply B.pending;unfold B.statements;do 54 right;left;reflexivity)) ltac:(rewrite Value16255 P.fit_idempotent;reflexivity) ltac:(rewrite Value16254 P.fit_idempotent;reflexivity).
 have Value15503:=mux_choice 15503%num 15928%num 15927%num 15323%num (choice_15927(A.lane_store view))(choice_15323(A.lane_store view)) (N.actual_type64 view 15927%num ltac:(unfold B.targets64;do 59 right;left;reflexivity)) (N.actual_type64 view 15323%num ltac:(unfold B.targets64;do 53 right;left;reflexivity)) (V.view_nodes view 15503%num _ ltac:(apply B.pending;unfold B.statements;do 61 right;left;reflexivity)) ltac:(rewrite Value15927 P.fit_idempotent;reflexivity) ltac:(rewrite Value15323 P.fit_idempotent;reflexivity).
 have Value15477:=mux_choice 15477%num 15479%num 15503%num 15323%num (choice_15503(A.lane_store view))(choice_15323(A.lane_store view)) (N.actual_type64 view 15503%num ltac:(unfold B.targets64;do 60 right;left;reflexivity)) (N.actual_type64 view 15323%num ltac:(unfold B.targets64;do 53 right;left;reflexivity)) (V.view_nodes view 15477%num _ ltac:(apply B.pending;unfold B.statements;do 62 right;left;reflexivity)) ltac:(rewrite Value15503 P.fit_idempotent;reflexivity) ltac:(rewrite Value15323 P.fit_idempotent;reflexivity).
 have Value15419:=mux_choice 15419%num 15453%num 15477%num 15323%num (choice_15477(A.lane_store view))(choice_15323(A.lane_store view)) (N.actual_type64 view 15477%num ltac:(unfold B.targets64;do 61 right;left;reflexivity)) (N.actual_type64 view 15323%num ltac:(unfold B.targets64;do 53 right;left;reflexivity)) (V.view_nodes view 15419%num _ ltac:(apply B.pending;unfold B.statements;do 63 right;left;reflexivity)) ltac:(rewrite Value15477 P.fit_idempotent;reflexivity) ltac:(rewrite Value15323 P.fit_idempotent;reflexivity).
 have Value15324:=mux_choice 15324%num 15395%num 15419%num 15323%num (choice_15419(A.lane_store view))(choice_15323(A.lane_store view)) (N.actual_type64 view 15419%num ltac:(unfold B.targets64;do 62 right;left;reflexivity)) (N.actual_type64 view 15323%num ltac:(unfold B.targets64;do 53 right;left;reflexivity)) (V.view_nodes view 15324%num _ ltac:(apply B.pending;unfold B.statements;do 64 right;left;reflexivity)) ltac:(rewrite Value15419 P.fit_idempotent;reflexivity) ltac:(rewrite Value15323 P.fit_idempotent;reflexivity).
 have Value14663:=mux_choice 14663%num 15276%num 15324%num 15323%num (choice_15324(A.lane_store view))(choice_15323(A.lane_store view)) (N.actual_type64 view 15324%num ltac:(unfold B.targets64;do 63 right;left;reflexivity)) (N.actual_type64 view 15323%num ltac:(unfold B.targets64;do 53 right;left;reflexivity)) (V.view_nodes view 14663%num _ ltac:(apply B.pending;unfold B.statements;do 65 right;left;reflexivity)) ltac:(rewrite Value15324 P.fit_idempotent;reflexivity) ltac:(rewrite Value15323 P.fit_idempotent;reflexivity).
 have Value14580:=mux_choice 14580%num 9772%num 14663%num 14662%num (choice_14663(A.lane_store view))(choice_14662(A.lane_store view)) (N.actual_type64 view 14663%num ltac:(unfold B.targets64;do 64 right;left;reflexivity)) (N.actual_type64 view 14662%num ltac:(unfold B.targets64;do 67 right;left;reflexivity)) (V.view_nodes view 14580%num _ ltac:(apply B.pending;unfold B.statements;do 66 right;left;reflexivity)) ltac:(rewrite Value14663 P.fit_idempotent;reflexivity) ltac:(reflexivity).
 have[_ Value10205]:=P.node_legacy choices phase[::]_ _ _ _ (V.view_nodes view 10205%num (@Eref VarOrder.T 14580%num) ltac:(apply B.pending;unfold B.statements;do 67 right;left;reflexivity))Logic.eq_refl.
 rewrite P.value_ref in Value10205. cbn[LoFirrtl.type_of_fexpr]in Value10205. rewrite(N.actual_type64 view 14580%num ltac:(unfold B.targets64;do 65 right;left;reflexivity)) Value14580 P.fit_idempotent in Value10205.
 exact Value10205.
Qed.
Theorem actual_output_payload:
 Store.acc 9848%num(A.lane_store view)=C.fit(Fuint 64)(payload(A.lane_store view)(choice_10205(A.lane_store view))).
Proof.
 have Typ:=ReferenceMisaCSRRWICommit.ReferenceMisaCSRRWICommit.output_type view.
 have Alias:=A.lane_reference_connection view 9848%num 10205%num 64 ltac:(apply MisaReferenceOutputBindings.MisaReferenceOutputBindings.pending;unfold MisaReferenceOutputBindings.MisaReferenceOutputBindings.statements;do 16 right;left;reflexivity)Typ.
 by rewrite Alias actual_selected_payload P.fit_idempotent.
Qed.
End Actual.
Print Assumptions actual_output_payload.
End MisaReferenceActualChoice.
