From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ActualFlatEdgeView ActualRegisterLane CSRRegisterSourceKindRouteBindings CSRRegisterSourceKindActual CSRRegisterSourceKindDecode DUTFunctionPriorityLane0 DUTFunctionPriorityLane1 ParameterizedRFTransitionCone.
Module CSRRegisterSourceKindRoute.








Definition input_id second : VarOrder.T := if second then 2915%num else 3346%num.
Section Edge.
Context {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view.
Lemma input_0 : Store.acc (3346%num) store=Store.acc (49908%num) store.
Proof.
 have E0:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3346%num) (46668%num) 7
 ltac:(apply NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.pending;unfold NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.statements;do 0 right;left;reflexivity)
 (NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.field_type view (3346%num) (Fuint 7) ltac:(unfold NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.fields;do 0 right;left;reflexivity)).
 have E1:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46668%num) (48462%num) 7
 ltac:(apply NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.pending;unfold NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.statements;do 1 right;left;reflexivity)
 (NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.field_type view (46668%num) (Fuint 7) ltac:(unfold NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.fields;do 1 right;left;reflexivity)).
 have E2:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (48462%num) (49908%num) 7
 ltac:(apply NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.pending;unfold NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.statements;do 2 right;left;reflexivity)
 (NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.field_type view (48462%num) (Fuint 7) ltac:(unfold NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.fields;do 2 right;left;reflexivity)).
 have [_ [Size _]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49908 view.
 rewrite E0 E1 E2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -Size low_size. reflexivity.
Qed.
Lemma input_1 : Store.acc (2915%num) store=Store.acc (48522%num) store.
Proof.
 have E0:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (2915%num) (46612%num) 7
 ltac:(apply NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.pending;unfold NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.statements;do 3 right;left;reflexivity)
 (NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.field_type view (2915%num) (Fuint 7) ltac:(unfold NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.fields;do 3 right;left;reflexivity)).
 have E1:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46612%num) (48406%num) 7
 ltac:(apply NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.pending;unfold NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.statements;do 4 right;left;reflexivity)
 (NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.field_type view (46612%num) (Fuint 7) ltac:(unfold NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.fields;do 4 right;left;reflexivity)).
 have E2:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (48406%num) (48522%num) 7
 ltac:(apply NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.pending;unfold NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.statements;do 5 right;left;reflexivity)
 (NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.field_type view (48406%num) (Fuint 7) ltac:(unfold NutProof.CSRRegisterSourceKindRouteBindings.CSRRegisterSourceKindRouteBindings.fields;do 5 right;left;reflexivity)).
 have [_ [Size _]]:=DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.field_48522 view.
 rewrite E0 E1 E2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -Size low_size. reflexivity.
Qed.
Theorem input_function second : Store.acc (input_id second) store=Store.acc (NutProof.CSRRegisterSourceKindActual.CSRRegisterSourceKindActual.function_id second) store.
Proof. destruct second; [exact input_1|exact input_0]. Qed.
Theorem fitted_input_function second : LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (input_id second) store)=Store.acc (NutProof.CSRRegisterSourceKindActual.CSRRegisterSourceKindActual.function_id second) store.
Proof.
 rewrite input_function. destruct second.
 - have [_ [Size _]]:=DUTFunctionPriorityLane1.DUTFunctionPriorityLane1.field_48522 view.
   by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /NutProof.CSRRegisterSourceKindActual.CSRRegisterSourceKindActual.function_id -Size low_size.
 - have [_ [Size _]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_49908 view.
   by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /NutProof.CSRRegisterSourceKindActual.CSRRegisterSourceKindActual.function_id -Size low_size.
Qed.
Theorem capture_zero_source op second :
 List.In op NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations -> LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (input_id second) store)=from_nat 7 op ->
 NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc (NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction second) store) -> extract 19 15 (NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second store)=zeros 5 ->
 Store.acc (DUTRawSourceKinds.DUTRawSourceKinds.input1 second) store=[::false] /\ NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 second store=zeros 5.
Proof.
 move=> Class Function Pattern Zero. rewrite fitted_input_function in Function.
 exact (NutProof.CSRRegisterSourceKindActual.CSRRegisterSourceKindActual.actual_zero_index view op second Class Function Pattern Zero).
Qed.
End Edge.
Print Assumptions input_function.
Print Assumptions capture_zero_source.
End CSRRegisterSourceKindRoute.
