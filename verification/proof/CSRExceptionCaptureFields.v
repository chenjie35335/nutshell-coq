From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane CSRExceptionCaptureBindings CSRExceptionQueueWrite ParameterizedRFTransitionCone.
Module CSRExceptionCaptureFields.
Definition remaining field store :=
 if field==3 then LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 48372%num store) else
 if field==13 then LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 49924%num store) else
 if field==14 then LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 48497%num store) else [::false].
Lemma type1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In (id,Fuint 1) CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields ->
 TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact (CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.field_type view id (Fuint 1)). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Theorem actual_inputs {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) field : field < 16 ->
 Store.acc (CSRExceptionQueueWrite.CSRExceptionQueueWrite.input0_field field) (ActualRegisterLane.ActualRegisterLane.lane_store view)=remaining field (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct field as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|field]]]]]]]]]]]]]]]]; intro Bound; try discriminate Bound; cbn [CSRExceptionQueueWrite.CSRExceptionQueueWrite.input0_field remaining nth eqn].
 - have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3367%num) (46689%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 0 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 0 right;left;reflexivity).
   have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46689%num) (48483%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 1 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 1 right;left;reflexivity).
   have [word [Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (48483%num) (@Econst VarOrder.T(Fuint 1)[::false]) ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 2 right;left;reflexivity).
   change (Some [::false]=Some word) in Value. injection Value as Word. subst word.
   rewrite (type1 view (48483%num) ltac:(unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 2 right;left;reflexivity)) in Sink.
   change(Store.acc (48483%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) in Sink.
   by rewrite E0 E1 Sink.
 - have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3368%num) (46690%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 3 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 3 right;left;reflexivity).
   have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46690%num) (48484%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 4 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 4 right;left;reflexivity).
   have [word [Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (48484%num) (@Econst VarOrder.T(Fuint 1)[::false]) ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 5 right;left;reflexivity).
   change (Some [::false]=Some word) in Value. injection Value as Word. subst word.
   rewrite (type1 view (48484%num) ltac:(unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 5 right;left;reflexivity)) in Sink.
   change(Store.acc (48484%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) in Sink.
   by rewrite E0 E1 Sink.
 - have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3369%num) (46691%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 6 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 6 right;left;reflexivity).
   have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46691%num) (48485%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 7 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 7 right;left;reflexivity).
   have [word [Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (48485%num) (@Econst VarOrder.T(Fuint 1)[::false]) ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 8 right;left;reflexivity).
   change (Some [::false]=Some word) in Value. injection Value as Word. subst word.
   rewrite (type1 view (48485%num) ltac:(unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 8 right;left;reflexivity)) in Sink.
   change(Store.acc (48485%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) in Sink.
   by rewrite E0 E1 Sink.
 - have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3370%num) (46692%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 9 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 9 right;left;reflexivity).
   have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46692%num) (48486%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 10 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 10 right;left;reflexivity).
   have E2:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (48486%num) (48372%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 11 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 11 right;left;reflexivity).
   by rewrite E0 E1 E2 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 - have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3371%num) (46693%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 12 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 12 right;left;reflexivity).
   have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46693%num) (48487%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 13 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 13 right;left;reflexivity).
   have [word [Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (48487%num) (@Econst VarOrder.T(Fuint 1)[::false]) ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 14 right;left;reflexivity).
   change (Some [::false]=Some word) in Value. injection Value as Word. subst word.
   rewrite (type1 view (48487%num) ltac:(unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 14 right;left;reflexivity)) in Sink.
   change(Store.acc (48487%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) in Sink.
   by rewrite E0 E1 Sink.
 - have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3372%num) (46694%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 15 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 15 right;left;reflexivity).
   have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46694%num) (48488%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 16 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 16 right;left;reflexivity).
   have [word [Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (48488%num) (@Econst VarOrder.T(Fuint 1)[::false]) ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 17 right;left;reflexivity).
   change (Some [::false]=Some word) in Value. injection Value as Word. subst word.
   rewrite (type1 view (48488%num) ltac:(unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 17 right;left;reflexivity)) in Sink.
   change(Store.acc (48488%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) in Sink.
   by rewrite E0 E1 Sink.
 - have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3373%num) (46695%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 18 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 18 right;left;reflexivity).
   have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46695%num) (48489%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 19 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 19 right;left;reflexivity).
   have [word [Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (48489%num) (@Econst VarOrder.T(Fuint 1)[::false]) ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 20 right;left;reflexivity).
   change (Some [::false]=Some word) in Value. injection Value as Word. subst word.
   rewrite (type1 view (48489%num) ltac:(unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 20 right;left;reflexivity)) in Sink.
   change(Store.acc (48489%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) in Sink.
   by rewrite E0 E1 Sink.
 - have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3374%num) (46696%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 21 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 21 right;left;reflexivity).
   have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46696%num) (48490%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 22 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 22 right;left;reflexivity).
   have [word [Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (48490%num) (@Econst VarOrder.T(Fuint 1)[::false]) ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 23 right;left;reflexivity).
   change (Some [::false]=Some word) in Value. injection Value as Word. subst word.
   rewrite (type1 view (48490%num) ltac:(unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 23 right;left;reflexivity)) in Sink.
   change(Store.acc (48490%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) in Sink.
   by rewrite E0 E1 Sink.
 - have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3375%num) (46697%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 24 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 24 right;left;reflexivity).
   have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46697%num) (48491%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 25 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 25 right;left;reflexivity).
   have [word [Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (48491%num) (@Econst VarOrder.T(Fuint 1)[::false]) ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 26 right;left;reflexivity).
   change (Some [::false]=Some word) in Value. injection Value as Word. subst word.
   rewrite (type1 view (48491%num) ltac:(unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 26 right;left;reflexivity)) in Sink.
   change(Store.acc (48491%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) in Sink.
   by rewrite E0 E1 Sink.
 - have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3376%num) (46698%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 27 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 27 right;left;reflexivity).
   have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46698%num) (48492%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 28 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 28 right;left;reflexivity).
   have [word [Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (48492%num) (@Econst VarOrder.T(Fuint 1)[::false]) ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 29 right;left;reflexivity).
   change (Some [::false]=Some word) in Value. injection Value as Word. subst word.
   rewrite (type1 view (48492%num) ltac:(unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 29 right;left;reflexivity)) in Sink.
   change(Store.acc (48492%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) in Sink.
   by rewrite E0 E1 Sink.
 - have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3377%num) (46699%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 30 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 30 right;left;reflexivity).
   have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46699%num) (48493%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 31 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 31 right;left;reflexivity).
   have [word [Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (48493%num) (@Econst VarOrder.T(Fuint 1)[::false]) ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 32 right;left;reflexivity).
   change (Some [::false]=Some word) in Value. injection Value as Word. subst word.
   rewrite (type1 view (48493%num) ltac:(unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 32 right;left;reflexivity)) in Sink.
   change(Store.acc (48493%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) in Sink.
   by rewrite E0 E1 Sink.
 - have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3378%num) (46700%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 33 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 33 right;left;reflexivity).
   have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46700%num) (48494%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 34 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 34 right;left;reflexivity).
   have [word [Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (48494%num) (@Econst VarOrder.T(Fuint 1)[::false]) ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 35 right;left;reflexivity).
   change (Some [::false]=Some word) in Value. injection Value as Word. subst word.
   rewrite (type1 view (48494%num) ltac:(unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 35 right;left;reflexivity)) in Sink.
   change(Store.acc (48494%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) in Sink.
   by rewrite E0 E1 Sink.
 - have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3379%num) (46701%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 36 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 36 right;left;reflexivity).
   have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46701%num) (48495%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 37 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 37 right;left;reflexivity).
   have [word [Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (48495%num) (@Econst VarOrder.T(Fuint 1)[::false]) ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 38 right;left;reflexivity).
   change (Some [::false]=Some word) in Value. injection Value as Word. subst word.
   rewrite (type1 view (48495%num) ltac:(unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 38 right;left;reflexivity)) in Sink.
   change(Store.acc (48495%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) in Sink.
   by rewrite E0 E1 Sink.
 - have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3380%num) (46702%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 39 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 39 right;left;reflexivity).
   have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46702%num) (48496%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 40 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 40 right;left;reflexivity).
   have E2:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (48496%num) (49924%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 41 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 41 right;left;reflexivity).
   by rewrite E0 E1 E2 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 - have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3381%num) (46703%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 42 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 42 right;left;reflexivity).
   have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46703%num) (48497%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 43 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 43 right;left;reflexivity).
   have E2:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (48497%num) (49925%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 44 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 44 right;left;reflexivity).
   by rewrite E0 E1 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 - have E0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (3382%num) (46704%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 45 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 45 right;left;reflexivity).
   have E1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (46704%num) (48498%num) 1 ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 46 right;left;reflexivity) ltac:(apply type1;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 46 right;left;reflexivity).
   have [word [Value Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (48498%num) (@Econst VarOrder.T(Fuint 1)[::false]) ltac:(apply CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.pending;unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.statements;do 47 right;left;reflexivity).
   change (Some [::false]=Some word) in Value. injection Value as Word. subst word.
   rewrite (type1 view (48498%num) ltac:(unfold CSRExceptionCaptureBindings.CSRExceptionCaptureBindings.typed_fields;do 47 right;left;reflexivity)) in Sink.
   change(Store.acc (48498%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]) in Sink.
   by rewrite E0 E1 Sink.
Qed.
Print Assumptions actual_inputs.
End CSRExceptionCaptureFields.
