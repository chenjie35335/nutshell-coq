From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require LoadSignExtensionDirectCone MemoryCanonicalAddress39 JALRRawLowTargetCompatibility.
From NutProof Require IMCExceptionTrapBindings IMCExceptionTrapUpdate.

Module IMCExceptionTrapPayload.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition positions := [::21975;20742;20743;20744;20745;19813;19814;19815;19816;19817].
Definition selected : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_21975;
 lo_module_0_stmt_20742;lo_module_0_stmt_20743;lo_module_0_stmt_20744;lo_module_0_stmt_20745;
 lo_module_0_stmt_19813;lo_module_0_stmt_19814;lo_module_0_stmt_19815;lo_module_0_stmt_19816;lo_module_0_stmt_19817].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=selected.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun n=>n<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filtered : all x0_pending_filter selected=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids TE.vtyp.
Lemma pending st : List.In st selected -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>In. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -slice in In. apply(selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions);last exact In.
   move=>n Member. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Member).
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filtered In).
Qed.
Ltac member := apply pending;cbn[selected List.In];tauto.
(* Exact address representation condition at the misaligned mtval port.
   No alignment or extension restriction is imposed on the input word. *)
Lemma sext_roundtrip word :
 sext 25 (low 39 word)=word <-> MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical word.
Proof.
 have Sign:=extract_msb (low 39 word). rewrite size_low in Sign.
 change (extract 38 38 (low 39 word)=[::msb (low 39 word)]) in Sign.
 rewrite MemoryCanonicalAddress39.MemoryCanonicalAddress39.sign_low39 in Sign.
 unfold MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical.
 rewrite Sign is_zero_singleton.
 have Upper:(if ~~ msb (low 39 word) then zeros 25 else ones 25)=copy 25 (msb (low 39 word))
    by case:(msb (low 39 word)).
 rewrite Upper. split.
 - move=>E. have Width:size word=64 by rewrite -{1}E size_sext size_low.
   have Low:low 64 word=word by rewrite -Width low_size.
   have Raw:=proj1 (JALRRawLowTargetCompatibility.JALRRawLowTargetCompatibility.canonical_sign_extension_iff word)
     (Logic.eq_trans E (Logic.eq_sym Low)).
   unfold JALRRawLowTargetCompatibility.JALRRawLowTargetCompatibility.canonical39 in Raw.
   split;first exact Width. by rewrite Low in Raw.
 - move=>[Width High]. have Low:low 64 word=word by rewrite -Width low_size.
   have Raw:JALRRawLowTargetCompatibility.JALRRawLowTargetCompatibility.canonical39 word.
   { unfold JALRRawLowTargetCompatibility.JALRRawLowTargetCompatibility.canonical39. by rewrite Low. }
   exact(Logic.eq_trans (proj2 (JALRRawLowTargetCompatibility.JALRRawLowTargetCompatibility.canonical_sign_extension_iff word) Raw) Low).
Qed.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Local Notation at_node := (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view).
Theorem epc_payload : Store.acc 42794%num wires=sext 25 (low 39 (Store.acc 8007%num wires)).
Proof.
 have FieldType:=IMCExceptionTrapBindings.IMCExceptionTrapBindings.field_type view 41536%num 39 Logic.eq_refl.
 have PC:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41536%num 8007%num 39 ltac:(member) FieldType.
 rewrite fit_uint_low in PC.
 have Width:size (Store.acc 41536%num wires)=39 by rewrite PC size_low.
 rewrite -PC.
 apply (proj2 (LoadSignExtensionDirectCone.LoadSignExtensionDirectCone.value choices phase [::] _ _
    41536%num 42810%num 42809%num 42808%num 42794%num 38 25 FieldType Width
    (at_node 42810%num (@Eprim_unop VarOrder.T (Uextr 38 38) (@Eref VarOrder.T 41536%num)) ltac:(member))
    (at_node 42809%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T 42810%num)) ltac:(member))
    (at_node 42808%num (@Emux VarOrder.T (@Eref VarOrder.T 42809%num)
        (@Econst VarOrder.T (Fuint 25) (ones 25)) (@Econst VarOrder.T (Fuint 25) (zeros 25))) ltac:(member))
    (at_node 42794%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T 42808%num) (@Eref VarOrder.T 41536%num)) ltac:(member)))).
Qed.

Theorem misalignment_payload : Store.acc 43597%num wires=sext 25 (low 39 (Store.acc 43615%num wires)).
Proof.
 have E:=at_node 43606%num (@Eprim_unop VarOrder.T (Uextr 38 0) (@Eref VarOrder.T 43615%num)) ltac:(member).
 have [FieldType Slice]:=node_legacy _ _ _ _ _ _ _ E Logic.eq_refl.
 change (TE.vtyp 43606%num (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39) in FieldType.
 change (Store.acc 43606%num wires=LoCircuit.LoCircuit.fit (Fuint 39) (extract 38 0 (Store.acc 43615%num wires))) in Slice.
 rewrite fit_uint_low -(@low_as_extract 39 _ Logic.eq_refl) (low_low _ (leqnn 39)) in Slice.
 have Width:size (Store.acc 43606%num wires)=39 by rewrite Slice size_low.
 rewrite -Slice.
 apply (proj2 (LoadSignExtensionDirectCone.LoadSignExtensionDirectCone.value choices phase [::] _ _
    43606%num 43614%num 43613%num 43612%num 43597%num 38 25 FieldType Width
    (at_node 43614%num (@Eprim_unop VarOrder.T (Uextr 38 38) (@Eref VarOrder.T 43606%num)) ltac:(member))
    (at_node 43613%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T 43614%num)) ltac:(member))
    (at_node 43612%num (@Emux VarOrder.T (@Eref VarOrder.T 43613%num)
        (@Econst VarOrder.T (Fuint 25) (ones 25)) (@Econst VarOrder.T (Fuint 25) (zeros 25))) ltac:(member))
    (at_node 43597%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T 43612%num) (@Eref VarOrder.T 43606%num)) ltac:(member)))).
Qed.

Theorem misaligned_mtval :
 is_zero (Store.acc 42807%num wires)=true -> is_zero (Store.acc 43598%num wires)=false ->
 Store.acc 41991%num wires = sext 25 (low 39 (Store.acc 43615%num wires)).
Proof.
 move=>Keep Mis.
 have V:=IMCExceptionTrapUpdate.IMCExceptionTrapUpdate.mtval_arbitration view.
 cbv beta zeta in V. rewrite Keep Mis misalignment_payload in V.
 have Width:size (sext 25 (low 39 (Store.acc 43615%num wires)))=64 by rewrite size_sext size_low.
 rewrite V.
 case:(is_zero (Store.acc 42680%num wires));case:(is_zero (Store.acc 42784%num wires));
 cbn[negb andb];by rewrite -Width low_size.
Qed.
Theorem misaligned_mtval_iff :
 is_zero (Store.acc 42807%num wires)=true -> is_zero (Store.acc 43598%num wires)=false ->
 (Store.acc 41991%num wires = Store.acc 43615%num wires <-> MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical (Store.acc 43615%num wires)).
Proof.
 move=>Keep Mis. rewrite (misaligned_mtval Keep Mis).
 apply sext_roundtrip.
Qed.
End Actual.
Print Assumptions epc_payload.
Print Assumptions misalignment_payload.
Print Assumptions misaligned_mtval.
Print Assumptions misaligned_mtval_iff.
End IMCExceptionTrapPayload.
