From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceMSequentialPCTypes ReferenceImmediateMuxSemantics ReferenceRFSharedTypeCertificates.
From NutProof Require IMCExceptionReferenceJumpImmediate.
From NutProof Require IMCExceptionCTransferGuard.
Module IMCExceptionCTransferImmediate.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Import IMCExceptionReferenceJumpImmediate.IMCExceptionReferenceJumpImmediate.
Import IMCExceptionCTransferGuard.IMCExceptionCTransferGuard.
Local Notation valid_position := ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position.
Local Notation pc_nodes := ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.nodes.
Local Notation pc_fields := ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.fields.
Local Notation listed := ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in.
Definition widths:seq (VarOrder.T*fgtyp):=[::(39891%num,Fuint 8);(39888%num,Fuint 55);
 (39871%num,Fuint 8);(39868%num,Fuint 55);(39818%num,Fuint 11);(39815%num,Fuint 52)].
Lemma widths_ok :
 let table:=propagate_node_types pc_nodes (frontier_type_table pc_fields) in
 all (fun f=>check_type_targets [::f.1] f.2 table) widths=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts TE.vtyp Store.acc
 ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.nodes
 ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.fields.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).
Lemma typed id w : (id,Fuint w) \in widths -> TE.vtyp id te=Fuint w.
Proof.
 move=>Member.
 have C:check_type_targets [::id] (Fuint w) (propagate_node_types pc_nodes (frontier_type_table pc_fields))=true.
 { exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ widths_ok (listed _ _ _ Member)). }
 exact (ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types [::id] (Fuint w) C view id (or_introl Logic.eq_refl)).
Qed.
Lemma packed_39396 : even_word (Store.acc 39396%num s).
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (equation view (193,16) 39887%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref value_literal in V. cbn[LoFirrtl.type_of_fexpr] in T,V.
 rewrite (typed 39891%num 8 Logic.eq_refl) in T,V.
 change (Store.acc 39887%num s=LoCircuit.LoCircuit.fit (Fuint 9) ([::false] ++ Store.acc 39891%num s)) in V.
 have Lower:even_word (Store.acc 39887%num s).
 { rewrite V. apply (even_cat 8 ([::false]) (Store.acc 39891%num s)). by eexists. }
 have [_ Word]:=node_legacy _ _ _ _ _ _ _ (equation view (193,20) 39396%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref in Word. cbn[LoFirrtl.type_of_fexpr] in Word.
 rewrite (typed 39888%num 55 Logic.eq_refl) T in Word.
 change (Store.acc 39396%num s=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 39887%num s ++ Store.acc 39888%num s)) in Word.
 rewrite Word. exact(even_cat 63 _ _ Lower).
Qed.
Lemma packed_39398 : even_word (Store.acc 39398%num s).
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (equation view (193,38) 39867%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref value_literal in V. cbn[LoFirrtl.type_of_fexpr] in T,V.
 rewrite (typed 39871%num 8 Logic.eq_refl) in T,V.
 change (Store.acc 39867%num s=LoCircuit.LoCircuit.fit (Fuint 9) ([::false] ++ Store.acc 39871%num s)) in V.
 have Lower:even_word (Store.acc 39867%num s).
 { rewrite V. apply (even_cat 8 ([::false]) (Store.acc 39871%num s)). by eexists. }
 have [_ Word]:=node_legacy _ _ _ _ _ _ _ (equation view (193,42) 39398%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref in Word. cbn[LoFirrtl.type_of_fexpr] in Word.
 rewrite (typed 39868%num 55 Logic.eq_refl) T in Word.
 change (Store.acc 39398%num s=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 39867%num s ++ Store.acc 39868%num s)) in Word.
 rewrite Word. exact(even_cat 63 _ _ Lower).
Qed.
Lemma packed_39402 : even_word (Store.acc 39402%num s).
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (equation view (193,95) 39814%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref value_literal in V. cbn[LoFirrtl.type_of_fexpr] in T,V.
 rewrite (typed 39818%num 11 Logic.eq_refl) in T,V.
 change (Store.acc 39814%num s=LoCircuit.LoCircuit.fit (Fuint 12) ([::false] ++ Store.acc 39818%num s)) in V.
 have Lower:even_word (Store.acc 39814%num s).
 { rewrite V. apply (even_cat 11 ([::false]) (Store.acc 39818%num s)). by eexists. }
 have [_ Word]:=node_legacy _ _ _ _ _ _ _ (equation view (193,99) 39402%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref in Word. cbn[LoFirrtl.type_of_fexpr] in Word.
 rewrite (typed 39815%num 52 Logic.eq_refl) T in Word.
 change (Store.acc 39402%num s=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 39814%num s ++ Store.acc 39815%num s)) in Word.
 rewrite Word. exact(even_cat 63 _ _ Lower).
Qed.
Lemma encoded op : is_zero(Store.acc(key op)s)=false -> even_word(Store.acc 39352%num s).
Proof.
 move=>Active. have Other:=higher_clear view op Active.
 apply (skip view (197,33) 39352%num 15269%num 39354%num 39353%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 15269%num Logic.eq_refl)).
 apply (skip view (197,32) 39353%num 15276%num 39356%num 39355%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 15276%num Logic.eq_refl)).
 apply (skip view (197,31) 39355%num 16207%num 39358%num 39357%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 16207%num Logic.eq_refl)).
 apply (skip view (197,30) 39357%num 17133%num 39360%num 39359%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 17133%num Logic.eq_refl)).
 apply (skip view (197,29) 39359%num 18066%num 39362%num 39361%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 18066%num Logic.eq_refl)).
 apply (skip view (197,28) 39361%num 18992%num 39364%num 39363%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 18992%num Logic.eq_refl)).
 apply (skip view (197,27) 39363%num 19917%num 39366%num 39365%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 19917%num Logic.eq_refl)).
 apply (skip view (197,26) 39365%num 20856%num 39368%num 39367%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 20856%num Logic.eq_refl)).
 apply (skip view (197,25) 39367%num 20863%num 39370%num 39369%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 20863%num Logic.eq_refl)).
 apply (skip view (197,24) 39369%num 20870%num 39372%num 39371%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 20870%num Logic.eq_refl)).
 apply (skip view (197,23) 39371%num 21070%num 39374%num 39373%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 21070%num Logic.eq_refl)).
 apply (skip view (197,22) 39373%num 23817%num 39376%num 39375%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 23817%num Logic.eq_refl)).
 apply (skip view (197,21) 39375%num 23905%num 39378%num 39377%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 23905%num Logic.eq_refl)).
 apply (skip view (197,20) 39377%num 24204%num 39380%num 39379%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 24204%num Logic.eq_refl)).
 apply (skip view (197,19) 39379%num 24549%num 39382%num 39381%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 24549%num Logic.eq_refl)).
 apply (skip view (197,18) 39381%num 24778%num 39384%num 39383%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 24778%num Logic.eq_refl)).
 apply (skip view (197,17) 39383%num 25830%num 39386%num 39385%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 25830%num Logic.eq_refl)).
 apply (skip view (197,16) 39385%num 25944%num 39388%num 39387%num 6 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 25944%num Logic.eq_refl)).
 apply (skip view (197,15) 39387%num 26061%num 39390%num 39389%num 6 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 26061%num Logic.eq_refl)).
 apply (skip view (197,14) 39389%num 26176%num 39392%num 39391%num 6 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 26176%num Logic.eq_refl)).
 apply (skip view (197,13) 39391%num 26604%num 39394%num 39393%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 26604%num Logic.eq_refl)).
 apply (arm view (197,12) 39393%num 26682%num 39396%num 39395%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl packed_39396).
 move=>N26682.
 apply (arm view (197,11) 39395%num 26736%num 39398%num 39397%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl packed_39398).
 move=>N26736.
 apply (skip view (197,10) 39397%num 26816%num 39400%num 39399%num 64
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    ltac:(by rewrite (ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.disabled_false view))).
 apply (arm view (197,9) 39399%num 26832%num 39402%num 39401%num
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl packed_39402).
 move=>N26832. destruct op.
 - change(is_zero(Store.acc 26682%num s)=false) in Active. by rewrite N26682 in Active.
 - change(is_zero(Store.acc 26736%num s)=false) in Active. by rewrite N26736 in Active.
 - change(is_zero(Store.acc 26832%num s)=false) in Active. by rewrite N26832 in Active.
Qed.
Theorem compressed_even op : is_zero(Store.acc(key op)s)=false -> even_word(Store.acc 23896%num s).
Proof.
 move=>Active.
 have [_ R]:=node_legacy _ _ _ _ _ _ _ (equation view (197,35) 23896%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_ref in R. cbn[LoFirrtl.type_of_fexpr] in R.
 rewrite R (field view 39351%num 64 Logic.eq_refl). apply (even_fit 63).
 have [_ W]:=node_legacy _ _ _ _ _ _ _ (equation view (197,34) 39351%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in W. cbn[LoFirrtl.type_of_fexpr] in W.
 rewrite (field view 39352%num 64 Logic.eq_refl) in W.
 case Valid:(is_zero (Store.acc 9772%num s)).
 - rewrite Valid in W. rewrite W. by eexists.
 rewrite Valid in W.
 change (Store.acc 39351%num s=LoCircuit.LoCircuit.fit (Fuint 64) (zext 0 (Store.acc 39352%num s))) in W.
 rewrite W zext0. exact (even_fit 63 _ (encoded op Active)).
Qed.
End Actual.
End IMCExceptionCTransferImmediate.
