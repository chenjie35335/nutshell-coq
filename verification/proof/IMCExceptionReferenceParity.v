From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceRFStandardSourceLeaves ReferenceMSequentialPCTypes ReferenceImmediateMuxSemantics ReferenceRFSharedTypeCertificates.
From NutProof Require IMCExceptionReferenceJumpImmediate.
From NutProof Require ReferencePCExactNextPriority ReferencePCSequentialCandidate.
From NutProof Require IMCExceptionCTransferGuard IMCExceptionCTransferImmediate IMCExceptionReferenceJump.
Module IMCExceptionReferenceParity.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Import IMCExceptionReferenceJumpImmediate.IMCExceptionReferenceJumpImmediate.
Import IMCExceptionCTransferGuard.IMCExceptionCTransferGuard.
Local Notation valid_position := ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position.
Local Notation pc_nodes := ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.nodes.
Local Notation pc_fields := ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.fields.
Local Notation listed := ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in.
Import IMCExceptionCTransferImmediate.IMCExceptionCTransferImmediate.
Import IMCExceptionReferenceJump.IMCExceptionReferenceJump.
Definition even (w:bits) := extract 0 0 w=[::false].
Lemma keep_low w : even w -> even (low 64 w).
Proof. unfold even. by rewrite (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 0 0 64 w Logic.eq_refl). Qed.
(* The same 64-bit certificate covers both arms of every PC mux.
   Selects remain arbitrary except for the active root of each offset. *)
Definition arms:seq VarOrder.T := [::14718%num;20868%num;20869%num;21068%num;21069%num;26680%num;26681%num;26693%num;26734%num;26735%num;26747%num;26791%num;26792%num;26803%num;26804%num;26817%num;26818%num;26830%num;26831%num;32746%num;32747%num;32757%num;32761%num;32771%num;32772%num;32782%num;32786%num;32796%num;32797%num;32807%num;32811%num;32821%num;32822%num;32832%num;32836%num;32846%num;32847%num;32857%num;32861%num;32871%num;32872%num;32882%num;32886%num;32960%num;32961%num;33002%num;33084%num;33122%num].
Lemma arm_widths : check_type_targets arms (Fuint 64)
 (propagate_node_types pc_nodes (frontier_type_table pc_fields))=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts TE.vtyp Store.acc
 ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.nodes
 ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.fields.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).
Lemma arm_type k : k \in arms -> TE.vtyp k te=Fuint 64.
Proof.
 move=>Member. exact(ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types
   arms (Fuint 64) arm_widths view k (listed _ _ _ Member)).
Qed.
Lemma mux pos dst g a b :
 reference_type_position_statement pos=@Snode VarOrder.T dst
   (@Emux VarOrder.T (@Eref VarOrder.T g) (@Eref VarOrder.T a) (@Eref VarOrder.T b)) ->
 valid_position pos=true -> a \in arms -> b \in arms ->
 even (Store.acc b s) ->
 (is_zero(Store.acc g s)=false -> even (Store.acc a s)) ->
 even (Store.acc dst s).
Proof.
 move=>Node Valid Left Right Hold Write.
 case B:(is_zero(Store.acc g s)).
 - rewrite (inactive_mux view pos dst g a b 64 64 Node Valid (arm_type _ Left) (arm_type _ Right)
       Logic.eq_refl Logic.eq_refl B) fit_uint_low. exact(keep_low _ Hold).
 - rewrite (active_mux view pos dst g a b 64 Node Valid (arm_type _ Left) (arm_type _ Right) B) fit_uint_low.
   exact(keep_low _ (Write B)).
Qed.
Lemma register_26792:even(Store.acc 26792%num s).
Proof.
 have T:=proj1(equation view (307,101) 26799%num _ Logic.eq_refl Logic.eq_refl).
 change(TE.vtyp 26799%num te=Fuint 63)in T.
 have [_ W]:=node_legacy _ _ _ _ _ _ _ (equation view (307,102) 26792%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in W. cbn[LoFirrtl.type_of_fexpr]in W. rewrite T in W.
 change(Store.acc 26792%num s=LoCircuit.LoCircuit.fit(Fuint 64)([::false]++Store.acc 26799%num s))in W.
 rewrite W fit_uint_low. apply low_bit. by eexists.
Qed.
Lemma register_26804:even(Store.acc 26804%num s).
Proof.
 have T:=proj1(equation view (307,92) 26810%num _ Logic.eq_refl Logic.eq_refl).
 change(TE.vtyp 26810%num te=Fuint 63)in T.
 have [_ W]:=node_legacy _ _ _ _ _ _ _ (equation view (307,93) 26804%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in W. cbn[LoFirrtl.type_of_fexpr]in W. rewrite T in W.
 change(Store.acc 26804%num s=LoCircuit.LoCircuit.fit(Fuint 64)([::false]++Store.acc 26810%num s))in W.
 rewrite W fit_uint_low. apply low_bit. by eexists.
Qed.
Lemma register_33002:even(Store.acc 33002%num s).
Proof.
 have T:=proj1(equation view (250,115) 33010%num _ Logic.eq_refl Logic.eq_refl).
 change(TE.vtyp 33010%num te=Fuint 63)in T.
 have [_ W]:=node_legacy _ _ _ _ _ _ _ (equation view (250,116) 33002%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in W. cbn[LoFirrtl.type_of_fexpr]in W. rewrite T in W.
 change(Store.acc 33002%num s=LoCircuit.LoCircuit.fit(Fuint 64)([::false]++Store.acc 33010%num s))in W.
 rewrite W fit_uint_low. apply low_bit. by eexists.
Qed.
Lemma explicit :
 even (Store.acc 14718%num s) ->
 is_zero(Store.acc 20870%num s)=true ->
 is_zero(Store.acc 21070%num s)=true ->
 even (Store.acc 15239%num s).
Proof.
 move=>PC SRet MRet.
 have V32960:even(Store.acc 32960%num s).
 {
   apply (mux (250,75) 32960%num 33018%num 33084%num 14718%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl PC).
   move=>Active.
   apply (mux (250,37) 33084%num 33088%num 33122%num 14718%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl PC).
   move=>_.
   exact(target_even view 33127%num 33122%num
       (equation view (249,125) 33127%num _ Logic.eq_refl Logic.eq_refl)
       (equation view (249,126) 33122%num _ Logic.eq_refl Logic.eq_refl) PC
       (immediate_even view 33018%num Logic.eq_refl Active)). }
 have V32871:even(Store.acc 32871%num s).
 {
   apply (mux (251,68) 32871%num 32893%num 32961%num 32960%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32960).
   move=>Active.
   apply (mux (251,30) 32961%num 32968%num 33002%num 32960%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32960).
   move=>_.
   exact register_33002. }
 have V32846:even(Store.acc 32846%num s).
 {
   apply (mux (251,120) 32846%num 32868%num 32872%num 32871%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32871).
   move=>Active.
   apply (mux (251,114) 32872%num 32880%num 32882%num 32871%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32871).
   move=>_.
   apply (mux (251,110) 32882%num 32884%num 32886%num 32871%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32871).
   move=>_.
   exact(target_even view 32888%num 32886%num
       (equation view (251,105) 32888%num _ Logic.eq_refl Logic.eq_refl)
       (equation view (251,106) 32886%num _ Logic.eq_refl Logic.eq_refl) PC
       (immediate_even view 32868%num Logic.eq_refl Active)). }
 have V32821:even(Store.acc 32821%num s).
 {
   apply (mux (252,12) 32821%num 32843%num 32847%num 32846%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32846).
   move=>Active.
   apply (mux (252,6) 32847%num 32855%num 32857%num 32846%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32846).
   move=>_.
   apply (mux (252,2) 32857%num 32859%num 32861%num 32846%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32846).
   move=>_.
   exact(target_even view 32863%num 32861%num
       (equation view (251,125) 32863%num _ Logic.eq_refl Logic.eq_refl)
       (equation view (251,126) 32861%num _ Logic.eq_refl Logic.eq_refl) PC
       (immediate_even view 32843%num Logic.eq_refl Active)). }
 have V32796:even(Store.acc 32796%num s).
 {
   apply (mux (252,32) 32796%num 32818%num 32822%num 32821%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32821).
   move=>Active.
   apply (mux (252,26) 32822%num 32830%num 32832%num 32821%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32821).
   move=>_.
   apply (mux (252,22) 32832%num 32834%num 32836%num 32821%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32821).
   move=>_.
   exact(target_even view 32838%num 32836%num
       (equation view (252,17) 32838%num _ Logic.eq_refl Logic.eq_refl)
       (equation view (252,18) 32836%num _ Logic.eq_refl Logic.eq_refl) PC
       (immediate_even view 32818%num Logic.eq_refl Active)). }
 have V32771:even(Store.acc 32771%num s).
 {
   apply (mux (252,52) 32771%num 32793%num 32797%num 32796%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32796).
   move=>Active.
   apply (mux (252,46) 32797%num 32805%num 32807%num 32796%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32796).
   move=>_.
   apply (mux (252,42) 32807%num 32809%num 32811%num 32796%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32796).
   move=>_.
   exact(target_even view 32813%num 32811%num
       (equation view (252,37) 32813%num _ Logic.eq_refl Logic.eq_refl)
       (equation view (252,38) 32811%num _ Logic.eq_refl Logic.eq_refl) PC
       (immediate_even view 32793%num Logic.eq_refl Active)). }
 have V32746:even(Store.acc 32746%num s).
 {
   apply (mux (252,72) 32746%num 32768%num 32772%num 32771%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32771).
   move=>Active.
   apply (mux (252,66) 32772%num 32780%num 32782%num 32771%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32771).
   move=>_.
   apply (mux (252,62) 32782%num 32784%num 32786%num 32771%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32771).
   move=>_.
   exact(target_even view 32788%num 32786%num
       (equation view (252,57) 32788%num _ Logic.eq_refl Logic.eq_refl)
       (equation view (252,58) 32786%num _ Logic.eq_refl Logic.eq_refl) PC
       (immediate_even view 32768%num Logic.eq_refl Active)). }
 have V26830:even(Store.acc 26830%num s).
 {
   apply (mux (252,92) 26830%num 32743%num 32747%num 32746%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32746).
   move=>Active.
   apply (mux (252,86) 32747%num 32755%num 32757%num 32746%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32746).
   move=>_.
   apply (mux (252,82) 32757%num 32759%num 32761%num 32746%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V32746).
   move=>_.
   exact(target_even view 32763%num 32761%num
       (equation view (252,77) 32763%num _ Logic.eq_refl Logic.eq_refl)
       (equation view (252,78) 32761%num _ Logic.eq_refl Logic.eq_refl) PC
       (immediate_even view 32743%num Logic.eq_refl Active)). }
 have V26817:even(Store.acc 26817%num s).
 {
   apply (mux (307,73) 26817%num 26832%num 26831%num 26830%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V26830).
   move=>Active.
   exact(target_even view 26839%num 26831%num
       (equation view (307,67) 26839%num _ Logic.eq_refl Logic.eq_refl)
       (equation view (307,68) 26831%num _ Logic.eq_refl Logic.eq_refl) PC
       (compressed_even view CJ Active)). }
 have V26803:even(Store.acc 26803%num s).
 {
   apply (mux (307,87) 26803%num 26816%num 26818%num 26817%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V26817).
   by rewrite (ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.disabled_false view). }
 have V26791:even(Store.acc 26791%num s).
 {
   apply (mux (307,97) 26791%num 26805%num 26804%num 26803%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V26803).
   move=>Active.
   exact register_26804. }
 have V26734:even(Store.acc 26734%num s).
 {
   apply (mux (307,108) 26734%num 26790%num 26792%num 26791%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V26791).
   move=>Active.
   exact register_26792. }
 have V26680:even(Store.acc 26680%num s).
 {
   apply (mux (308,31) 26680%num 26736%num 26735%num 26734%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V26734).
   move=>Active.
   apply (mux (308,25) 26735%num 26748%num 26747%num 26734%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V26734).
   move=>_.
   exact(target_even view 26749%num 26747%num
       (equation view (308,22) 26749%num _ Logic.eq_refl Logic.eq_refl)
       (equation view (308,23) 26747%num _ Logic.eq_refl Logic.eq_refl) PC
       (compressed_even view CBEQZ Active)). }
 have V21068:even(Store.acc 21068%num s).
 {
   apply (mux (308,81) 21068%num 26682%num 26681%num 26680%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V26680).
   move=>Active.
   apply (mux (308,75) 26681%num 26694%num 26693%num 26680%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V26680).
   move=>_.
   exact(target_even view 26695%num 26693%num
       (equation view (308,72) 26695%num _ Logic.eq_refl Logic.eq_refl)
       (equation view (308,73) 26693%num _ Logic.eq_refl Logic.eq_refl) PC
       (compressed_even view CBNEZ Active)). }
 have V20868:even(Store.acc 20868%num s).
 {
   apply (mux (354,22) 20868%num 21070%num 21069%num 21068%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V21068).
   by rewrite MRet. }
 have V15239:even(Store.acc 15239%num s).
 {
   apply (mux (355,120) 15239%num 20870%num 20869%num 20868%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl V20868).
   by rewrite SRet. }
 exact V15239.
Qed.

Theorem ordinary_even :
 is_zero(Store.acc 8902%num s)=true ->
 is_zero(Store.acc 9772%num s)=false ->
 is_zero(Store.acc 14810%num s)=true ->
 even (Store.acc 14718%num s) ->
 is_zero(Store.acc 20870%num s)=true ->
 is_zero(Store.acc 21070%num s)=true ->
 even (Store.acc 9699%num (LoCircuit.LoCircuit.next_registers (view_state view))).
Proof.
 move=>Reset Valid Quiet PC SRet MRet.
 rewrite (ReferencePCExactNextPriority.ReferencePCExactNextPriority.actual_next_priority view)
    Reset Valid Quiet.
 case:(is_zero(Store.acc 15241%num s)).
 - exact(keep_low _ (explicit PC SRet MRet)).
 - rewrite (ReferencePCSequentialCandidate.ReferencePCSequentialCandidate.actual_sequential_candidate view).
   apply keep_low. apply low_bit. apply(even_sum _ _ PC).
   case:(is_zero(Store.acc 15244%num s));by eexists.
Qed.
End Actual.
Print Assumptions explicit.
Print Assumptions ordinary_even.
End IMCExceptionReferenceParity.
