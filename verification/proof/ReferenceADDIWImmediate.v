From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceADDIWGuardExclusion ReferenceADDIWInstructionFields ReferenceBitwiseImmediatePaths ReferenceBitwiseImmediateI ReferenceImmediateMuxSemantics.
Module ReferenceADDIWImmediate.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma excluded_zero id:
 is_zero(Store.acc 30189%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 id \in ReferenceADDIWGuardExclusion.ReferenceADDIWGuardExclusion.targets=true ->id!=30189%num ->
 is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Active Member Different.
 rewrite(ReferenceADDIWGuardExclusion.ReferenceADDIWGuardExclusion.family_excludes view Active id(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member)Different). reflexivity.
Qed.
Lemma selected_last position sink left width:
 reference_type_position_statement position=@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T 30189%num)(@Eref VarOrder.T left)(@Econst VarOrder.T(Fuint width)(zeros width))) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp left(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width ->
 is_zero(Store.acc 30189%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint width)(Store.acc left(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Same Valid LeftType Active.
 have Eq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Same Valid.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ sink _ Eq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LeftType maxnn ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LeftType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Active Nat.max_id subnn zext0 in Value. exact Value.
Qed.
Lemma selected64:
 is_zero(Store.acc 30189%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 39352%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 39430%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have Z15269:=excluded_zero 15269%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,33) 39352%num 15269%num 39354%num 39353%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39354%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39353%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z15269).
 have Z15276:=excluded_zero 15276%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,32) 39353%num 15276%num 39356%num 39355%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39356%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39355%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z15276).
 have Z16207:=excluded_zero 16207%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,31) 39355%num 16207%num 39358%num 39357%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39358%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39357%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z16207).
 have Z17133:=excluded_zero 17133%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,30) 39357%num 17133%num 39360%num 39359%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39360%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39359%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z17133).
 have Z18066:=excluded_zero 18066%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,29) 39359%num 18066%num 39362%num 39361%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39362%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39361%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z18066).
 have Z18992:=excluded_zero 18992%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,28) 39361%num 18992%num 39364%num 39363%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39364%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39363%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z18992).
 have Z19917:=excluded_zero 19917%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,27) 39363%num 19917%num 39366%num 39365%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39366%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39365%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z19917).
 have Z20856:=excluded_zero 20856%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,26) 39365%num 20856%num 39368%num 39367%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39368%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39367%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z20856).
 have Z20863:=excluded_zero 20863%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,25) 39367%num 20863%num 39370%num 39369%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39370%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39369%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z20863).
 have Z20870:=excluded_zero 20870%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,24) 39369%num 20870%num 39372%num 39371%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39372%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39371%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z20870).
 have Z21070:=excluded_zero 21070%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,23) 39371%num 21070%num 39374%num 39373%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39374%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39373%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z21070).
 have Z23817:=excluded_zero 23817%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,22) 39373%num 23817%num 39376%num 39375%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39376%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39375%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z23817).
 have Z23905:=excluded_zero 23905%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,21) 39375%num 23905%num 39378%num 39377%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39378%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39377%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z23905).
 have Z24204:=excluded_zero 24204%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,20) 39377%num 24204%num 39380%num 39379%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39380%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39379%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z24204).
 have Z24549:=excluded_zero 24549%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,19) 39379%num 24549%num 39382%num 39381%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39382%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39381%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z24549).
 have Z24778:=excluded_zero 24778%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,18) 39381%num 24778%num 39384%num 39383%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39384%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39383%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z24778).
 have Z25830:=excluded_zero 25830%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,17) 39383%num 25830%num 39386%num 39385%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39386%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39385%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z25830).
 have Z25944:=excluded_zero 25944%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,16) 39385%num 25944%num 39388%num 39387%num 6 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type6 view 39388%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39387%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z25944).
 have Z26061:=excluded_zero 26061%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,15) 39387%num 26061%num 39390%num 39389%num 6 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type6 view 39390%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39389%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26061).
 have Z26176:=excluded_zero 26176%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,14) 39389%num 26176%num 39392%num 39391%num 6 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type6 view 39392%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39391%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26176).
 have Z26604:=excluded_zero 26604%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,13) 39391%num 26604%num 39394%num 39393%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39394%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39393%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26604).
 have Z26682:=excluded_zero 26682%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,12) 39393%num 26682%num 39396%num 39395%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39396%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39395%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26682).
 have Z26736:=excluded_zero 26736%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,11) 39395%num 26736%num 39398%num 39397%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39398%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39397%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26736).
 have Z26816:=excluded_zero 26816%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,10) 39397%num 26816%num 39400%num 39399%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39400%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39399%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26816).
 have Z26832:=excluded_zero 26832%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,9) 39399%num 26832%num 39402%num 39401%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39402%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39401%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26832).
 have Z26844:=excluded_zero 26844%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,8) 39401%num 26844%num 39404%num 39403%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39404%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39403%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26844).
 have Z27167:=excluded_zero 27167%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,7) 39403%num 27167%num 39406%num 39405%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39406%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39405%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z27167).
 have Z27562:=excluded_zero 27562%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,6) 39405%num 27562%num 39408%num 39407%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39408%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39407%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z27562).
 have Z27790:=excluded_zero 27790%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,5) 39407%num 27790%num 39410%num 39409%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39410%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39409%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z27790).
 have Z28098:=excluded_zero 28098%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,4) 39409%num 28098%num 39412%num 39411%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39412%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39411%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z28098).
 have Z28347:=excluded_zero 28347%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,3) 39411%num 28347%num 39414%num 39413%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39414%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39413%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z28347).
 have Z28704:=excluded_zero 28704%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,2) 39413%num 28704%num 39416%num 39415%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39416%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39415%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z28704).
 have Z29719:=excluded_zero 29719%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,1) 39415%num 29719%num 39418%num 39417%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39418%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39417%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z29719).
 have Z29801:=excluded_zero 29801%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,0) 39417%num 29801%num 39420%num 39419%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39420%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39419%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z29801).
 have Z29881:=excluded_zero 29881%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,127) 39419%num 29881%num 39422%num 39421%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39422%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39421%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z29881).
 have Z29962:=excluded_zero 29962%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,126) 39421%num 29962%num 39424%num 39423%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39424%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39423%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z29962).
 have Z30039:=excluded_zero 30039%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,125) 39423%num 30039%num 39426%num 39425%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39426%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39425%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30039).
 have Z30114:=excluded_zero 30114%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,124) 39425%num 30114%num 39428%num 39427%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39428%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39427%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30114).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(196,123)39427%num 30189%num 39430%num 39429%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39430%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39429%num Logic.eq_refl)Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Lemma selected12:
 is_zero(Store.acc 30189%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 40074%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 12)(Store.acc 40114%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have Z15269:=excluded_zero 15269%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,60) 40074%num 15269%num 40076%num 40075%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40076%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40075%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z15269).
 have Z15276:=excluded_zero 15276%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,59) 40075%num 15276%num 40078%num 40077%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40078%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40077%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z15276).
 have Z16207:=excluded_zero 16207%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,58) 40077%num 16207%num 40080%num 40079%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40080%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40079%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z16207).
 have Z17133:=excluded_zero 17133%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,57) 40079%num 17133%num 40082%num 40081%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40082%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40081%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z17133).
 have Z18066:=excluded_zero 18066%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,56) 40081%num 18066%num 40084%num 40083%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40084%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40083%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z18066).
 have Z18992:=excluded_zero 18992%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,55) 40083%num 18992%num 40086%num 40085%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40086%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40085%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z18992).
 have Z19917:=excluded_zero 19917%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,54) 40085%num 19917%num 40088%num 40087%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40088%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40087%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z19917).
 have Z20856:=excluded_zero 20856%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,53) 40087%num 20856%num 40090%num 40089%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40090%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40089%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z20856).
 have Z20863:=excluded_zero 20863%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,52) 40089%num 20863%num 40092%num 40091%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40092%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40091%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z20863).
 have Z20870:=excluded_zero 20870%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,51) 40091%num 20870%num 40094%num 40093%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40094%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40093%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z20870).
 have Z21070:=excluded_zero 21070%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,50) 40093%num 21070%num 40096%num 40095%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40096%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40095%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z21070).
 have Z28347:=excluded_zero 28347%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,49) 40095%num 28347%num 40098%num 40097%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40098%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40097%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z28347).
 have Z28704:=excluded_zero 28704%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,48) 40097%num 28704%num 40100%num 40099%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40100%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40099%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z28704).
 have Z29719:=excluded_zero 29719%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,47) 40099%num 29719%num 40102%num 40101%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40102%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40101%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z29719).
 have Z29801:=excluded_zero 29801%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,46) 40101%num 29801%num 40104%num 40103%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40104%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40103%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z29801).
 have Z29881:=excluded_zero 29881%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,45) 40103%num 29881%num 40106%num 40105%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40106%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40105%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z29881).
 have Z29962:=excluded_zero 29962%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,44) 40105%num 29962%num 40108%num 40107%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40108%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40107%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z29962).
 have Z30039:=excluded_zero 30039%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,43) 40107%num 30039%num 40110%num 40109%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40110%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40109%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30039).
 have Z30114:=excluded_zero 30114%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,42) 40109%num 30114%num 40112%num 40111%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40112%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40111%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30114).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(191,41)40111%num 30189%num 40114%num 40113%num 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40114%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40113%num Logic.eq_refl)Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Lemma leaf_39430 : Store.acc 39430%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(Store.acc 39490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (194,91) 39715%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 39715%num 39716%num 52(nseq 52 true)(nseq 52 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 39715%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 52.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39716%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 39490%num (erefl true).
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (194,92) 39430%num _ (erefl _) (erefl true).
 have [_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39430%num (@Eref VarOrder.T 39715%num)(@Eref VarOrder.T 39490%num) 52 12 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth (ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.payload_width view) EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39716%num 39717%num 0 0 (194,90) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39717%num 39490%num 11 11 (194,89) (erefl _) (erefl true)).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12 _ (ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.payload_width view)).
Qed.
Theorem actual_immediate:
 is_zero(Store.acc 30189%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(extract 31 20(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=>Active Accept.
 have[Valid Instruction]:=ReferenceADDIWInstructionFields.ReferenceADDIWInstructionFields.active_instruction view Active Accept.
 have Payload:=selected12 Active. have Raw:=selected64 Active.
 have Alias:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(191,62)39490%num 40073%num 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40073%num Logic.eq_refl).
 have Gate:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(191,61)40073%num 40074%num 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40074%num Logic.eq_refl)Valid.
 rewrite Gate Payload ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40114%num 14936%num 31 20(191,4)Logic.eq_refl Logic.eq_refl)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 20 _)in Alias.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(197,35)23896%num 39351%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39351%num Logic.eq_refl))(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(197,34)39351%num 39352%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39352%num Logic.eq_refl)Valid)Raw leaf_39430 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.fit_extension _ (ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.payload_width view))Alias Instruction(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 31 20 32 _ Logic.eq_refl)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 20 _). reflexivity.
Qed.
End Actual.
End ReferenceADDIWImmediate.
