From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceLUIGuardExclusion ReferenceLUIInstructionFields ReferenceUImmediateTypes ReferenceBitwiseImmediatePaths ReferenceBitwiseImmediateI ReferenceImmediateMuxSemantics DUTImmediatePayloadFormats.
Module ReferenceLUIImmediate.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type20 id:id \in ReferenceUImmediateTypes.ReferenceUImmediateTypes.targets20=true ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 20.
Proof. move=>M. exact(ReferenceUImmediateTypes.ReferenceUImmediateTypes.actual_type20 view id(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ M)). Qed.
Lemma type32 id:id \in ReferenceUImmediateTypes.ReferenceUImmediateTypes.targets32=true ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
Proof. move=>M. exact(ReferenceUImmediateTypes.ReferenceUImmediateTypes.actual_type32 view id(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ M)). Qed.
Lemma excluded_zero id:
 is_zero(Store.acc 33982%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 id \in ReferenceLUIGuardExclusion.ReferenceLUIGuardExclusion.targets=true ->id!=33982%num ->
 is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Active M D. rewrite(ReferenceLUIGuardExclusion.ReferenceLUIGuardExclusion.family_excludes view Active id(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ M)D). reflexivity.
Qed.
Lemma selected64:
 is_zero(Store.acc 33982%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 39352%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 39472%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have Z15269:=excluded_zero 15269%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,33)39352%num 15269%num 39354%num 39353%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39354%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39353%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z15269).
 have Z15276:=excluded_zero 15276%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,32)39353%num 15276%num 39356%num 39355%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39356%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39355%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z15276).
 have Z16207:=excluded_zero 16207%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,31)39355%num 16207%num 39358%num 39357%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39358%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39357%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z16207).
 have Z17133:=excluded_zero 17133%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,30)39357%num 17133%num 39360%num 39359%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39360%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39359%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z17133).
 have Z18066:=excluded_zero 18066%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,29)39359%num 18066%num 39362%num 39361%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39362%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39361%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z18066).
 have Z18992:=excluded_zero 18992%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,28)39361%num 18992%num 39364%num 39363%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39364%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39363%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z18992).
 have Z19917:=excluded_zero 19917%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,27)39363%num 19917%num 39366%num 39365%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39366%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39365%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z19917).
 have Z20856:=excluded_zero 20856%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,26)39365%num 20856%num 39368%num 39367%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39368%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39367%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z20856).
 have Z20863:=excluded_zero 20863%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,25)39367%num 20863%num 39370%num 39369%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39370%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39369%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z20863).
 have Z20870:=excluded_zero 20870%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,24)39369%num 20870%num 39372%num 39371%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39372%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39371%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z20870).
 have Z21070:=excluded_zero 21070%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,23)39371%num 21070%num 39374%num 39373%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39374%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39373%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z21070).
 have Z23817:=excluded_zero 23817%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,22)39373%num 23817%num 39376%num 39375%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39376%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39375%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z23817).
 have Z23905:=excluded_zero 23905%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,21)39375%num 23905%num 39378%num 39377%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39378%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39377%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z23905).
 have Z24204:=excluded_zero 24204%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,20)39377%num 24204%num 39380%num 39379%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39380%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39379%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z24204).
 have Z24549:=excluded_zero 24549%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,19)39379%num 24549%num 39382%num 39381%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39382%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39381%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z24549).
 have Z24778:=excluded_zero 24778%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,18)39381%num 24778%num 39384%num 39383%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39384%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39383%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z24778).
 have Z25830:=excluded_zero 25830%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,17)39383%num 25830%num 39386%num 39385%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39386%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39385%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z25830).
 have Z25944:=excluded_zero 25944%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,16)39385%num 25944%num 39388%num 39387%num 6 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type6 view 39388%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39387%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z25944).
 have Z26061:=excluded_zero 26061%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,15)39387%num 26061%num 39390%num 39389%num 6 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type6 view 39390%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39389%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26061).
 have Z26176:=excluded_zero 26176%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,14)39389%num 26176%num 39392%num 39391%num 6 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type6 view 39392%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39391%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26176).
 have Z26604:=excluded_zero 26604%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,13)39391%num 26604%num 39394%num 39393%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39394%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39393%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26604).
 have Z26682:=excluded_zero 26682%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,12)39393%num 26682%num 39396%num 39395%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39396%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39395%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26682).
 have Z26736:=excluded_zero 26736%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,11)39395%num 26736%num 39398%num 39397%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39398%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39397%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26736).
 have Z26816:=excluded_zero 26816%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,10)39397%num 26816%num 39400%num 39399%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39400%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39399%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26816).
 have Z26832:=excluded_zero 26832%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,9)39399%num 26832%num 39402%num 39401%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39402%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39401%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26832).
 have Z26844:=excluded_zero 26844%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,8)39401%num 26844%num 39404%num 39403%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39404%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39403%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z26844).
 have Z27167:=excluded_zero 27167%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,7)39403%num 27167%num 39406%num 39405%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39406%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39405%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z27167).
 have Z27562:=excluded_zero 27562%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,6)39405%num 27562%num 39408%num 39407%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39408%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39407%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z27562).
 have Z27790:=excluded_zero 27790%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,5)39407%num 27790%num 39410%num 39409%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39410%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39409%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z27790).
 have Z28098:=excluded_zero 28098%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,4)39409%num 28098%num 39412%num 39411%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39412%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39411%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z28098).
 have Z28347:=excluded_zero 28347%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,3)39411%num 28347%num 39414%num 39413%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39414%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39413%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z28347).
 have Z28704:=excluded_zero 28704%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,2)39413%num 28704%num 39416%num 39415%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39416%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39415%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z28704).
 have Z29719:=excluded_zero 29719%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,1)39415%num 29719%num 39418%num 39417%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39418%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39417%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z29719).
 have Z29801:=excluded_zero 29801%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(197,0)39417%num 29801%num 39420%num 39419%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39420%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39419%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z29801).
 have Z29881:=excluded_zero 29881%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,127)39419%num 29881%num 39422%num 39421%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39422%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39421%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z29881).
 have Z29962:=excluded_zero 29962%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,126)39421%num 29962%num 39424%num 39423%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39424%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39423%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z29962).
 have Z30039:=excluded_zero 30039%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,125)39423%num 30039%num 39426%num 39425%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39426%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39425%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30039).
 have Z30114:=excluded_zero 30114%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,124)39425%num 30114%num 39428%num 39427%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39428%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39427%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30114).
 have Z30189:=excluded_zero 30189%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,123)39427%num 30189%num 39430%num 39429%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39430%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39429%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30189).
 have Z30269:=excluded_zero 30269%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,122)39429%num 30269%num 39432%num 39431%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39432%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39431%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30269).
 have Z30276:=excluded_zero 30276%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,121)39431%num 30276%num 39434%num 39433%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39434%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39433%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30276).
 have Z30289:=excluded_zero 30289%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,120)39433%num 30289%num 39436%num 39435%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39436%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39435%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30289).
 have Z30298:=excluded_zero 30298%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,119)39435%num 30298%num 39438%num 39437%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39438%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39437%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30298).
 have Z30547:=excluded_zero 30547%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,118)39437%num 30547%num 39440%num 39439%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39440%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39439%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30547).
 have Z30795:=excluded_zero 30795%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,117)39439%num 30795%num 39442%num 39441%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39442%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39441%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30795).
 have Z31021:=excluded_zero 31021%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,116)39441%num 31021%num 39444%num 39443%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39444%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39443%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z31021).
 have Z31377:=excluded_zero 31377%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,115)39443%num 31377%num 39446%num 39445%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39446%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39445%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z31377).
 have Z31682:=excluded_zero 31682%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,114)39445%num 31682%num 39448%num 39447%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39448%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39447%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z31682).
 have Z32041:=excluded_zero 32041%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,113)39447%num 32041%num 39450%num 39449%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39450%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39449%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z32041).
 have Z32400:=excluded_zero 32400%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,112)39449%num 32400%num 39452%num 39451%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39452%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39451%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z32400).
 have Z32743:=excluded_zero 32743%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,111)39451%num 32743%num 39454%num 39453%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39454%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39453%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z32743).
 have Z32768:=excluded_zero 32768%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,110)39453%num 32768%num 39456%num 39455%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39456%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39455%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z32768).
 have Z32793:=excluded_zero 32793%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,109)39455%num 32793%num 39458%num 39457%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39458%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39457%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z32793).
 have Z32818:=excluded_zero 32818%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,108)39457%num 32818%num 39460%num 39459%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39460%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39459%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z32818).
 have Z32843:=excluded_zero 32843%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,107)39459%num 32843%num 39462%num 39461%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39462%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39461%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z32843).
 have Z32868:=excluded_zero 32868%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,106)39461%num 32868%num 39464%num 39463%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39464%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39463%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z32868).
 have Z32893:=excluded_zero 32893%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,105)39463%num 32893%num 39466%num 39465%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39466%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39465%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z32893).
 have Z33018:=excluded_zero 33018%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,104)39465%num 33018%num 39468%num 39467%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39468%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39467%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z33018).
 have Z33911:=excluded_zero 33911%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,103)39467%num 33911%num 39470%num 39469%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39470%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39469%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z33911).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(196,102)39469%num 33982%num 39472%num 39471%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39472%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39471%num Logic.eq_refl)Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Lemma selected20_last:
 is_zero(Store.acc 33982%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 39529%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 20)(Store.acc 39531%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have Eq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,43)39529%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 39529%num _ Eq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite(type20 39531%num Logic.eq_refl)maxnn ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite(type20 39531%num Logic.eq_refl)!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Active Nat.max_id subnn zext0 in Value. exact Value.
Qed.
Lemma upper20:
 is_zero(Store.acc 33982%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 39522%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 12(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[Valid[_ Instruction]]:=ReferenceLUIInstructionFields.ReferenceLUIInstructionFields.active_instruction view Active.
 have Off:=excluded_zero 33911%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(196,46)39522%num 39527%num 20 Logic.eq_refl Logic.eq_refl(type20 39527%num Logic.eq_refl))(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(196,45)39527%num 39528%num 20 Logic.eq_refl Logic.eq_refl(type20 39528%num Logic.eq_refl)Valid).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,44)39528%num 33911%num 39530%num 39529%num 20 20 Logic.eq_refl Logic.eq_refl(type20 39530%num Logic.eq_refl)(type20 39529%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Off)(selected20_last Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39531%num 14936%num 31 12(196,42)Logic.eq_refl Logic.eq_refl)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 12 _)Instruction(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 31 12 32 _ Logic.eq_refl). reflexivity.
Qed.
Lemma payload32:
 is_zero(Store.acc 33982%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 39518%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u_payload(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have Size:size(Store.acc 39522%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 20 by rewrite(upper20 Active)size_extract.
 have Eq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,52)39518%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39518%num(@Eref VarOrder.T 39522%num)(@Econst VarOrder.T(Fuint 12)(zeros 12))20 12 _ (zeros 12) Logic.eq_refl Logic.eq_refl(type20 39522%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Logic.eq_refl Size(size_zeros 12)Eq.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref(upper20 Active). reflexivity.
Qed.
Lemma payload_width:
 is_zero(Store.acc 33982%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->size(Store.acc 39518%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 32.
Proof. move=>A. rewrite(payload32 A)/DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u_payload size_cat size_nseq size_extract. reflexivity. Qed.
Lemma leaf_39472:
 is_zero(Store.acc 33982%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 39472%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 32(Store.acc 39518%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,55)39519%num _ Logic.eq_refl Logic.eq_refl.
 have[PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 39519%num 39520%num 32(nseq 32 true)(nseq 32 false)(size_nseq _ _)(size_nseq _ _)EqPad.
 have PadWidth:size(Store.acc 39519%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 32.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39520%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(196,56)39472%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39472%num(@Eref VarOrder.T 39519%num)(@Eref VarOrder.T 39518%num)32 32 _ _ Logic.eq_refl Logic.eq_refl PadType(type32 39518%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl PadWidth(payload_width Active)EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39520%num 39521%num 0 0(196,54)Logic.eq_refl Logic.eq_refl)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39521%num 39518%num 31 31(196,53)Logic.eq_refl Logic.eq_refl).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 32 _ (payload_width Active)).
Qed.
Theorem actual_immediate:
 is_zero(Store.acc 33982%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_u(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have[Valid _]:=ReferenceLUIInstructionFields.ReferenceLUIInstructionFields.active_instruction view Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(197,35)23896%num 39351%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39351%num Logic.eq_refl))(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(197,34)39351%num 39352%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39352%num Logic.eq_refl)Valid)(selected64 Active)(leaf_39472 Active)!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 have Width:size(sext 32(Store.acc 39518%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=64 by rewrite size_sext(payload_width Active).
 rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ Width)(payload32 Active). reflexivity.
Qed.
End Actual.
Print Assumptions actual_immediate.
End ReferenceLUIImmediate.
