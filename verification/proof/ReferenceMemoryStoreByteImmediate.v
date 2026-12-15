From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers LoExpressionFacts LoTypedNodeWidth.
From NutProof Require ReferenceMemoryStoresImmediateTypes ReferenceBitwiseImmediateI ReferenceImmediateMuxSemantics ReferenceRFStandardSourceLeaves ImmediatePayloadNodeSemantics ImmediateExtensionSemantics.
From NutProof Require ReferenceMemoryStoreByteGuardExclusion ReferenceMemoryStoresImmediateNodes ReferenceBitwiseImmediatePaths DUTImmediatePayloadFormats.
Module ReferenceMemoryStoreByteImmediate.







Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=ActualRegisterLane.ActualRegisterLane.lane_store view.
Lemma excluded_zero id:
 is_zero(Store.acc 30795%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 id \in ReferenceMemoryStoreByteGuardExclusion.ReferenceMemoryStoreByteGuardExclusion.targets=true ->id!=30795%num ->
 is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Active Member Different.
 rewrite(ReferenceMemoryStoreByteGuardExclusion.ReferenceMemoryStoreByteGuardExclusion.family_excludes view Active id(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member)Different). reflexivity.
Qed.
Lemma selected64:
 is_zero(Store.acc 30795%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 39352%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 39442%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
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
 have Z30189:=excluded_zero 30189%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,123) 39427%num 30189%num 39430%num 39429%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39430%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39429%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30189).
 have Z30269:=excluded_zero 30269%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,122) 39429%num 30269%num 39432%num 39431%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39432%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39431%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30269).
 have Z30276:=excluded_zero 30276%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,121) 39431%num 30276%num 39434%num 39433%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39434%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39433%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30276).
 have Z30289:=excluded_zero 30289%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,120) 39433%num 30289%num 39436%num 39435%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39436%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39435%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30289).
 have Z30298:=excluded_zero 30298%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,119) 39435%num 30298%num 39438%num 39437%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39438%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39437%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30298).
 have Z30547:=excluded_zero 30547%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,118) 39437%num 30547%num 39440%num 39439%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39440%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39439%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30547).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(196,117)39439%num 30795%num 39442%num 39441%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39442%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39441%num Logic.eq_refl)Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Lemma high_field:is_zero(Store.acc 30795%num store)=false ->is_zero(Store.acc 9772%num store)=false ->Store.acc 39697%num store=extract 31 25(Store.acc 14936%num store).
Proof.
 move=>Active Valid.
 have Alias:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(194,33)39697%num 39759%num 7 Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node7 view 39759%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets7 List.In];tauto)).
 have Gate:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(194,32)39759%num 39760%num 7 Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node7 view 39760%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets7 List.In];tauto))Valid.
 rewrite Alias Gate.
 have Z28098:=excluded_zero 28098%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(194,31)39760%num 28098%num 39762%num 39761%num 7 7 Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node7 view 39762%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets7 List.In];tauto))(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node7 view 39761%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets7 List.In];tauto))Logic.eq_refl Logic.eq_refl Z28098).
 have Z30298:=excluded_zero 30298%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(194,30)39761%num 30298%num 39764%num 39763%num 7 7 Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node7 view 39764%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets7 List.In];tauto))(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node7 view 39763%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets7 List.In];tauto))Logic.eq_refl Logic.eq_refl Z30298).
 have Z30547:=excluded_zero 30547%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(194,29)39763%num 30547%num 39766%num 39765%num 7 7 Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node7 view 39766%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets7 List.In];tauto))(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node7 view 39765%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets7 List.In];tauto))Logic.eq_refl Logic.eq_refl Z30547).
 rewrite(ReferenceMemoryStoresImmediateNodes.ReferenceMemoryStoresImmediateNodes.active_constant_tail view(194,28)39765%num 30795%num 39767%num 7(zeros 7)Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node7 view 39767%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets7 List.In];tauto))Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39767%num 14936%num 31 25(194,27)Logic.eq_refl Logic.eq_refl).
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 25 _).
Qed.
Lemma low_field:is_zero(Store.acc 30795%num store)=false ->is_zero(Store.acc 9772%num store)=false ->Store.acc 39696%num store=extract 11 7(Store.acc 14936%num store).
Proof.
 move=>Active Valid.
 have Alias:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(194,51)39696%num 39746%num 5 Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node5 view 39746%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets5 List.In];tauto)).
 have Gate:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(194,50)39746%num 39747%num 5 Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node5 view 39747%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets5 List.In];tauto))Valid.
 rewrite Alias Gate.
 have Z28098:=excluded_zero 28098%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(194,49)39747%num 28098%num 39749%num 39748%num 5 5 Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node5 view 39749%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets5 List.In];tauto))(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node5 view 39748%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets5 List.In];tauto))Logic.eq_refl Logic.eq_refl Z28098).
 have Z30298:=excluded_zero 30298%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(194,48)39748%num 30298%num 39751%num 39750%num 5 5 Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node5 view 39751%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets5 List.In];tauto))(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node5 view 39750%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets5 List.In];tauto))Logic.eq_refl Logic.eq_refl Z30298).
 have Z30547:=excluded_zero 30547%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(194,47)39750%num 30547%num 39753%num 39752%num 5 5 Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node5 view 39753%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets5 List.In];tauto))(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node5 view 39752%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets5 List.In];tauto))Logic.eq_refl Logic.eq_refl Z30547).
 rewrite(ReferenceMemoryStoresImmediateNodes.ReferenceMemoryStoresImmediateNodes.active_constant_tail view(194,46)39752%num 30795%num 39754%num 5(zeros 5)Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node5 view 39754%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets5 List.In];tauto))Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39754%num 31017%num 11 7(194,45)Logic.eq_refl Logic.eq_refl)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 31017%num 31018%num 11 0(194,44)Logic.eq_refl Logic.eq_refl)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 31018%num 39755%num 14 0(194,43)Logic.eq_refl Logic.eq_refl)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39755%num 36464%num 19 0(188,62)Logic.eq_refl Logic.eq_refl)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36464%num 14936%num 24 0(188,61)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 _).
Qed.
Lemma payload_width:size(Store.acc 39692%num store) = 12.
Proof.
 have Eq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,115)39692%num _ Logic.eq_refl Logic.eq_refl.
 exact(typed_node_value_width choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 39692%num _ 12 Eq(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node12 view 39692%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets12 List.In];tauto))).
Qed.
Lemma payload:
 is_zero(Store.acc 30795%num store)=false ->is_zero(Store.acc 9772%num store)=false ->
 Store.acc 39692%num store=(extract 11 7(Store.acc 14936%num store))++(extract 31 25(Store.acc 14936%num store)).
Proof.
 move=>Active Valid.
 have High:=high_field Active Valid. have Low:=low_field Active Valid.
 have HW:size(Store.acc 39697%num store)=7 by rewrite High size_extract.
 have LW:size(Store.acc 39696%num store)=5 by rewrite Low size_extract.
 have Eq:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(194,115)39692%num _ Logic.eq_refl Logic.eq_refl.
 have[_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store 39692%num(@Eref VarOrder.T 39697%num)(@Eref VarOrder.T 39696%num)7 5 _ _ Logic.eq_refl Logic.eq_refl(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node7 view 39697%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets7 List.In];tauto))(NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node5 view 39696%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets5 List.In];tauto))Logic.eq_refl Logic.eq_refl HW LW Eq.
 by rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref High Low.
Qed.
Lemma leaf_39442 : Store.acc 39442%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(Store.acc 39692%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (194,118) 39693%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 39693%num 39694%num 52(nseq 52 true)(nseq 52 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 39693%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 52.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39694%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.node12 view 39692%num ltac:(cbn[NutProof.ReferenceMemoryStoresImmediateTypes.ReferenceMemoryStoresImmediateTypes.targets12 List.In];tauto).
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (194,119) 39442%num _ (erefl _) (erefl true).
 have [_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39442%num (@Eref VarOrder.T 39693%num)(@Eref VarOrder.T 39692%num) 52 12 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth (payload_width) EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39694%num 39695%num 0 0 (194,117) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39695%num 39692%num 11 11 (194,116) (erefl _) (erefl true)).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12 _ (payload_width)).
Qed.
Theorem actual_immediate:is_zero(Store.acc 30795%num store)=false ->is_zero(Store.acc 9772%num store)=false ->Store.acc 23896%num store=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s(Store.acc 14936%num store).
Proof.
 move=>Active Valid.
 have Alias:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(197,35)23896%num 39351%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39351%num Logic.eq_refl).
 have Gate:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(197,34)39351%num 39352%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39352%num Logic.eq_refl)Valid.
 rewrite Alias Gate(selected64 Active)leaf_39442 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.fit_extension _ payload_width)(payload Active Valid). reflexivity.
Qed.
End Actual.
Print Assumptions actual_immediate.
End ReferenceMemoryStoreByteImmediate.
