From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceMemoryLBGuardExclusion ReferenceBitwiseImmediatePaths ReferenceBitwiseImmediateI ReferenceImmediateMuxSemantics.
From NutProof Require MemoryOrdinaryLoadInstruction ReferenceMemoryValidBoolean ReferenceMemoryForwardValidMask DUTImmediatePayloadFormats.
Module ReferenceMemoryLBImmediate.

Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma excluded_zero id:
 is_zero(Store.acc 32400%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 id \in ReferenceMemoryLBGuardExclusion.ReferenceMemoryLBGuardExclusion.targets=true ->id!= 32400%num ->
 is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Active Member Different.
 rewrite(ReferenceMemoryLBGuardExclusion.ReferenceMemoryLBGuardExclusion.family_excludes view Active id(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member)Different). reflexivity.
Qed.
Lemma selected64:
 is_zero(Store.acc 32400%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 39352%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 39452%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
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
 have Z30795:=excluded_zero 30795%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,117) 39439%num 30795%num 39442%num 39441%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39442%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39441%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30795).
 have Z31021:=excluded_zero 31021%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,116) 39441%num 31021%num 39444%num 39443%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39444%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39443%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z31021).
 have Z31377:=excluded_zero 31377%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,115) 39443%num 31377%num 39446%num 39445%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39446%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39445%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z31377).
 have Z31682:=excluded_zero 31682%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,114) 39445%num 31682%num 39448%num 39447%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39448%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39447%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z31682).
 have Z32041:=excluded_zero 32041%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(196,113) 39447%num 32041%num 39450%num 39449%num 64 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39450%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39449%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z32041).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(196,112)39449%num 32400%num 39452%num 39451%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39452%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39451%num Logic.eq_refl)Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Lemma selected12:
 is_zero(Store.acc 32400%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 40074%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 12)(Store.acc 40130%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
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
 have Z30189:=excluded_zero 30189%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,41) 40111%num 30189%num 40114%num 40113%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40114%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40113%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30189).
 have Z30269:=excluded_zero 30269%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,40) 40113%num 30269%num 40116%num 40115%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40116%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40115%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30269).
 have Z30276:=excluded_zero 30276%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,39) 40115%num 30276%num 40118%num 40117%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40118%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40117%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30276).
 have Z30289:=excluded_zero 30289%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,38) 40117%num 30289%num 40120%num 40119%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40120%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40119%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z30289).
 have Z31021:=excluded_zero 31021%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,37) 40119%num 31021%num 40122%num 40121%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40122%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40121%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z31021).
 have Z31377:=excluded_zero 31377%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,36) 40121%num 31377%num 40124%num 40123%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40124%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40123%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z31377).
 have Z31682:=excluded_zero 31682%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,35) 40123%num 31682%num 40126%num 40125%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40126%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40125%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z31682).
 have Z32041:=excluded_zero 32041%num Active Logic.eq_refl Logic.eq_refl.
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view(191,34) 40125%num 32041%num 40128%num 40127%num 12 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40128%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40127%num Logic.eq_refl)Logic.eq_refl Logic.eq_refl Z32041).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view(191,33)40127%num 32400%num 40130%num 40129%num 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40130%num Logic.eq_refl)(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40129%num Logic.eq_refl)Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Lemma leaf_39452 : Store.acc 39452%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=sext 52(Store.acc 39490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have EqPad:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (195,10) 39677%num _ (erefl _) (erefl true).
 have [PadType Padding]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.literal_mux_node choices phase [::] _ _ 39677%num 39678%num 52(nseq 52 true)(nseq 52 false)(size_nseq _ _)(size_nseq _ _) EqPad.
 have PadWidth:size(Store.acc 39677%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 52.
 { rewrite Padding. destruct(~~is_zero(Store.acc 39678%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));apply size_nseq. }
 have PayloadType:=ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 39490%num (erefl true).
 have EqCat:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view (195,11) 39452%num _ (erefl _) (erefl true).
 have [_ Cat]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase [::] _ _ 39452%num (@Eref VarOrder.T 39677%num)(@Eref VarOrder.T 39490%num) 52 12 _ _ (erefl true)(erefl true) PadType PayloadType (erefl _)(erefl _) PadWidth (ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.payload_width view) EqCat.
 rewrite Cat !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Padding (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39678%num 39679%num 0 0 (195,9) (erefl _) (erefl true)) (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39679%num 39490%num 11 11 (195,8) (erefl _) (erefl true)).
 exact(ImmediateExtensionSemantics.ImmediateExtensionSemantics.primitive_extension_is_sext 12 _ (ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.payload_width view)).
Qed.
Theorem actual_lb_immediate:
 is_zero(Store.acc 32400%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active Valid.
 have Payload:=selected12 Active. have Raw:=selected64 Active.
 have Alias:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(191,62)39490%num 40073%num 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40073%num Logic.eq_refl).
 have Gate:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(191,61)40073%num 40074%num 12 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type12 view 40074%num Logic.eq_refl)Valid.
 rewrite Gate Payload !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40130%num 14936%num 31 20(191,12)Logic.eq_refl Logic.eq_refl)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 20 _)in Alias.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(197,35)23896%num 39351%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39351%num Logic.eq_refl))(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(197,34)39351%num 39352%num 64 Logic.eq_refl Logic.eq_refl(ReferenceBitwiseImmediatePaths.ReferenceBitwiseImmediatePaths.type64 view 39352%num Logic.eq_refl)Valid)Raw leaf_39452 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.fit_extension _ (ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.payload_width view))Alias.
 reflexivity.
Qed.
Definition lb_row:=nth ReferenceStoreByteValid.ReferenceStoreByteValid.byte_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors 8.
Lemma lb_member:List.In lb_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors.
Proof. do 8 right;left;reflexivity. Qed.
Lemma lb_mask:ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask lb_row=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.mask.
Proof. vm_compute;reflexivity. Qed.
Lemma lb_literal:ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal lb_row=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.literal 0.
Proof. vm_compute;reflexivity. Qed.
Theorem actual_pattern_lb_immediate:
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern 0(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Pattern Valid.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_valid_characterization view. rewrite Valid in Character.
 have /andP[Checker Selected]:=esym Character. move/negPf:Checker=>Checker.
 have Match:andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask lb_row)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal lb_row by rewrite lb_mask lb_literal.
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view lb_row lb_member Match.
 change(Store.acc 32400%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Class.
 have Active:is_zero(Store.acc 32400%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 exact(actual_lb_immediate Active Checker).
Qed.
End Actual.
Print Assumptions actual_lb_immediate.
Print Assumptions actual_pattern_lb_immediate.
End ReferenceMemoryLBImmediate.
