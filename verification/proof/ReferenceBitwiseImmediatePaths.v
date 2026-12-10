From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceBitwiseImmediateBindings ReferenceImmediateMuxSemantics ReferenceBitwiseGuardExclusion ReferenceRFStandardSourceLeaves.
Module ReferenceBitwiseImmediatePaths.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type64 id : id \in ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.targets64=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. intro Member. apply(ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.actual_type64 view id). exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member). Qed.
Lemma type12 id : id \in ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.targets12=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 12.
Proof. intro Member. apply(ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.actual_type12 view id). exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member). Qed.
Lemma type6 id : id \in ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.targets6=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6.
Proof. intro Member. apply(ReferenceBitwiseImmediateBindings.ReferenceBitwiseImmediateBindings.actual_type6 view id). exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member). Qed.
Lemma excluded_zero f id : ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.ordinary f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 id \in ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets=true ->
 id != ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f ->
 is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Ordinary Active Member Different.
 have Zero:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.family_excludes f view Ordinary Active id (ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member) Different.
 by rewrite Zero.
Qed.
Lemma selected64_F3 :
 is_zero(Store.acc 34278%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 39352%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 39480%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intro Active.
 have Z15269:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 15269%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,33) 39352%num 15269%num 39354%num 39353%num 64 64 (erefl _) (erefl true) (type64 39354%num (erefl true)) (type64 39353%num (erefl true)) (erefl _) (erefl _) Z15269).
 have Z15276:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 15276%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,32) 39353%num 15276%num 39356%num 39355%num 64 64 (erefl _) (erefl true) (type64 39356%num (erefl true)) (type64 39355%num (erefl true)) (erefl _) (erefl _) Z15276).
 have Z16207:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 16207%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,31) 39355%num 16207%num 39358%num 39357%num 64 64 (erefl _) (erefl true) (type64 39358%num (erefl true)) (type64 39357%num (erefl true)) (erefl _) (erefl _) Z16207).
 have Z17133:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 17133%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,30) 39357%num 17133%num 39360%num 39359%num 64 64 (erefl _) (erefl true) (type64 39360%num (erefl true)) (type64 39359%num (erefl true)) (erefl _) (erefl _) Z17133).
 have Z18066:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 18066%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,29) 39359%num 18066%num 39362%num 39361%num 64 64 (erefl _) (erefl true) (type64 39362%num (erefl true)) (type64 39361%num (erefl true)) (erefl _) (erefl _) Z18066).
 have Z18992:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 18992%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,28) 39361%num 18992%num 39364%num 39363%num 64 64 (erefl _) (erefl true) (type64 39364%num (erefl true)) (type64 39363%num (erefl true)) (erefl _) (erefl _) Z18992).
 have Z19917:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 19917%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,27) 39363%num 19917%num 39366%num 39365%num 64 64 (erefl _) (erefl true) (type64 39366%num (erefl true)) (type64 39365%num (erefl true)) (erefl _) (erefl _) Z19917).
 have Z20856:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 20856%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,26) 39365%num 20856%num 39368%num 39367%num 64 64 (erefl _) (erefl true) (type64 39368%num (erefl true)) (type64 39367%num (erefl true)) (erefl _) (erefl _) Z20856).
 have Z20863:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 20863%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,25) 39367%num 20863%num 39370%num 39369%num 64 64 (erefl _) (erefl true) (type64 39370%num (erefl true)) (type64 39369%num (erefl true)) (erefl _) (erefl _) Z20863).
 have Z20870:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 20870%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,24) 39369%num 20870%num 39372%num 39371%num 64 64 (erefl _) (erefl true) (type64 39372%num (erefl true)) (type64 39371%num (erefl true)) (erefl _) (erefl _) Z20870).
 have Z21070:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 21070%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,23) 39371%num 21070%num 39374%num 39373%num 64 64 (erefl _) (erefl true) (type64 39374%num (erefl true)) (type64 39373%num (erefl true)) (erefl _) (erefl _) Z21070).
 have Z23817:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 23817%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,22) 39373%num 23817%num 39376%num 39375%num 64 64 (erefl _) (erefl true) (type64 39376%num (erefl true)) (type64 39375%num (erefl true)) (erefl _) (erefl _) Z23817).
 have Z23905:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 23905%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,21) 39375%num 23905%num 39378%num 39377%num 64 64 (erefl _) (erefl true) (type64 39378%num (erefl true)) (type64 39377%num (erefl true)) (erefl _) (erefl _) Z23905).
 have Z24204:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 24204%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,20) 39377%num 24204%num 39380%num 39379%num 64 64 (erefl _) (erefl true) (type64 39380%num (erefl true)) (type64 39379%num (erefl true)) (erefl _) (erefl _) Z24204).
 have Z24549:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 24549%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,19) 39379%num 24549%num 39382%num 39381%num 64 64 (erefl _) (erefl true) (type64 39382%num (erefl true)) (type64 39381%num (erefl true)) (erefl _) (erefl _) Z24549).
 have Z24778:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 24778%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,18) 39381%num 24778%num 39384%num 39383%num 64 64 (erefl _) (erefl true) (type64 39384%num (erefl true)) (type64 39383%num (erefl true)) (erefl _) (erefl _) Z24778).
 have Z25830:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 25830%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,17) 39383%num 25830%num 39386%num 39385%num 64 64 (erefl _) (erefl true) (type64 39386%num (erefl true)) (type64 39385%num (erefl true)) (erefl _) (erefl _) Z25830).
 have Z25944:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 25944%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,16) 39385%num 25944%num 39388%num 39387%num 6 64 (erefl _) (erefl true) (type6 39388%num (erefl true)) (type64 39387%num (erefl true)) (erefl _) (erefl _) Z25944).
 have Z26061:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 26061%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,15) 39387%num 26061%num 39390%num 39389%num 6 64 (erefl _) (erefl true) (type6 39390%num (erefl true)) (type64 39389%num (erefl true)) (erefl _) (erefl _) Z26061).
 have Z26176:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 26176%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,14) 39389%num 26176%num 39392%num 39391%num 6 64 (erefl _) (erefl true) (type6 39392%num (erefl true)) (type64 39391%num (erefl true)) (erefl _) (erefl _) Z26176).
 have Z26604:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 26604%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,13) 39391%num 26604%num 39394%num 39393%num 64 64 (erefl _) (erefl true) (type64 39394%num (erefl true)) (type64 39393%num (erefl true)) (erefl _) (erefl _) Z26604).
 have Z26682:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 26682%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,12) 39393%num 26682%num 39396%num 39395%num 64 64 (erefl _) (erefl true) (type64 39396%num (erefl true)) (type64 39395%num (erefl true)) (erefl _) (erefl _) Z26682).
 have Z26736:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 26736%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,11) 39395%num 26736%num 39398%num 39397%num 64 64 (erefl _) (erefl true) (type64 39398%num (erefl true)) (type64 39397%num (erefl true)) (erefl _) (erefl _) Z26736).
 have Z26816:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 26816%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,10) 39397%num 26816%num 39400%num 39399%num 64 64 (erefl _) (erefl true) (type64 39400%num (erefl true)) (type64 39399%num (erefl true)) (erefl _) (erefl _) Z26816).
 have Z26832:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 26832%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,9) 39399%num 26832%num 39402%num 39401%num 64 64 (erefl _) (erefl true) (type64 39402%num (erefl true)) (type64 39401%num (erefl true)) (erefl _) (erefl _) Z26832).
 have Z26844:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 26844%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,8) 39401%num 26844%num 39404%num 39403%num 64 64 (erefl _) (erefl true) (type64 39404%num (erefl true)) (type64 39403%num (erefl true)) (erefl _) (erefl _) Z26844).
 have Z27167:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 27167%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,7) 39403%num 27167%num 39406%num 39405%num 64 64 (erefl _) (erefl true) (type64 39406%num (erefl true)) (type64 39405%num (erefl true)) (erefl _) (erefl _) Z27167).
 have Z27562:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 27562%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,6) 39405%num 27562%num 39408%num 39407%num 64 64 (erefl _) (erefl true) (type64 39408%num (erefl true)) (type64 39407%num (erefl true)) (erefl _) (erefl _) Z27562).
 have Z27790:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 27790%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,5) 39407%num 27790%num 39410%num 39409%num 64 64 (erefl _) (erefl true) (type64 39410%num (erefl true)) (type64 39409%num (erefl true)) (erefl _) (erefl _) Z27790).
 have Z28098:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 28098%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,4) 39409%num 28098%num 39412%num 39411%num 64 64 (erefl _) (erefl true) (type64 39412%num (erefl true)) (type64 39411%num (erefl true)) (erefl _) (erefl _) Z28098).
 have Z28347:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 28347%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,3) 39411%num 28347%num 39414%num 39413%num 64 64 (erefl _) (erefl true) (type64 39414%num (erefl true)) (type64 39413%num (erefl true)) (erefl _) (erefl _) Z28347).
 have Z28704:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 28704%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,2) 39413%num 28704%num 39416%num 39415%num 64 64 (erefl _) (erefl true) (type64 39416%num (erefl true)) (type64 39415%num (erefl true)) (erefl _) (erefl _) Z28704).
 have Z29719:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 29719%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,1) 39415%num 29719%num 39418%num 39417%num 64 64 (erefl _) (erefl true) (type64 39418%num (erefl true)) (type64 39417%num (erefl true)) (erefl _) (erefl _) Z29719).
 have Z29801:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 29801%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,0) 39417%num 29801%num 39420%num 39419%num 64 64 (erefl _) (erefl true) (type64 39420%num (erefl true)) (type64 39419%num (erefl true)) (erefl _) (erefl _) Z29801).
 have Z29881:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 29881%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,127) 39419%num 29881%num 39422%num 39421%num 64 64 (erefl _) (erefl true) (type64 39422%num (erefl true)) (type64 39421%num (erefl true)) (erefl _) (erefl _) Z29881).
 have Z29962:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 29962%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,126) 39421%num 29962%num 39424%num 39423%num 64 64 (erefl _) (erefl true) (type64 39424%num (erefl true)) (type64 39423%num (erefl true)) (erefl _) (erefl _) Z29962).
 have Z30039:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 30039%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,125) 39423%num 30039%num 39426%num 39425%num 64 64 (erefl _) (erefl true) (type64 39426%num (erefl true)) (type64 39425%num (erefl true)) (erefl _) (erefl _) Z30039).
 have Z30114:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 30114%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,124) 39425%num 30114%num 39428%num 39427%num 64 64 (erefl _) (erefl true) (type64 39428%num (erefl true)) (type64 39427%num (erefl true)) (erefl _) (erefl _) Z30114).
 have Z30189:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 30189%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,123) 39427%num 30189%num 39430%num 39429%num 64 64 (erefl _) (erefl true) (type64 39430%num (erefl true)) (type64 39429%num (erefl true)) (erefl _) (erefl _) Z30189).
 have Z30269:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 30269%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,122) 39429%num 30269%num 39432%num 39431%num 64 64 (erefl _) (erefl true) (type64 39432%num (erefl true)) (type64 39431%num (erefl true)) (erefl _) (erefl _) Z30269).
 have Z30276:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 30276%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,121) 39431%num 30276%num 39434%num 39433%num 64 64 (erefl _) (erefl true) (type64 39434%num (erefl true)) (type64 39433%num (erefl true)) (erefl _) (erefl _) Z30276).
 have Z30289:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 30289%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,120) 39433%num 30289%num 39436%num 39435%num 64 64 (erefl _) (erefl true) (type64 39436%num (erefl true)) (type64 39435%num (erefl true)) (erefl _) (erefl _) Z30289).
 have Z30298:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 30298%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,119) 39435%num 30298%num 39438%num 39437%num 64 64 (erefl _) (erefl true) (type64 39438%num (erefl true)) (type64 39437%num (erefl true)) (erefl _) (erefl _) Z30298).
 have Z30547:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 30547%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,118) 39437%num 30547%num 39440%num 39439%num 64 64 (erefl _) (erefl true) (type64 39440%num (erefl true)) (type64 39439%num (erefl true)) (erefl _) (erefl _) Z30547).
 have Z30795:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 30795%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,117) 39439%num 30795%num 39442%num 39441%num 64 64 (erefl _) (erefl true) (type64 39442%num (erefl true)) (type64 39441%num (erefl true)) (erefl _) (erefl _) Z30795).
 have Z31021:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 31021%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,116) 39441%num 31021%num 39444%num 39443%num 64 64 (erefl _) (erefl true) (type64 39444%num (erefl true)) (type64 39443%num (erefl true)) (erefl _) (erefl _) Z31021).
 have Z31377:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 31377%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,115) 39443%num 31377%num 39446%num 39445%num 64 64 (erefl _) (erefl true) (type64 39446%num (erefl true)) (type64 39445%num (erefl true)) (erefl _) (erefl _) Z31377).
 have Z31682:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 31682%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,114) 39445%num 31682%num 39448%num 39447%num 64 64 (erefl _) (erefl true) (type64 39448%num (erefl true)) (type64 39447%num (erefl true)) (erefl _) (erefl _) Z31682).
 have Z32041:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 32041%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,113) 39447%num 32041%num 39450%num 39449%num 64 64 (erefl _) (erefl true) (type64 39450%num (erefl true)) (type64 39449%num (erefl true)) (erefl _) (erefl _) Z32041).
 have Z32400:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 32400%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,112) 39449%num 32400%num 39452%num 39451%num 64 64 (erefl _) (erefl true) (type64 39452%num (erefl true)) (type64 39451%num (erefl true)) (erefl _) (erefl _) Z32400).
 have Z32743:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 32743%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,111) 39451%num 32743%num 39454%num 39453%num 64 64 (erefl _) (erefl true) (type64 39454%num (erefl true)) (type64 39453%num (erefl true)) (erefl _) (erefl _) Z32743).
 have Z32768:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 32768%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,110) 39453%num 32768%num 39456%num 39455%num 64 64 (erefl _) (erefl true) (type64 39456%num (erefl true)) (type64 39455%num (erefl true)) (erefl _) (erefl _) Z32768).
 have Z32793:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 32793%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,109) 39455%num 32793%num 39458%num 39457%num 64 64 (erefl _) (erefl true) (type64 39458%num (erefl true)) (type64 39457%num (erefl true)) (erefl _) (erefl _) Z32793).
 have Z32818:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 32818%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,108) 39457%num 32818%num 39460%num 39459%num 64 64 (erefl _) (erefl true) (type64 39460%num (erefl true)) (type64 39459%num (erefl true)) (erefl _) (erefl _) Z32818).
 have Z32843:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 32843%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,107) 39459%num 32843%num 39462%num 39461%num 64 64 (erefl _) (erefl true) (type64 39462%num (erefl true)) (type64 39461%num (erefl true)) (erefl _) (erefl _) Z32843).
 have Z32868:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 32868%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,106) 39461%num 32868%num 39464%num 39463%num 64 64 (erefl _) (erefl true) (type64 39464%num (erefl true)) (type64 39463%num (erefl true)) (erefl _) (erefl _) Z32868).
 have Z32893:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 32893%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,105) 39463%num 32893%num 39466%num 39465%num 64 64 (erefl _) (erefl true) (type64 39466%num (erefl true)) (type64 39465%num (erefl true)) (erefl _) (erefl _) Z32893).
 have Z33018:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 33018%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,104) 39465%num 33018%num 39468%num 39467%num 64 64 (erefl _) (erefl true) (type64 39468%num (erefl true)) (type64 39467%num (erefl true)) (erefl _) (erefl _) Z33018).
 have Z33911:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 33911%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,103) 39467%num 33911%num 39470%num 39469%num 64 64 (erefl _) (erefl true) (type64 39470%num (erefl true)) (type64 39469%num (erefl true)) (erefl _) (erefl _) Z33911).
 have Z33982:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 33982%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,102) 39469%num 33982%num 39472%num 39471%num 64 64 (erefl _) (erefl true) (type64 39472%num (erefl true)) (type64 39471%num (erefl true)) (erefl _) (erefl _) Z33982).
 have Z34051:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 34051%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,101) 39471%num 34051%num 39474%num 39473%num 64 64 (erefl _) (erefl true) (type64 39474%num (erefl true)) (type64 39473%num (erefl true)) (erefl _) (erefl _) Z34051).
 have Z34128:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 34128%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,100) 39473%num 34128%num 39476%num 39475%num 64 64 (erefl _) (erefl true) (type64 39476%num (erefl true)) (type64 39475%num (erefl true)) (erefl _) (erefl _) Z34128).
 have Z34203:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 34203%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,99) 39475%num 34203%num 39478%num 39477%num 64 64 (erefl _) (erefl true) (type64 39478%num (erefl true)) (type64 39477%num (erefl true)) (erefl _) (erefl _) Z34203).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (196,98) 39477%num 34278%num 39480%num 39479%num 64 (erefl _) (erefl true) (type64 39480%num (erefl true)) (type64 39479%num (erefl true)) Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 reflexivity.
Qed.
Lemma selected64_F4 :
 is_zero(Store.acc 34352%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 39352%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 39482%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intro Active.
 have Z15269:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 15269%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,33) 39352%num 15269%num 39354%num 39353%num 64 64 (erefl _) (erefl true) (type64 39354%num (erefl true)) (type64 39353%num (erefl true)) (erefl _) (erefl _) Z15269).
 have Z15276:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 15276%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,32) 39353%num 15276%num 39356%num 39355%num 64 64 (erefl _) (erefl true) (type64 39356%num (erefl true)) (type64 39355%num (erefl true)) (erefl _) (erefl _) Z15276).
 have Z16207:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 16207%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,31) 39355%num 16207%num 39358%num 39357%num 64 64 (erefl _) (erefl true) (type64 39358%num (erefl true)) (type64 39357%num (erefl true)) (erefl _) (erefl _) Z16207).
 have Z17133:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 17133%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,30) 39357%num 17133%num 39360%num 39359%num 64 64 (erefl _) (erefl true) (type64 39360%num (erefl true)) (type64 39359%num (erefl true)) (erefl _) (erefl _) Z17133).
 have Z18066:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 18066%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,29) 39359%num 18066%num 39362%num 39361%num 64 64 (erefl _) (erefl true) (type64 39362%num (erefl true)) (type64 39361%num (erefl true)) (erefl _) (erefl _) Z18066).
 have Z18992:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 18992%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,28) 39361%num 18992%num 39364%num 39363%num 64 64 (erefl _) (erefl true) (type64 39364%num (erefl true)) (type64 39363%num (erefl true)) (erefl _) (erefl _) Z18992).
 have Z19917:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 19917%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,27) 39363%num 19917%num 39366%num 39365%num 64 64 (erefl _) (erefl true) (type64 39366%num (erefl true)) (type64 39365%num (erefl true)) (erefl _) (erefl _) Z19917).
 have Z20856:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 20856%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,26) 39365%num 20856%num 39368%num 39367%num 64 64 (erefl _) (erefl true) (type64 39368%num (erefl true)) (type64 39367%num (erefl true)) (erefl _) (erefl _) Z20856).
 have Z20863:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 20863%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,25) 39367%num 20863%num 39370%num 39369%num 64 64 (erefl _) (erefl true) (type64 39370%num (erefl true)) (type64 39369%num (erefl true)) (erefl _) (erefl _) Z20863).
 have Z20870:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 20870%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,24) 39369%num 20870%num 39372%num 39371%num 64 64 (erefl _) (erefl true) (type64 39372%num (erefl true)) (type64 39371%num (erefl true)) (erefl _) (erefl _) Z20870).
 have Z21070:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 21070%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,23) 39371%num 21070%num 39374%num 39373%num 64 64 (erefl _) (erefl true) (type64 39374%num (erefl true)) (type64 39373%num (erefl true)) (erefl _) (erefl _) Z21070).
 have Z23817:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 23817%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,22) 39373%num 23817%num 39376%num 39375%num 64 64 (erefl _) (erefl true) (type64 39376%num (erefl true)) (type64 39375%num (erefl true)) (erefl _) (erefl _) Z23817).
 have Z23905:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 23905%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,21) 39375%num 23905%num 39378%num 39377%num 64 64 (erefl _) (erefl true) (type64 39378%num (erefl true)) (type64 39377%num (erefl true)) (erefl _) (erefl _) Z23905).
 have Z24204:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 24204%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,20) 39377%num 24204%num 39380%num 39379%num 64 64 (erefl _) (erefl true) (type64 39380%num (erefl true)) (type64 39379%num (erefl true)) (erefl _) (erefl _) Z24204).
 have Z24549:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 24549%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,19) 39379%num 24549%num 39382%num 39381%num 64 64 (erefl _) (erefl true) (type64 39382%num (erefl true)) (type64 39381%num (erefl true)) (erefl _) (erefl _) Z24549).
 have Z24778:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 24778%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,18) 39381%num 24778%num 39384%num 39383%num 64 64 (erefl _) (erefl true) (type64 39384%num (erefl true)) (type64 39383%num (erefl true)) (erefl _) (erefl _) Z24778).
 have Z25830:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 25830%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,17) 39383%num 25830%num 39386%num 39385%num 64 64 (erefl _) (erefl true) (type64 39386%num (erefl true)) (type64 39385%num (erefl true)) (erefl _) (erefl _) Z25830).
 have Z25944:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 25944%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,16) 39385%num 25944%num 39388%num 39387%num 6 64 (erefl _) (erefl true) (type6 39388%num (erefl true)) (type64 39387%num (erefl true)) (erefl _) (erefl _) Z25944).
 have Z26061:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 26061%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,15) 39387%num 26061%num 39390%num 39389%num 6 64 (erefl _) (erefl true) (type6 39390%num (erefl true)) (type64 39389%num (erefl true)) (erefl _) (erefl _) Z26061).
 have Z26176:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 26176%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,14) 39389%num 26176%num 39392%num 39391%num 6 64 (erefl _) (erefl true) (type6 39392%num (erefl true)) (type64 39391%num (erefl true)) (erefl _) (erefl _) Z26176).
 have Z26604:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 26604%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,13) 39391%num 26604%num 39394%num 39393%num 64 64 (erefl _) (erefl true) (type64 39394%num (erefl true)) (type64 39393%num (erefl true)) (erefl _) (erefl _) Z26604).
 have Z26682:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 26682%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,12) 39393%num 26682%num 39396%num 39395%num 64 64 (erefl _) (erefl true) (type64 39396%num (erefl true)) (type64 39395%num (erefl true)) (erefl _) (erefl _) Z26682).
 have Z26736:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 26736%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,11) 39395%num 26736%num 39398%num 39397%num 64 64 (erefl _) (erefl true) (type64 39398%num (erefl true)) (type64 39397%num (erefl true)) (erefl _) (erefl _) Z26736).
 have Z26816:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 26816%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,10) 39397%num 26816%num 39400%num 39399%num 64 64 (erefl _) (erefl true) (type64 39400%num (erefl true)) (type64 39399%num (erefl true)) (erefl _) (erefl _) Z26816).
 have Z26832:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 26832%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,9) 39399%num 26832%num 39402%num 39401%num 64 64 (erefl _) (erefl true) (type64 39402%num (erefl true)) (type64 39401%num (erefl true)) (erefl _) (erefl _) Z26832).
 have Z26844:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 26844%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,8) 39401%num 26844%num 39404%num 39403%num 64 64 (erefl _) (erefl true) (type64 39404%num (erefl true)) (type64 39403%num (erefl true)) (erefl _) (erefl _) Z26844).
 have Z27167:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 27167%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,7) 39403%num 27167%num 39406%num 39405%num 64 64 (erefl _) (erefl true) (type64 39406%num (erefl true)) (type64 39405%num (erefl true)) (erefl _) (erefl _) Z27167).
 have Z27562:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 27562%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,6) 39405%num 27562%num 39408%num 39407%num 64 64 (erefl _) (erefl true) (type64 39408%num (erefl true)) (type64 39407%num (erefl true)) (erefl _) (erefl _) Z27562).
 have Z27790:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 27790%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,5) 39407%num 27790%num 39410%num 39409%num 64 64 (erefl _) (erefl true) (type64 39410%num (erefl true)) (type64 39409%num (erefl true)) (erefl _) (erefl _) Z27790).
 have Z28098:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 28098%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,4) 39409%num 28098%num 39412%num 39411%num 64 64 (erefl _) (erefl true) (type64 39412%num (erefl true)) (type64 39411%num (erefl true)) (erefl _) (erefl _) Z28098).
 have Z28347:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 28347%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,3) 39411%num 28347%num 39414%num 39413%num 64 64 (erefl _) (erefl true) (type64 39414%num (erefl true)) (type64 39413%num (erefl true)) (erefl _) (erefl _) Z28347).
 have Z28704:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 28704%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,2) 39413%num 28704%num 39416%num 39415%num 64 64 (erefl _) (erefl true) (type64 39416%num (erefl true)) (type64 39415%num (erefl true)) (erefl _) (erefl _) Z28704).
 have Z29719:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 29719%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,1) 39415%num 29719%num 39418%num 39417%num 64 64 (erefl _) (erefl true) (type64 39418%num (erefl true)) (type64 39417%num (erefl true)) (erefl _) (erefl _) Z29719).
 have Z29801:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 29801%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,0) 39417%num 29801%num 39420%num 39419%num 64 64 (erefl _) (erefl true) (type64 39420%num (erefl true)) (type64 39419%num (erefl true)) (erefl _) (erefl _) Z29801).
 have Z29881:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 29881%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,127) 39419%num 29881%num 39422%num 39421%num 64 64 (erefl _) (erefl true) (type64 39422%num (erefl true)) (type64 39421%num (erefl true)) (erefl _) (erefl _) Z29881).
 have Z29962:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 29962%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,126) 39421%num 29962%num 39424%num 39423%num 64 64 (erefl _) (erefl true) (type64 39424%num (erefl true)) (type64 39423%num (erefl true)) (erefl _) (erefl _) Z29962).
 have Z30039:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 30039%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,125) 39423%num 30039%num 39426%num 39425%num 64 64 (erefl _) (erefl true) (type64 39426%num (erefl true)) (type64 39425%num (erefl true)) (erefl _) (erefl _) Z30039).
 have Z30114:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 30114%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,124) 39425%num 30114%num 39428%num 39427%num 64 64 (erefl _) (erefl true) (type64 39428%num (erefl true)) (type64 39427%num (erefl true)) (erefl _) (erefl _) Z30114).
 have Z30189:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 30189%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,123) 39427%num 30189%num 39430%num 39429%num 64 64 (erefl _) (erefl true) (type64 39430%num (erefl true)) (type64 39429%num (erefl true)) (erefl _) (erefl _) Z30189).
 have Z30269:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 30269%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,122) 39429%num 30269%num 39432%num 39431%num 64 64 (erefl _) (erefl true) (type64 39432%num (erefl true)) (type64 39431%num (erefl true)) (erefl _) (erefl _) Z30269).
 have Z30276:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 30276%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,121) 39431%num 30276%num 39434%num 39433%num 64 64 (erefl _) (erefl true) (type64 39434%num (erefl true)) (type64 39433%num (erefl true)) (erefl _) (erefl _) Z30276).
 have Z30289:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 30289%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,120) 39433%num 30289%num 39436%num 39435%num 64 64 (erefl _) (erefl true) (type64 39436%num (erefl true)) (type64 39435%num (erefl true)) (erefl _) (erefl _) Z30289).
 have Z30298:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 30298%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,119) 39435%num 30298%num 39438%num 39437%num 64 64 (erefl _) (erefl true) (type64 39438%num (erefl true)) (type64 39437%num (erefl true)) (erefl _) (erefl _) Z30298).
 have Z30547:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 30547%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,118) 39437%num 30547%num 39440%num 39439%num 64 64 (erefl _) (erefl true) (type64 39440%num (erefl true)) (type64 39439%num (erefl true)) (erefl _) (erefl _) Z30547).
 have Z30795:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 30795%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,117) 39439%num 30795%num 39442%num 39441%num 64 64 (erefl _) (erefl true) (type64 39442%num (erefl true)) (type64 39441%num (erefl true)) (erefl _) (erefl _) Z30795).
 have Z31021:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 31021%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,116) 39441%num 31021%num 39444%num 39443%num 64 64 (erefl _) (erefl true) (type64 39444%num (erefl true)) (type64 39443%num (erefl true)) (erefl _) (erefl _) Z31021).
 have Z31377:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 31377%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,115) 39443%num 31377%num 39446%num 39445%num 64 64 (erefl _) (erefl true) (type64 39446%num (erefl true)) (type64 39445%num (erefl true)) (erefl _) (erefl _) Z31377).
 have Z31682:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 31682%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,114) 39445%num 31682%num 39448%num 39447%num 64 64 (erefl _) (erefl true) (type64 39448%num (erefl true)) (type64 39447%num (erefl true)) (erefl _) (erefl _) Z31682).
 have Z32041:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 32041%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,113) 39447%num 32041%num 39450%num 39449%num 64 64 (erefl _) (erefl true) (type64 39450%num (erefl true)) (type64 39449%num (erefl true)) (erefl _) (erefl _) Z32041).
 have Z32400:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 32400%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,112) 39449%num 32400%num 39452%num 39451%num 64 64 (erefl _) (erefl true) (type64 39452%num (erefl true)) (type64 39451%num (erefl true)) (erefl _) (erefl _) Z32400).
 have Z32743:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 32743%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,111) 39451%num 32743%num 39454%num 39453%num 64 64 (erefl _) (erefl true) (type64 39454%num (erefl true)) (type64 39453%num (erefl true)) (erefl _) (erefl _) Z32743).
 have Z32768:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 32768%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,110) 39453%num 32768%num 39456%num 39455%num 64 64 (erefl _) (erefl true) (type64 39456%num (erefl true)) (type64 39455%num (erefl true)) (erefl _) (erefl _) Z32768).
 have Z32793:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 32793%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,109) 39455%num 32793%num 39458%num 39457%num 64 64 (erefl _) (erefl true) (type64 39458%num (erefl true)) (type64 39457%num (erefl true)) (erefl _) (erefl _) Z32793).
 have Z32818:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 32818%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,108) 39457%num 32818%num 39460%num 39459%num 64 64 (erefl _) (erefl true) (type64 39460%num (erefl true)) (type64 39459%num (erefl true)) (erefl _) (erefl _) Z32818).
 have Z32843:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 32843%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,107) 39459%num 32843%num 39462%num 39461%num 64 64 (erefl _) (erefl true) (type64 39462%num (erefl true)) (type64 39461%num (erefl true)) (erefl _) (erefl _) Z32843).
 have Z32868:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 32868%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,106) 39461%num 32868%num 39464%num 39463%num 64 64 (erefl _) (erefl true) (type64 39464%num (erefl true)) (type64 39463%num (erefl true)) (erefl _) (erefl _) Z32868).
 have Z32893:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 32893%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,105) 39463%num 32893%num 39466%num 39465%num 64 64 (erefl _) (erefl true) (type64 39466%num (erefl true)) (type64 39465%num (erefl true)) (erefl _) (erefl _) Z32893).
 have Z33018:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 33018%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,104) 39465%num 33018%num 39468%num 39467%num 64 64 (erefl _) (erefl true) (type64 39468%num (erefl true)) (type64 39467%num (erefl true)) (erefl _) (erefl _) Z33018).
 have Z33911:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 33911%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,103) 39467%num 33911%num 39470%num 39469%num 64 64 (erefl _) (erefl true) (type64 39470%num (erefl true)) (type64 39469%num (erefl true)) (erefl _) (erefl _) Z33911).
 have Z33982:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 33982%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,102) 39469%num 33982%num 39472%num 39471%num 64 64 (erefl _) (erefl true) (type64 39472%num (erefl true)) (type64 39471%num (erefl true)) (erefl _) (erefl _) Z33982).
 have Z34051:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 34051%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,101) 39471%num 34051%num 39474%num 39473%num 64 64 (erefl _) (erefl true) (type64 39474%num (erefl true)) (type64 39473%num (erefl true)) (erefl _) (erefl _) Z34051).
 have Z34128:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 34128%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,100) 39473%num 34128%num 39476%num 39475%num 64 64 (erefl _) (erefl true) (type64 39476%num (erefl true)) (type64 39475%num (erefl true)) (erefl _) (erefl _) Z34128).
 have Z34203:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 34203%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,99) 39475%num 34203%num 39478%num 39477%num 64 64 (erefl _) (erefl true) (type64 39478%num (erefl true)) (type64 39477%num (erefl true)) (erefl _) (erefl _) Z34203).
 have Z34278:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 34278%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,98) 39477%num 34278%num 39480%num 39479%num 64 64 (erefl _) (erefl true) (type64 39480%num (erefl true)) (type64 39479%num (erefl true)) (erefl _) (erefl _) Z34278).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (196,97) 39479%num 34352%num 39482%num 39481%num 64 (erefl _) (erefl true) (type64 39482%num (erefl true)) (type64 39481%num (erefl true)) Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 reflexivity.
Qed.
Lemma selected64_F5 :
 is_zero(Store.acc 34426%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 39352%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 39484%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intro Active.
 have Z15269:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 15269%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,33) 39352%num 15269%num 39354%num 39353%num 64 64 (erefl _) (erefl true) (type64 39354%num (erefl true)) (type64 39353%num (erefl true)) (erefl _) (erefl _) Z15269).
 have Z15276:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 15276%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,32) 39353%num 15276%num 39356%num 39355%num 64 64 (erefl _) (erefl true) (type64 39356%num (erefl true)) (type64 39355%num (erefl true)) (erefl _) (erefl _) Z15276).
 have Z16207:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 16207%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,31) 39355%num 16207%num 39358%num 39357%num 64 64 (erefl _) (erefl true) (type64 39358%num (erefl true)) (type64 39357%num (erefl true)) (erefl _) (erefl _) Z16207).
 have Z17133:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 17133%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,30) 39357%num 17133%num 39360%num 39359%num 64 64 (erefl _) (erefl true) (type64 39360%num (erefl true)) (type64 39359%num (erefl true)) (erefl _) (erefl _) Z17133).
 have Z18066:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 18066%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,29) 39359%num 18066%num 39362%num 39361%num 64 64 (erefl _) (erefl true) (type64 39362%num (erefl true)) (type64 39361%num (erefl true)) (erefl _) (erefl _) Z18066).
 have Z18992:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 18992%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,28) 39361%num 18992%num 39364%num 39363%num 64 64 (erefl _) (erefl true) (type64 39364%num (erefl true)) (type64 39363%num (erefl true)) (erefl _) (erefl _) Z18992).
 have Z19917:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 19917%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,27) 39363%num 19917%num 39366%num 39365%num 64 64 (erefl _) (erefl true) (type64 39366%num (erefl true)) (type64 39365%num (erefl true)) (erefl _) (erefl _) Z19917).
 have Z20856:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 20856%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,26) 39365%num 20856%num 39368%num 39367%num 64 64 (erefl _) (erefl true) (type64 39368%num (erefl true)) (type64 39367%num (erefl true)) (erefl _) (erefl _) Z20856).
 have Z20863:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 20863%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,25) 39367%num 20863%num 39370%num 39369%num 64 64 (erefl _) (erefl true) (type64 39370%num (erefl true)) (type64 39369%num (erefl true)) (erefl _) (erefl _) Z20863).
 have Z20870:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 20870%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,24) 39369%num 20870%num 39372%num 39371%num 64 64 (erefl _) (erefl true) (type64 39372%num (erefl true)) (type64 39371%num (erefl true)) (erefl _) (erefl _) Z20870).
 have Z21070:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 21070%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,23) 39371%num 21070%num 39374%num 39373%num 64 64 (erefl _) (erefl true) (type64 39374%num (erefl true)) (type64 39373%num (erefl true)) (erefl _) (erefl _) Z21070).
 have Z23817:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 23817%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,22) 39373%num 23817%num 39376%num 39375%num 64 64 (erefl _) (erefl true) (type64 39376%num (erefl true)) (type64 39375%num (erefl true)) (erefl _) (erefl _) Z23817).
 have Z23905:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 23905%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,21) 39375%num 23905%num 39378%num 39377%num 64 64 (erefl _) (erefl true) (type64 39378%num (erefl true)) (type64 39377%num (erefl true)) (erefl _) (erefl _) Z23905).
 have Z24204:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 24204%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,20) 39377%num 24204%num 39380%num 39379%num 64 64 (erefl _) (erefl true) (type64 39380%num (erefl true)) (type64 39379%num (erefl true)) (erefl _) (erefl _) Z24204).
 have Z24549:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 24549%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,19) 39379%num 24549%num 39382%num 39381%num 64 64 (erefl _) (erefl true) (type64 39382%num (erefl true)) (type64 39381%num (erefl true)) (erefl _) (erefl _) Z24549).
 have Z24778:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 24778%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,18) 39381%num 24778%num 39384%num 39383%num 64 64 (erefl _) (erefl true) (type64 39384%num (erefl true)) (type64 39383%num (erefl true)) (erefl _) (erefl _) Z24778).
 have Z25830:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 25830%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,17) 39383%num 25830%num 39386%num 39385%num 64 64 (erefl _) (erefl true) (type64 39386%num (erefl true)) (type64 39385%num (erefl true)) (erefl _) (erefl _) Z25830).
 have Z25944:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 25944%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,16) 39385%num 25944%num 39388%num 39387%num 6 64 (erefl _) (erefl true) (type6 39388%num (erefl true)) (type64 39387%num (erefl true)) (erefl _) (erefl _) Z25944).
 have Z26061:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 26061%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,15) 39387%num 26061%num 39390%num 39389%num 6 64 (erefl _) (erefl true) (type6 39390%num (erefl true)) (type64 39389%num (erefl true)) (erefl _) (erefl _) Z26061).
 have Z26176:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 26176%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,14) 39389%num 26176%num 39392%num 39391%num 6 64 (erefl _) (erefl true) (type6 39392%num (erefl true)) (type64 39391%num (erefl true)) (erefl _) (erefl _) Z26176).
 have Z26604:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 26604%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,13) 39391%num 26604%num 39394%num 39393%num 64 64 (erefl _) (erefl true) (type64 39394%num (erefl true)) (type64 39393%num (erefl true)) (erefl _) (erefl _) Z26604).
 have Z26682:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 26682%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,12) 39393%num 26682%num 39396%num 39395%num 64 64 (erefl _) (erefl true) (type64 39396%num (erefl true)) (type64 39395%num (erefl true)) (erefl _) (erefl _) Z26682).
 have Z26736:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 26736%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,11) 39395%num 26736%num 39398%num 39397%num 64 64 (erefl _) (erefl true) (type64 39398%num (erefl true)) (type64 39397%num (erefl true)) (erefl _) (erefl _) Z26736).
 have Z26816:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 26816%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,10) 39397%num 26816%num 39400%num 39399%num 64 64 (erefl _) (erefl true) (type64 39400%num (erefl true)) (type64 39399%num (erefl true)) (erefl _) (erefl _) Z26816).
 have Z26832:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 26832%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,9) 39399%num 26832%num 39402%num 39401%num 64 64 (erefl _) (erefl true) (type64 39402%num (erefl true)) (type64 39401%num (erefl true)) (erefl _) (erefl _) Z26832).
 have Z26844:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 26844%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,8) 39401%num 26844%num 39404%num 39403%num 64 64 (erefl _) (erefl true) (type64 39404%num (erefl true)) (type64 39403%num (erefl true)) (erefl _) (erefl _) Z26844).
 have Z27167:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 27167%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,7) 39403%num 27167%num 39406%num 39405%num 64 64 (erefl _) (erefl true) (type64 39406%num (erefl true)) (type64 39405%num (erefl true)) (erefl _) (erefl _) Z27167).
 have Z27562:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 27562%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,6) 39405%num 27562%num 39408%num 39407%num 64 64 (erefl _) (erefl true) (type64 39408%num (erefl true)) (type64 39407%num (erefl true)) (erefl _) (erefl _) Z27562).
 have Z27790:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 27790%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,5) 39407%num 27790%num 39410%num 39409%num 64 64 (erefl _) (erefl true) (type64 39410%num (erefl true)) (type64 39409%num (erefl true)) (erefl _) (erefl _) Z27790).
 have Z28098:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 28098%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,4) 39409%num 28098%num 39412%num 39411%num 64 64 (erefl _) (erefl true) (type64 39412%num (erefl true)) (type64 39411%num (erefl true)) (erefl _) (erefl _) Z28098).
 have Z28347:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 28347%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,3) 39411%num 28347%num 39414%num 39413%num 64 64 (erefl _) (erefl true) (type64 39414%num (erefl true)) (type64 39413%num (erefl true)) (erefl _) (erefl _) Z28347).
 have Z28704:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 28704%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,2) 39413%num 28704%num 39416%num 39415%num 64 64 (erefl _) (erefl true) (type64 39416%num (erefl true)) (type64 39415%num (erefl true)) (erefl _) (erefl _) Z28704).
 have Z29719:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 29719%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,1) 39415%num 29719%num 39418%num 39417%num 64 64 (erefl _) (erefl true) (type64 39418%num (erefl true)) (type64 39417%num (erefl true)) (erefl _) (erefl _) Z29719).
 have Z29801:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 29801%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (197,0) 39417%num 29801%num 39420%num 39419%num 64 64 (erefl _) (erefl true) (type64 39420%num (erefl true)) (type64 39419%num (erefl true)) (erefl _) (erefl _) Z29801).
 have Z29881:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 29881%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,127) 39419%num 29881%num 39422%num 39421%num 64 64 (erefl _) (erefl true) (type64 39422%num (erefl true)) (type64 39421%num (erefl true)) (erefl _) (erefl _) Z29881).
 have Z29962:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 29962%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,126) 39421%num 29962%num 39424%num 39423%num 64 64 (erefl _) (erefl true) (type64 39424%num (erefl true)) (type64 39423%num (erefl true)) (erefl _) (erefl _) Z29962).
 have Z30039:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 30039%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,125) 39423%num 30039%num 39426%num 39425%num 64 64 (erefl _) (erefl true) (type64 39426%num (erefl true)) (type64 39425%num (erefl true)) (erefl _) (erefl _) Z30039).
 have Z30114:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 30114%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,124) 39425%num 30114%num 39428%num 39427%num 64 64 (erefl _) (erefl true) (type64 39428%num (erefl true)) (type64 39427%num (erefl true)) (erefl _) (erefl _) Z30114).
 have Z30189:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 30189%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,123) 39427%num 30189%num 39430%num 39429%num 64 64 (erefl _) (erefl true) (type64 39430%num (erefl true)) (type64 39429%num (erefl true)) (erefl _) (erefl _) Z30189).
 have Z30269:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 30269%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,122) 39429%num 30269%num 39432%num 39431%num 64 64 (erefl _) (erefl true) (type64 39432%num (erefl true)) (type64 39431%num (erefl true)) (erefl _) (erefl _) Z30269).
 have Z30276:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 30276%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,121) 39431%num 30276%num 39434%num 39433%num 64 64 (erefl _) (erefl true) (type64 39434%num (erefl true)) (type64 39433%num (erefl true)) (erefl _) (erefl _) Z30276).
 have Z30289:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 30289%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,120) 39433%num 30289%num 39436%num 39435%num 64 64 (erefl _) (erefl true) (type64 39436%num (erefl true)) (type64 39435%num (erefl true)) (erefl _) (erefl _) Z30289).
 have Z30298:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 30298%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,119) 39435%num 30298%num 39438%num 39437%num 64 64 (erefl _) (erefl true) (type64 39438%num (erefl true)) (type64 39437%num (erefl true)) (erefl _) (erefl _) Z30298).
 have Z30547:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 30547%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,118) 39437%num 30547%num 39440%num 39439%num 64 64 (erefl _) (erefl true) (type64 39440%num (erefl true)) (type64 39439%num (erefl true)) (erefl _) (erefl _) Z30547).
 have Z30795:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 30795%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,117) 39439%num 30795%num 39442%num 39441%num 64 64 (erefl _) (erefl true) (type64 39442%num (erefl true)) (type64 39441%num (erefl true)) (erefl _) (erefl _) Z30795).
 have Z31021:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 31021%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,116) 39441%num 31021%num 39444%num 39443%num 64 64 (erefl _) (erefl true) (type64 39444%num (erefl true)) (type64 39443%num (erefl true)) (erefl _) (erefl _) Z31021).
 have Z31377:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 31377%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,115) 39443%num 31377%num 39446%num 39445%num 64 64 (erefl _) (erefl true) (type64 39446%num (erefl true)) (type64 39445%num (erefl true)) (erefl _) (erefl _) Z31377).
 have Z31682:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 31682%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,114) 39445%num 31682%num 39448%num 39447%num 64 64 (erefl _) (erefl true) (type64 39448%num (erefl true)) (type64 39447%num (erefl true)) (erefl _) (erefl _) Z31682).
 have Z32041:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 32041%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,113) 39447%num 32041%num 39450%num 39449%num 64 64 (erefl _) (erefl true) (type64 39450%num (erefl true)) (type64 39449%num (erefl true)) (erefl _) (erefl _) Z32041).
 have Z32400:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 32400%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,112) 39449%num 32400%num 39452%num 39451%num 64 64 (erefl _) (erefl true) (type64 39452%num (erefl true)) (type64 39451%num (erefl true)) (erefl _) (erefl _) Z32400).
 have Z32743:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 32743%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,111) 39451%num 32743%num 39454%num 39453%num 64 64 (erefl _) (erefl true) (type64 39454%num (erefl true)) (type64 39453%num (erefl true)) (erefl _) (erefl _) Z32743).
 have Z32768:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 32768%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,110) 39453%num 32768%num 39456%num 39455%num 64 64 (erefl _) (erefl true) (type64 39456%num (erefl true)) (type64 39455%num (erefl true)) (erefl _) (erefl _) Z32768).
 have Z32793:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 32793%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,109) 39455%num 32793%num 39458%num 39457%num 64 64 (erefl _) (erefl true) (type64 39458%num (erefl true)) (type64 39457%num (erefl true)) (erefl _) (erefl _) Z32793).
 have Z32818:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 32818%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,108) 39457%num 32818%num 39460%num 39459%num 64 64 (erefl _) (erefl true) (type64 39460%num (erefl true)) (type64 39459%num (erefl true)) (erefl _) (erefl _) Z32818).
 have Z32843:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 32843%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,107) 39459%num 32843%num 39462%num 39461%num 64 64 (erefl _) (erefl true) (type64 39462%num (erefl true)) (type64 39461%num (erefl true)) (erefl _) (erefl _) Z32843).
 have Z32868:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 32868%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,106) 39461%num 32868%num 39464%num 39463%num 64 64 (erefl _) (erefl true) (type64 39464%num (erefl true)) (type64 39463%num (erefl true)) (erefl _) (erefl _) Z32868).
 have Z32893:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 32893%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,105) 39463%num 32893%num 39466%num 39465%num 64 64 (erefl _) (erefl true) (type64 39466%num (erefl true)) (type64 39465%num (erefl true)) (erefl _) (erefl _) Z32893).
 have Z33018:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 33018%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,104) 39465%num 33018%num 39468%num 39467%num 64 64 (erefl _) (erefl true) (type64 39468%num (erefl true)) (type64 39467%num (erefl true)) (erefl _) (erefl _) Z33018).
 have Z33911:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 33911%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,103) 39467%num 33911%num 39470%num 39469%num 64 64 (erefl _) (erefl true) (type64 39470%num (erefl true)) (type64 39469%num (erefl true)) (erefl _) (erefl _) Z33911).
 have Z33982:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 33982%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,102) 39469%num 33982%num 39472%num 39471%num 64 64 (erefl _) (erefl true) (type64 39472%num (erefl true)) (type64 39471%num (erefl true)) (erefl _) (erefl _) Z33982).
 have Z34051:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 34051%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,101) 39471%num 34051%num 39474%num 39473%num 64 64 (erefl _) (erefl true) (type64 39474%num (erefl true)) (type64 39473%num (erefl true)) (erefl _) (erefl _) Z34051).
 have Z34128:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 34128%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,100) 39473%num 34128%num 39476%num 39475%num 64 64 (erefl _) (erefl true) (type64 39476%num (erefl true)) (type64 39475%num (erefl true)) (erefl _) (erefl _) Z34128).
 have Z34203:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 34203%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,99) 39475%num 34203%num 39478%num 39477%num 64 64 (erefl _) (erefl true) (type64 39478%num (erefl true)) (type64 39477%num (erefl true)) (erefl _) (erefl _) Z34203).
 have Z34278:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 34278%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,98) 39477%num 34278%num 39480%num 39479%num 64 64 (erefl _) (erefl true) (type64 39480%num (erefl true)) (type64 39479%num (erefl true)) (erefl _) (erefl _) Z34278).
 have Z34352:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 34352%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (196,97) 39479%num 34352%num 39482%num 39481%num 64 64 (erefl _) (erefl true) (type64 39482%num (erefl true)) (type64 39481%num (erefl true)) (erefl _) (erefl _) Z34352).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (196,96) 39481%num 34426%num 39484%num 39483%num 64 (erefl _) (erefl true) (type64 39484%num (erefl true)) (type64 39483%num (erefl true)) Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 reflexivity.
Qed.
Lemma selected12_F3 :
 is_zero(Store.acc 34278%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 40074%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 20(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intro Active.
 have Z15269:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 15269%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,60) 40074%num 15269%num 40076%num 40075%num 12 12 (erefl _) (erefl true) (type12 40076%num (erefl true)) (type12 40075%num (erefl true)) (erefl _) (erefl _) Z15269).
 have Z15276:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 15276%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,59) 40075%num 15276%num 40078%num 40077%num 12 12 (erefl _) (erefl true) (type12 40078%num (erefl true)) (type12 40077%num (erefl true)) (erefl _) (erefl _) Z15276).
 have Z16207:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 16207%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,58) 40077%num 16207%num 40080%num 40079%num 12 12 (erefl _) (erefl true) (type12 40080%num (erefl true)) (type12 40079%num (erefl true)) (erefl _) (erefl _) Z16207).
 have Z17133:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 17133%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,57) 40079%num 17133%num 40082%num 40081%num 12 12 (erefl _) (erefl true) (type12 40082%num (erefl true)) (type12 40081%num (erefl true)) (erefl _) (erefl _) Z17133).
 have Z18066:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 18066%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,56) 40081%num 18066%num 40084%num 40083%num 12 12 (erefl _) (erefl true) (type12 40084%num (erefl true)) (type12 40083%num (erefl true)) (erefl _) (erefl _) Z18066).
 have Z18992:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 18992%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,55) 40083%num 18992%num 40086%num 40085%num 12 12 (erefl _) (erefl true) (type12 40086%num (erefl true)) (type12 40085%num (erefl true)) (erefl _) (erefl _) Z18992).
 have Z19917:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 19917%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,54) 40085%num 19917%num 40088%num 40087%num 12 12 (erefl _) (erefl true) (type12 40088%num (erefl true)) (type12 40087%num (erefl true)) (erefl _) (erefl _) Z19917).
 have Z20856:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 20856%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,53) 40087%num 20856%num 40090%num 40089%num 12 12 (erefl _) (erefl true) (type12 40090%num (erefl true)) (type12 40089%num (erefl true)) (erefl _) (erefl _) Z20856).
 have Z20863:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 20863%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,52) 40089%num 20863%num 40092%num 40091%num 12 12 (erefl _) (erefl true) (type12 40092%num (erefl true)) (type12 40091%num (erefl true)) (erefl _) (erefl _) Z20863).
 have Z20870:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 20870%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,51) 40091%num 20870%num 40094%num 40093%num 12 12 (erefl _) (erefl true) (type12 40094%num (erefl true)) (type12 40093%num (erefl true)) (erefl _) (erefl _) Z20870).
 have Z21070:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 21070%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,50) 40093%num 21070%num 40096%num 40095%num 12 12 (erefl _) (erefl true) (type12 40096%num (erefl true)) (type12 40095%num (erefl true)) (erefl _) (erefl _) Z21070).
 have Z28347:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 28347%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,49) 40095%num 28347%num 40098%num 40097%num 12 12 (erefl _) (erefl true) (type12 40098%num (erefl true)) (type12 40097%num (erefl true)) (erefl _) (erefl _) Z28347).
 have Z28704:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 28704%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,48) 40097%num 28704%num 40100%num 40099%num 12 12 (erefl _) (erefl true) (type12 40100%num (erefl true)) (type12 40099%num (erefl true)) (erefl _) (erefl _) Z28704).
 have Z29719:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 29719%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,47) 40099%num 29719%num 40102%num 40101%num 12 12 (erefl _) (erefl true) (type12 40102%num (erefl true)) (type12 40101%num (erefl true)) (erefl _) (erefl _) Z29719).
 have Z29801:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 29801%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,46) 40101%num 29801%num 40104%num 40103%num 12 12 (erefl _) (erefl true) (type12 40104%num (erefl true)) (type12 40103%num (erefl true)) (erefl _) (erefl _) Z29801).
 have Z29881:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 29881%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,45) 40103%num 29881%num 40106%num 40105%num 12 12 (erefl _) (erefl true) (type12 40106%num (erefl true)) (type12 40105%num (erefl true)) (erefl _) (erefl _) Z29881).
 have Z29962:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 29962%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,44) 40105%num 29962%num 40108%num 40107%num 12 12 (erefl _) (erefl true) (type12 40108%num (erefl true)) (type12 40107%num (erefl true)) (erefl _) (erefl _) Z29962).
 have Z30039:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 30039%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,43) 40107%num 30039%num 40110%num 40109%num 12 12 (erefl _) (erefl true) (type12 40110%num (erefl true)) (type12 40109%num (erefl true)) (erefl _) (erefl _) Z30039).
 have Z30114:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 30114%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,42) 40109%num 30114%num 40112%num 40111%num 12 12 (erefl _) (erefl true) (type12 40112%num (erefl true)) (type12 40111%num (erefl true)) (erefl _) (erefl _) Z30114).
 have Z30189:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 30189%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,41) 40111%num 30189%num 40114%num 40113%num 12 12 (erefl _) (erefl true) (type12 40114%num (erefl true)) (type12 40113%num (erefl true)) (erefl _) (erefl _) Z30189).
 have Z30269:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 30269%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,40) 40113%num 30269%num 40116%num 40115%num 12 12 (erefl _) (erefl true) (type12 40116%num (erefl true)) (type12 40115%num (erefl true)) (erefl _) (erefl _) Z30269).
 have Z30276:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 30276%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,39) 40115%num 30276%num 40118%num 40117%num 12 12 (erefl _) (erefl true) (type12 40118%num (erefl true)) (type12 40117%num (erefl true)) (erefl _) (erefl _) Z30276).
 have Z30289:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 30289%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,38) 40117%num 30289%num 40120%num 40119%num 12 12 (erefl _) (erefl true) (type12 40120%num (erefl true)) (type12 40119%num (erefl true)) (erefl _) (erefl _) Z30289).
 have Z31021:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 31021%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,37) 40119%num 31021%num 40122%num 40121%num 12 12 (erefl _) (erefl true) (type12 40122%num (erefl true)) (type12 40121%num (erefl true)) (erefl _) (erefl _) Z31021).
 have Z31377:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 31377%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,36) 40121%num 31377%num 40124%num 40123%num 12 12 (erefl _) (erefl true) (type12 40124%num (erefl true)) (type12 40123%num (erefl true)) (erefl _) (erefl _) Z31377).
 have Z31682:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 31682%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,35) 40123%num 31682%num 40126%num 40125%num 12 12 (erefl _) (erefl true) (type12 40126%num (erefl true)) (type12 40125%num (erefl true)) (erefl _) (erefl _) Z31682).
 have Z32041:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 32041%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,34) 40125%num 32041%num 40128%num 40127%num 12 12 (erefl _) (erefl true) (type12 40128%num (erefl true)) (type12 40127%num (erefl true)) (erefl _) (erefl _) Z32041).
 have Z32400:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 32400%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,33) 40127%num 32400%num 40130%num 40129%num 12 12 (erefl _) (erefl true) (type12 40130%num (erefl true)) (type12 40129%num (erefl true)) (erefl _) (erefl _) Z32400).
 have Z32893:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 32893%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,32) 40129%num 32893%num 40132%num 40131%num 12 12 (erefl _) (erefl true) (type12 40132%num (erefl true)) (type12 40131%num (erefl true)) (erefl _) (erefl _) Z32893).
 have Z34051:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 34051%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,31) 40131%num 34051%num 40134%num 40133%num 12 12 (erefl _) (erefl true) (type12 40134%num (erefl true)) (type12 40133%num (erefl true)) (erefl _) (erefl _) Z34051).
 have Z34128:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 34128%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,30) 40133%num 34128%num 40136%num 40135%num 12 12 (erefl _) (erefl true) (type12 40136%num (erefl true)) (type12 40135%num (erefl true)) (erefl _) (erefl _) Z34128).
 have Z34203:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3 34203%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,29) 40135%num 34203%num 40138%num 40137%num 12 12 (erefl _) (erefl true) (type12 40138%num (erefl true)) (type12 40137%num (erefl true)) (erefl _) (erefl _) Z34203).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (191,28) 40137%num 34278%num 40140%num 40139%num 12 (erefl _) (erefl true) (type12 40140%num (erefl true)) (type12 40139%num (erefl true)) Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40140%num 14936%num 31 20 (191,17) (erefl _) (erefl true)).
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 20 _).
Qed.
Lemma selected12_F4 :
 is_zero(Store.acc 34352%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 40074%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 20(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intro Active.
 have Z15269:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 15269%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,60) 40074%num 15269%num 40076%num 40075%num 12 12 (erefl _) (erefl true) (type12 40076%num (erefl true)) (type12 40075%num (erefl true)) (erefl _) (erefl _) Z15269).
 have Z15276:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 15276%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,59) 40075%num 15276%num 40078%num 40077%num 12 12 (erefl _) (erefl true) (type12 40078%num (erefl true)) (type12 40077%num (erefl true)) (erefl _) (erefl _) Z15276).
 have Z16207:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 16207%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,58) 40077%num 16207%num 40080%num 40079%num 12 12 (erefl _) (erefl true) (type12 40080%num (erefl true)) (type12 40079%num (erefl true)) (erefl _) (erefl _) Z16207).
 have Z17133:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 17133%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,57) 40079%num 17133%num 40082%num 40081%num 12 12 (erefl _) (erefl true) (type12 40082%num (erefl true)) (type12 40081%num (erefl true)) (erefl _) (erefl _) Z17133).
 have Z18066:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 18066%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,56) 40081%num 18066%num 40084%num 40083%num 12 12 (erefl _) (erefl true) (type12 40084%num (erefl true)) (type12 40083%num (erefl true)) (erefl _) (erefl _) Z18066).
 have Z18992:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 18992%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,55) 40083%num 18992%num 40086%num 40085%num 12 12 (erefl _) (erefl true) (type12 40086%num (erefl true)) (type12 40085%num (erefl true)) (erefl _) (erefl _) Z18992).
 have Z19917:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 19917%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,54) 40085%num 19917%num 40088%num 40087%num 12 12 (erefl _) (erefl true) (type12 40088%num (erefl true)) (type12 40087%num (erefl true)) (erefl _) (erefl _) Z19917).
 have Z20856:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 20856%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,53) 40087%num 20856%num 40090%num 40089%num 12 12 (erefl _) (erefl true) (type12 40090%num (erefl true)) (type12 40089%num (erefl true)) (erefl _) (erefl _) Z20856).
 have Z20863:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 20863%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,52) 40089%num 20863%num 40092%num 40091%num 12 12 (erefl _) (erefl true) (type12 40092%num (erefl true)) (type12 40091%num (erefl true)) (erefl _) (erefl _) Z20863).
 have Z20870:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 20870%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,51) 40091%num 20870%num 40094%num 40093%num 12 12 (erefl _) (erefl true) (type12 40094%num (erefl true)) (type12 40093%num (erefl true)) (erefl _) (erefl _) Z20870).
 have Z21070:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 21070%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,50) 40093%num 21070%num 40096%num 40095%num 12 12 (erefl _) (erefl true) (type12 40096%num (erefl true)) (type12 40095%num (erefl true)) (erefl _) (erefl _) Z21070).
 have Z28347:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 28347%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,49) 40095%num 28347%num 40098%num 40097%num 12 12 (erefl _) (erefl true) (type12 40098%num (erefl true)) (type12 40097%num (erefl true)) (erefl _) (erefl _) Z28347).
 have Z28704:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 28704%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,48) 40097%num 28704%num 40100%num 40099%num 12 12 (erefl _) (erefl true) (type12 40100%num (erefl true)) (type12 40099%num (erefl true)) (erefl _) (erefl _) Z28704).
 have Z29719:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 29719%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,47) 40099%num 29719%num 40102%num 40101%num 12 12 (erefl _) (erefl true) (type12 40102%num (erefl true)) (type12 40101%num (erefl true)) (erefl _) (erefl _) Z29719).
 have Z29801:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 29801%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,46) 40101%num 29801%num 40104%num 40103%num 12 12 (erefl _) (erefl true) (type12 40104%num (erefl true)) (type12 40103%num (erefl true)) (erefl _) (erefl _) Z29801).
 have Z29881:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 29881%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,45) 40103%num 29881%num 40106%num 40105%num 12 12 (erefl _) (erefl true) (type12 40106%num (erefl true)) (type12 40105%num (erefl true)) (erefl _) (erefl _) Z29881).
 have Z29962:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 29962%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,44) 40105%num 29962%num 40108%num 40107%num 12 12 (erefl _) (erefl true) (type12 40108%num (erefl true)) (type12 40107%num (erefl true)) (erefl _) (erefl _) Z29962).
 have Z30039:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 30039%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,43) 40107%num 30039%num 40110%num 40109%num 12 12 (erefl _) (erefl true) (type12 40110%num (erefl true)) (type12 40109%num (erefl true)) (erefl _) (erefl _) Z30039).
 have Z30114:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 30114%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,42) 40109%num 30114%num 40112%num 40111%num 12 12 (erefl _) (erefl true) (type12 40112%num (erefl true)) (type12 40111%num (erefl true)) (erefl _) (erefl _) Z30114).
 have Z30189:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 30189%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,41) 40111%num 30189%num 40114%num 40113%num 12 12 (erefl _) (erefl true) (type12 40114%num (erefl true)) (type12 40113%num (erefl true)) (erefl _) (erefl _) Z30189).
 have Z30269:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 30269%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,40) 40113%num 30269%num 40116%num 40115%num 12 12 (erefl _) (erefl true) (type12 40116%num (erefl true)) (type12 40115%num (erefl true)) (erefl _) (erefl _) Z30269).
 have Z30276:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 30276%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,39) 40115%num 30276%num 40118%num 40117%num 12 12 (erefl _) (erefl true) (type12 40118%num (erefl true)) (type12 40117%num (erefl true)) (erefl _) (erefl _) Z30276).
 have Z30289:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 30289%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,38) 40117%num 30289%num 40120%num 40119%num 12 12 (erefl _) (erefl true) (type12 40120%num (erefl true)) (type12 40119%num (erefl true)) (erefl _) (erefl _) Z30289).
 have Z31021:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 31021%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,37) 40119%num 31021%num 40122%num 40121%num 12 12 (erefl _) (erefl true) (type12 40122%num (erefl true)) (type12 40121%num (erefl true)) (erefl _) (erefl _) Z31021).
 have Z31377:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 31377%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,36) 40121%num 31377%num 40124%num 40123%num 12 12 (erefl _) (erefl true) (type12 40124%num (erefl true)) (type12 40123%num (erefl true)) (erefl _) (erefl _) Z31377).
 have Z31682:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 31682%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,35) 40123%num 31682%num 40126%num 40125%num 12 12 (erefl _) (erefl true) (type12 40126%num (erefl true)) (type12 40125%num (erefl true)) (erefl _) (erefl _) Z31682).
 have Z32041:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 32041%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,34) 40125%num 32041%num 40128%num 40127%num 12 12 (erefl _) (erefl true) (type12 40128%num (erefl true)) (type12 40127%num (erefl true)) (erefl _) (erefl _) Z32041).
 have Z32400:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 32400%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,33) 40127%num 32400%num 40130%num 40129%num 12 12 (erefl _) (erefl true) (type12 40130%num (erefl true)) (type12 40129%num (erefl true)) (erefl _) (erefl _) Z32400).
 have Z32893:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 32893%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,32) 40129%num 32893%num 40132%num 40131%num 12 12 (erefl _) (erefl true) (type12 40132%num (erefl true)) (type12 40131%num (erefl true)) (erefl _) (erefl _) Z32893).
 have Z34051:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 34051%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,31) 40131%num 34051%num 40134%num 40133%num 12 12 (erefl _) (erefl true) (type12 40134%num (erefl true)) (type12 40133%num (erefl true)) (erefl _) (erefl _) Z34051).
 have Z34128:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 34128%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,30) 40133%num 34128%num 40136%num 40135%num 12 12 (erefl _) (erefl true) (type12 40136%num (erefl true)) (type12 40135%num (erefl true)) (erefl _) (erefl _) Z34128).
 have Z34203:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 34203%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,29) 40135%num 34203%num 40138%num 40137%num 12 12 (erefl _) (erefl true) (type12 40138%num (erefl true)) (type12 40137%num (erefl true)) (erefl _) (erefl _) Z34203).
 have Z34278:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4 34278%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,28) 40137%num 34278%num 40140%num 40139%num 12 12 (erefl _) (erefl true) (type12 40140%num (erefl true)) (type12 40139%num (erefl true)) (erefl _) (erefl _) Z34278).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (191,27) 40139%num 34352%num 40142%num 40141%num 12 (erefl _) (erefl true) (type12 40142%num (erefl true)) (type12 40141%num (erefl true)) Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40142%num 14936%num 31 20 (191,18) (erefl _) (erefl true)).
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 20 _).
Qed.
Lemma selected12_F5 :
 is_zero(Store.acc 34426%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 40074%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 31 20(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intro Active.
 have Z15269:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 15269%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,60) 40074%num 15269%num 40076%num 40075%num 12 12 (erefl _) (erefl true) (type12 40076%num (erefl true)) (type12 40075%num (erefl true)) (erefl _) (erefl _) Z15269).
 have Z15276:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 15276%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,59) 40075%num 15276%num 40078%num 40077%num 12 12 (erefl _) (erefl true) (type12 40078%num (erefl true)) (type12 40077%num (erefl true)) (erefl _) (erefl _) Z15276).
 have Z16207:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 16207%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,58) 40077%num 16207%num 40080%num 40079%num 12 12 (erefl _) (erefl true) (type12 40080%num (erefl true)) (type12 40079%num (erefl true)) (erefl _) (erefl _) Z16207).
 have Z17133:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 17133%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,57) 40079%num 17133%num 40082%num 40081%num 12 12 (erefl _) (erefl true) (type12 40082%num (erefl true)) (type12 40081%num (erefl true)) (erefl _) (erefl _) Z17133).
 have Z18066:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 18066%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,56) 40081%num 18066%num 40084%num 40083%num 12 12 (erefl _) (erefl true) (type12 40084%num (erefl true)) (type12 40083%num (erefl true)) (erefl _) (erefl _) Z18066).
 have Z18992:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 18992%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,55) 40083%num 18992%num 40086%num 40085%num 12 12 (erefl _) (erefl true) (type12 40086%num (erefl true)) (type12 40085%num (erefl true)) (erefl _) (erefl _) Z18992).
 have Z19917:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 19917%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,54) 40085%num 19917%num 40088%num 40087%num 12 12 (erefl _) (erefl true) (type12 40088%num (erefl true)) (type12 40087%num (erefl true)) (erefl _) (erefl _) Z19917).
 have Z20856:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 20856%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,53) 40087%num 20856%num 40090%num 40089%num 12 12 (erefl _) (erefl true) (type12 40090%num (erefl true)) (type12 40089%num (erefl true)) (erefl _) (erefl _) Z20856).
 have Z20863:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 20863%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,52) 40089%num 20863%num 40092%num 40091%num 12 12 (erefl _) (erefl true) (type12 40092%num (erefl true)) (type12 40091%num (erefl true)) (erefl _) (erefl _) Z20863).
 have Z20870:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 20870%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,51) 40091%num 20870%num 40094%num 40093%num 12 12 (erefl _) (erefl true) (type12 40094%num (erefl true)) (type12 40093%num (erefl true)) (erefl _) (erefl _) Z20870).
 have Z21070:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 21070%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,50) 40093%num 21070%num 40096%num 40095%num 12 12 (erefl _) (erefl true) (type12 40096%num (erefl true)) (type12 40095%num (erefl true)) (erefl _) (erefl _) Z21070).
 have Z28347:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 28347%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,49) 40095%num 28347%num 40098%num 40097%num 12 12 (erefl _) (erefl true) (type12 40098%num (erefl true)) (type12 40097%num (erefl true)) (erefl _) (erefl _) Z28347).
 have Z28704:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 28704%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,48) 40097%num 28704%num 40100%num 40099%num 12 12 (erefl _) (erefl true) (type12 40100%num (erefl true)) (type12 40099%num (erefl true)) (erefl _) (erefl _) Z28704).
 have Z29719:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 29719%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,47) 40099%num 29719%num 40102%num 40101%num 12 12 (erefl _) (erefl true) (type12 40102%num (erefl true)) (type12 40101%num (erefl true)) (erefl _) (erefl _) Z29719).
 have Z29801:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 29801%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,46) 40101%num 29801%num 40104%num 40103%num 12 12 (erefl _) (erefl true) (type12 40104%num (erefl true)) (type12 40103%num (erefl true)) (erefl _) (erefl _) Z29801).
 have Z29881:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 29881%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,45) 40103%num 29881%num 40106%num 40105%num 12 12 (erefl _) (erefl true) (type12 40106%num (erefl true)) (type12 40105%num (erefl true)) (erefl _) (erefl _) Z29881).
 have Z29962:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 29962%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,44) 40105%num 29962%num 40108%num 40107%num 12 12 (erefl _) (erefl true) (type12 40108%num (erefl true)) (type12 40107%num (erefl true)) (erefl _) (erefl _) Z29962).
 have Z30039:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 30039%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,43) 40107%num 30039%num 40110%num 40109%num 12 12 (erefl _) (erefl true) (type12 40110%num (erefl true)) (type12 40109%num (erefl true)) (erefl _) (erefl _) Z30039).
 have Z30114:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 30114%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,42) 40109%num 30114%num 40112%num 40111%num 12 12 (erefl _) (erefl true) (type12 40112%num (erefl true)) (type12 40111%num (erefl true)) (erefl _) (erefl _) Z30114).
 have Z30189:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 30189%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,41) 40111%num 30189%num 40114%num 40113%num 12 12 (erefl _) (erefl true) (type12 40114%num (erefl true)) (type12 40113%num (erefl true)) (erefl _) (erefl _) Z30189).
 have Z30269:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 30269%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,40) 40113%num 30269%num 40116%num 40115%num 12 12 (erefl _) (erefl true) (type12 40116%num (erefl true)) (type12 40115%num (erefl true)) (erefl _) (erefl _) Z30269).
 have Z30276:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 30276%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,39) 40115%num 30276%num 40118%num 40117%num 12 12 (erefl _) (erefl true) (type12 40118%num (erefl true)) (type12 40117%num (erefl true)) (erefl _) (erefl _) Z30276).
 have Z30289:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 30289%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,38) 40117%num 30289%num 40120%num 40119%num 12 12 (erefl _) (erefl true) (type12 40120%num (erefl true)) (type12 40119%num (erefl true)) (erefl _) (erefl _) Z30289).
 have Z31021:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 31021%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,37) 40119%num 31021%num 40122%num 40121%num 12 12 (erefl _) (erefl true) (type12 40122%num (erefl true)) (type12 40121%num (erefl true)) (erefl _) (erefl _) Z31021).
 have Z31377:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 31377%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,36) 40121%num 31377%num 40124%num 40123%num 12 12 (erefl _) (erefl true) (type12 40124%num (erefl true)) (type12 40123%num (erefl true)) (erefl _) (erefl _) Z31377).
 have Z31682:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 31682%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,35) 40123%num 31682%num 40126%num 40125%num 12 12 (erefl _) (erefl true) (type12 40126%num (erefl true)) (type12 40125%num (erefl true)) (erefl _) (erefl _) Z31682).
 have Z32041:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 32041%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,34) 40125%num 32041%num 40128%num 40127%num 12 12 (erefl _) (erefl true) (type12 40128%num (erefl true)) (type12 40127%num (erefl true)) (erefl _) (erefl _) Z32041).
 have Z32400:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 32400%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,33) 40127%num 32400%num 40130%num 40129%num 12 12 (erefl _) (erefl true) (type12 40130%num (erefl true)) (type12 40129%num (erefl true)) (erefl _) (erefl _) Z32400).
 have Z32893:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 32893%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,32) 40129%num 32893%num 40132%num 40131%num 12 12 (erefl _) (erefl true) (type12 40132%num (erefl true)) (type12 40131%num (erefl true)) (erefl _) (erefl _) Z32893).
 have Z34051:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 34051%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,31) 40131%num 34051%num 40134%num 40133%num 12 12 (erefl _) (erefl true) (type12 40134%num (erefl true)) (type12 40133%num (erefl true)) (erefl _) (erefl _) Z34051).
 have Z34128:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 34128%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,30) 40133%num 34128%num 40136%num 40135%num 12 12 (erefl _) (erefl true) (type12 40136%num (erefl true)) (type12 40135%num (erefl true)) (erefl _) (erefl _) Z34128).
 have Z34203:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 34203%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,29) 40135%num 34203%num 40138%num 40137%num 12 12 (erefl _) (erefl true) (type12 40138%num (erefl true)) (type12 40137%num (erefl true)) (erefl _) (erefl _) Z34203).
 have Z34278:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 34278%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,28) 40137%num 34278%num 40140%num 40139%num 12 12 (erefl _) (erefl true) (type12 40140%num (erefl true)) (type12 40139%num (erefl true)) (erefl _) (erefl _) Z34278).
 have Z34352:=excluded_zero ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5 34352%num (erefl true) Active (erefl true) (erefl true).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (191,27) 40139%num 34352%num 40142%num 40141%num 12 12 (erefl _) (erefl true) (type12 40142%num (erefl true)) (type12 40141%num (erefl true)) (erefl _) (erefl _) Z34352).
 rewrite(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.active_mux view (191,26) 40141%num 34426%num 40144%num 40143%num 12 (erefl _) (erefl true) (type12 40144%num (erefl true)) (type12 40143%num (erefl true)) Active).
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 40144%num 14936%num 31 20 (191,19) (erefl _) (erefl true)).
 exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 31 20 _).
Qed.
End Actual.
Print Assumptions selected64_F3.
Print Assumptions selected64_F4.
Print Assumptions selected64_F5.
Print Assumptions selected12_F3.
Print Assumptions selected12_F4.
Print Assumptions selected12_F5.
End ReferenceBitwiseImmediatePaths.
