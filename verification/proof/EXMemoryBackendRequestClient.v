From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require EXMemoryCacheClientHistory EXMemoryCacheRequestOrigin DUTMemoryBackendCacheResponse.
Module EXMemoryBackendRequestClient.
Lemma zero_fit_uint width word :is_zero word=true ->is_zero(LoCircuit.LoCircuit.fit(Fuint width)word)=true.
Proof.
 move=> Zero. have Equal:=@is_zero_zeros word Zero.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low Equal low_zeros. exact(zeros_is_zero width).
Qed.
Theorem backend_has_same_request_client q choices k states tokens stores entry labels credit phase previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.history q choices k states tokens stores entry labels credit ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists captured,credit=Some captured /\ EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.witnessed q choices stores captured /\
 is_zero(Store.acc 3517%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store captured))=false /\
 LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store captured))=[::false;false].
Proof.
 move=> History Active.
 have Formula:=DUTMemoryBackendCacheResponse.DUTMemoryBackendCacheResponse.response_formula view.
 have Chosen:UIntComparisonZero.UIntComparisonZero.equal_unsigned [::false](Store.acc 7196%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { case Selected:(UIntComparisonZero.UIntComparisonZero.equal_unsigned [::false](Store.acc 7196%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
   rewrite Formula Selected in Active. discriminate Active. }
 have CacheValid:is_zero(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case Zero:(is_zero(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
   have Fitted:=zero_fit_uint 1 _ Zero. rewrite Formula Chosen Fitted in Active. discriminate Active. }
 have [captured[At[Witness Fire]]]:=EXMemoryCacheRequestOrigin.EXMemoryCacheRequestOrigin.response_has_real_request_credit q choices k states tokens stores entry labels credit phase previous inputs view History CacheValid.
 have Current:=EXMemoryCacheClientHistory.EXMemoryCacheClientHistory.current_client q choices k states tokens stores entry labels credit History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)captured At.
 change(Store.acc 7196%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store captured)))in Current.
 have Zero:=UIntComparisonZero.UIntComparisonZero.zero_literal_selected _ Chosen. rewrite Current in Zero.
 have Equal:=@is_zero_zeros _ Zero.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low in Equal.
 exists captured. split;first exact At. split;first exact Witness. split;first exact Fire.
 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
Qed.
Print Assumptions backend_has_same_request_client.
End EXMemoryBackendRequestClient.
