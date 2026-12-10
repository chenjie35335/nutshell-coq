From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXMemoryCacheCreditHistory DUTMemoryCacheControl.
Module EXMemoryCacheRequestOrigin.
Lemma zero_three word :size word=3 ->is_zero word=true ->word=[::false;false;false].
Proof.
 move=> Size Zero. destruct word as[|a word];try discriminate Size.
 destruct word as[|b word];try discriminate Size.
 destruct word as[|c tail];try discriminate Size.
 destruct tail;try discriminate Size. destruct a,b,c;try discriminate Zero;reflexivity.
Qed.
Theorem launch_witness_has_request_fire q choices stores captured :
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.witnessed q choices stores captured ->is_zero(Store.acc 3517%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store captured))=false.
Proof.
 move=> [older[inputs[states[tokens[origin[entry[labels[credit[view[History[Source[Token[Idle[Busy Maps]]]]]]]]]]]]]].
 have [state[Root[Width Owned]]]:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.current_credit q choices(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle captured)states tokens origin entry labels credit History.
 have Actual:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Actual. inversion Actual;subst state.
 have Word:=zero_three _ Width Idle.
 have Launch:=DUTMemoryCacheControl.DUTMemoryCacheControl.idle_launch_active view Word Busy.
 rewrite Source. exact(DUTMemoryCacheControl.DUTMemoryCacheControl.launch_implies_request_fire view Launch).
Qed.
Theorem response_has_real_request_credit q choices k states tokens stores entry labels credit phase previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.history q choices k states tokens stores entry labels credit ->is_zero(Store.acc 211%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists captured,credit=Some captured /\EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.witnessed q choices stores captured /\
 is_zero(Store.acc 3517%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store captured))=false.
Proof.
 move=> History Response.
 have [state[Root[Width Owned]]]:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.current_credit q choices k states tokens stores entry labels credit History.
 have Actual:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Actual. inversion Actual;subst state.
 destruct credit as[captured|]eqn:Credit.
 - exists captured. split;first reflexivity.
   have Witness:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.same_origin_launch_witness q choices k states tokens stores entry labels(Some captured)History captured erefl.
   split;first exact Witness. exact(launch_witness_has_request_fire q choices stores captured Witness).
 - unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit in Owned.
   case Idle:(is_zero(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Owned.
   + have Word:=zero_three _ Width Idle.
     have Disabled:=DUTMemoryCacheControl.DUTMemoryCacheControl.idle_disables_response view Word.
     rewrite Disabled in Response. discriminate Response.
   + destruct Owned as[captured Impossible]. discriminate Impossible.
Qed.
Print Assumptions launch_witness_has_request_fire.
Print Assumptions response_has_real_request_credit.
End EXMemoryCacheRequestOrigin.
