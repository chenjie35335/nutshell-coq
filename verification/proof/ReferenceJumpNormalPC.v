From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceMSequentialPCBindings ReferenceMGuardExclusion ReferenceMInstructionFields RFWriteCone MscratchWriteOwnerZero ReferenceMRecognition ReferenceMException ReferenceMSetPC ReferenceMSequentialPCTypes ReferenceMSetPCFlagType ReferencePCSequentialCandidate.
From NutProof Require ReferenceMSequentialPC ReferenceAUIPCException ReferenceAUIPCSetPC ReferenceMRecognition ReferenceAUIPCInstructionFields ReferenceArchitecturalPCStep ReferenceArchitecturalPCSelection ReferencePCInstructionLength.
From NutProof Require ReferenceJALNormalException ReferenceJALRNormalException ReferenceJumpSetPCControl ReferenceJumpExplicitPC ReferenceJALInstructionFields ReferenceJALRInstructionFields.
From NutProof Require ReferenceImmediateMuxSemantics.
Module ReferenceJumpNormalPC.








Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Ltac member:=cbn[NutProof.ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.statements List.In];tauto.
Ltac recmember:=cbn[NutProof.ReferenceMRecognitionBindings.ReferenceMRecognitionBindings.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma actual_recognition_clear sink guard next
 (Node:LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T next))):
 (is_zero(Store.acc guard(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/is_zero(Store.acc next(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true) ->
 is_zero(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Cause.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 rewrite Value. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 destruct(TE.vtyp next(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));try reflexivity.
 case E:(is_zero(Store.acc guard(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - destruct Cause as[Active|Zero].
   + rewrite E in Active. discriminate Active.
   + exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Zero).
 - apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext. reflexivity.
Qed.
Theorem jal_recognized:
 is_zero(Store.acc 33018%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 22229%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Active.
 have Clear36041:=actual_recognition_clear 36041%num 33018%num 36042%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,36)36041%num _ Logic.eq_refl Logic.eq_refl)(or_introl Active).
 have Clear36040:=actual_recognition_clear 36040%num 32893%num 36041%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,37)36040%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36041).
 have Clear36039:=actual_recognition_clear 36039%num 32868%num 36040%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,38)36039%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36040).
 have Clear36038:=actual_recognition_clear 36038%num 32843%num 36039%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,39)36038%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36039).
 have Clear36037:=actual_recognition_clear 36037%num 32818%num 36038%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,40)36037%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36038).
 have Clear36036:=actual_recognition_clear 36036%num 32793%num 36037%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,41)36036%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36037).
 have Clear36035:=actual_recognition_clear 36035%num 32768%num 36036%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,42)36035%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36036).
 have Clear36034:=actual_recognition_clear 36034%num 32743%num 36035%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,43)36034%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36035).
 have Clear36033:=actual_recognition_clear 36033%num 32400%num 36034%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,44)36033%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36034).
 have Clear36032:=actual_recognition_clear 36032%num 32041%num 36033%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,45)36032%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36033).
 have Clear36031:=actual_recognition_clear 36031%num 31682%num 36032%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,46)36031%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36032).
 have Clear36030:=actual_recognition_clear 36030%num 31377%num 36031%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,47)36030%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36031).
 have Clear36029:=actual_recognition_clear 36029%num 31021%num 36030%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,48)36029%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36030).
 have Clear36028:=actual_recognition_clear 36028%num 30795%num 36029%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,49)36028%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36029).
 have Clear36027:=actual_recognition_clear 36027%num 30547%num 36028%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,50)36027%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36028).
 have Clear36026:=actual_recognition_clear 36026%num 30298%num 36027%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,51)36026%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36027).
 have Clear36025:=actual_recognition_clear 36025%num 30289%num 36026%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,52)36025%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36026).
 have Clear36024:=actual_recognition_clear 36024%num 30276%num 36025%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,53)36024%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36025).
 have Clear36023:=actual_recognition_clear 36023%num 30269%num 36024%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,54)36023%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36024).
 have Clear36022:=actual_recognition_clear 36022%num 30189%num 36023%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,55)36022%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36023).
 have Clear36021:=actual_recognition_clear 36021%num 30114%num 36022%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,56)36021%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36022).
 have Clear36020:=actual_recognition_clear 36020%num 30039%num 36021%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,57)36020%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36021).
 have Clear36019:=actual_recognition_clear 36019%num 29962%num 36020%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,58)36019%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36020).
 have Clear36018:=actual_recognition_clear 36018%num 29881%num 36019%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,59)36018%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36019).
 have Clear36017:=actual_recognition_clear 36017%num 29801%num 36018%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,60)36017%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36018).
 have Clear36016:=actual_recognition_clear 36016%num 29719%num 36017%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,61)36016%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36017).
 have Clear36015:=actual_recognition_clear 36015%num 29641%num 36016%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,62)36015%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36016).
 have Clear36014:=actual_recognition_clear 36014%num 29563%num 36015%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,63)36014%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36015).
 have Clear36013:=actual_recognition_clear 36013%num 29483%num 36014%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,64)36013%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36014).
 have Clear36012:=actual_recognition_clear 36012%num 29398%num 36013%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,65)36012%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36013).
 have Clear36011:=actual_recognition_clear 36011%num 29314%num 36012%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,66)36011%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36012).
 have Clear36010:=actual_recognition_clear 36010%num 29230%num 36011%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,67)36010%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36011).
 have Clear36009:=actual_recognition_clear 36009%num 29145%num 36010%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,68)36009%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36010).
 have Clear36008:=actual_recognition_clear 36008%num 29060%num 36009%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,69)36008%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36009).
 have Clear36007:=actual_recognition_clear 36007%num 28704%num 36008%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,70)36007%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36008).
 have Clear36006:=actual_recognition_clear 36006%num 28347%num 36007%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,71)36006%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36007).
 have Clear36005:=actual_recognition_clear 36005%num 28098%num 36006%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,72)36005%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36006).
 have Clear36004:=actual_recognition_clear 36004%num 27790%num 36005%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,73)36004%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36005).
 have Clear36003:=actual_recognition_clear 36003%num 27562%num 36004%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,74)36003%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36004).
 have Clear36002:=actual_recognition_clear 36002%num 27167%num 36003%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,75)36002%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36003).
 have Clear36001:=actual_recognition_clear 36001%num 26844%num 36002%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,76)36001%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36002).
 have Clear36000:=actual_recognition_clear 36000%num 26832%num 36001%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,77)36000%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36001).
 have Clear35999:=actual_recognition_clear 35999%num 26816%num 36000%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,78)35999%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36000).
 have Clear35998:=actual_recognition_clear 35998%num 26805%num 35999%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,79)35998%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35999).
 have Clear35997:=actual_recognition_clear 35997%num 26790%num 35998%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,80)35997%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35998).
 have Clear35996:=actual_recognition_clear 35996%num 26736%num 35997%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,81)35996%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35997).
 have Clear35995:=actual_recognition_clear 35995%num 26682%num 35996%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,82)35995%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35996).
 have Clear35994:=actual_recognition_clear 35994%num 26604%num 35995%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,83)35994%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35995).
 have Clear35993:=actual_recognition_clear 35993%num 26510%num 35994%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,84)35993%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35994).
 have Clear35992:=actual_recognition_clear 35992%num 26383%num 35993%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,85)35992%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35993).
 have Clear35991:=actual_recognition_clear 35991%num 26351%num 35992%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,86)35991%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35992).
 have Clear35990:=actual_recognition_clear 35990%num 26257%num 35991%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,87)35990%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35991).
 have Clear35989:=actual_recognition_clear 35989%num 26176%num 35990%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,88)35989%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35990).
 have Clear35988:=actual_recognition_clear 35988%num 26061%num 35989%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,89)35988%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35989).
 have Clear35987:=actual_recognition_clear 35987%num 25944%num 35988%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,90)35987%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35988).
 have Clear35986:=actual_recognition_clear 35986%num 25830%num 35987%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,91)35986%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35987).
 have Clear35985:=actual_recognition_clear 35985%num 25755%num 35986%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,92)35985%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35986).
 have Clear35984:=actual_recognition_clear 35984%num 25679%num 35985%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,93)35984%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35985).
 have Clear35983:=actual_recognition_clear 35983%num 25536%num 35984%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,94)35983%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35984).
 have Clear35982:=actual_recognition_clear 35982%num 25391%num 35983%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,95)35982%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35983).
 have Clear35981:=actual_recognition_clear 35981%num 25246%num 35982%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,96)35981%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35982).
 have Clear35980:=actual_recognition_clear 35980%num 25100%num 35981%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,97)35980%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35981).
 have Clear35979:=actual_recognition_clear 35979%num 25087%num 35980%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,98)35979%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35980).
 have Clear35978:=actual_recognition_clear 35978%num 24778%num 35979%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,99)35978%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35979).
 have Clear35977:=actual_recognition_clear 35977%num 24549%num 35978%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,100)35977%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35978).
 have Clear35976:=actual_recognition_clear 35976%num 24204%num 35977%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,101)35976%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35977).
 have Clear35975:=actual_recognition_clear 35975%num 23905%num 35976%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,102)35975%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35976).
 have Clear35974:=actual_recognition_clear 35974%num 23817%num 35975%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,103)35974%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35975).
 have Clear35973:=actual_recognition_clear 35973%num 23665%num 35974%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,104)35973%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35974).
 have Clear35972:=actual_recognition_clear 35972%num 23511%num 35973%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,105)35972%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35973).
 have Clear35971:=actual_recognition_clear 35971%num 23433%num 35972%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,106)35971%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35972).
 have Clear35970:=actual_recognition_clear 35970%num 23352%num 35971%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,107)35970%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35971).
 have Clear35969:=actual_recognition_clear 35969%num 23269%num 35970%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,108)35969%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35970).
 have Clear35968:=actual_recognition_clear 35968%num 23191%num 35969%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,109)35968%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35969).
 have Clear35967:=actual_recognition_clear 35967%num 23094%num 35968%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,110)35967%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35968).
 have Clear35966:=actual_recognition_clear 35966%num 23013%num 35967%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,111)35966%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35967).
 have Clear35965:=actual_recognition_clear 35965%num 22919%num 35966%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,112)35965%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35966).
 have Clear35964:=actual_recognition_clear 35964%num 22838%num 35965%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,113)35964%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35965).
 have Clear35963:=actual_recognition_clear 35963%num 22754%num 35964%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,114)35963%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35964).
 have Clear35962:=actual_recognition_clear 35962%num 22654%num 35963%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,115)35962%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35963).
 have Clear35961:=actual_recognition_clear 35961%num 22568%num 35962%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,116)35961%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35962).
 have Clear35960:=actual_recognition_clear 35960%num 22472%num 35961%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,117)35960%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35961).
 have Clear35959:=actual_recognition_clear 35959%num 22386%num 35960%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,118)35959%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35960).
 have Clear35958:=actual_recognition_clear 35958%num 21070%num 35959%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,119)35958%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35959).
 have Clear35957:=actual_recognition_clear 35957%num 20870%num 35958%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,120)35957%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35958).
 have Clear35956:=actual_recognition_clear 35956%num 20863%num 35957%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,121)35956%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35957).
 have Clear35955:=actual_recognition_clear 35955%num 20856%num 35956%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,122)35955%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35956).
 have Clear35954:=actual_recognition_clear 35954%num 19917%num 35955%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,123)35954%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35955).
 have Clear35953:=actual_recognition_clear 35953%num 18992%num 35954%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,124)35953%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35954).
 have Clear35952:=actual_recognition_clear 35952%num 18066%num 35953%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,125)35952%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35953).
 have Clear35951:=actual_recognition_clear 35951%num 17133%num 35952%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,126)35951%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35952).
 have Clear35950:=actual_recognition_clear 35950%num 16207%num 35951%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,127)35950%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35951).
 have Clear35949:=actual_recognition_clear 35949%num 15276%num 35950%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(227,0)35949%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35950).
 have Clear35948:=actual_recognition_clear 35948%num 15269%num 35949%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(227,1)35948%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35949).
 have Gated:=NutProof.ReferenceMRecognition.ReferenceMRecognition.gated_clear view 35947%num 9772%num 35948%num ltac:(recmember)Clear35948.
 exact(NutProof.ReferenceMRecognition.ReferenceMRecognition.alias_clear view 22229%num 35947%num ltac:(recmember)Gated).
Qed.
Theorem jal_normal_control:
 is_zero(Store.acc 33018%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 33088%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\Store.acc 15241%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Active Success.
 have Recognized:=jal_recognized Active.
 have Exception:=ReferenceJALNormalException.ReferenceJALNormalException.selected_exception_clear view Active Success.
 have Clear22227:=NutProof.ReferenceMSequentialPC.ReferenceMSequentialPC.skip view 22227%num 22229%num (@Econst VarOrder.T(Fuint 1)[::true])(@Eref VarOrder.T 22228%num)Logic.eq_refl ltac:(member)Recognized ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact Exception).
 have Clear22226:=NutProof.ReferenceMSequentialPC.ReferenceMSequentialPC.gated_clear view 22226%num 9772%num 22227%num ltac:(member)Clear22227.
 have Clear:=NutProof.ReferenceMSequentialPC.ReferenceMSequentialPC.alias_clear view 14810%num 22226%num ltac:(member)Clear22226.
 have[Valid _]:=ReferenceJALInstructionFields.ReferenceJALInstructionFields.active_instruction view Active.
 have SetPC:=ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.jal_setpc_success view Active Success Clear Valid.
 have TFlag:=ReferenceMSetPCFlagType.ReferenceMSetPCFlagType.actual_type view.
 have[_ Flag]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.actual_node view 15241%num _ ltac:(member))Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Flag.
 cbn[LoFirrtl.type_of_fexpr]in Flag. rewrite TFlag SetPC in Flag.
 split;[exact Clear|exact Flag].
Qed.
Theorem jal_next_success:
 is_zero(Store.acc 33018%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 33088%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 9699%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then low 64(Store.acc 33122%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Active Success.
 have[Clear Flag]:=jal_normal_control Active Success.
 have[Valid _]:=ReferenceJALInstructionFields.ReferenceJALInstructionFields.active_instruction view Active.
 rewrite(ReferenceJumpExplicitPC.ReferenceJumpExplicitPC.jal_next_priority view Active)Valid Clear Flag Success.
 reflexivity.
Qed.
Theorem jalr_recognized:
 is_zero(Store.acc 32893%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 22229%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Active.
 have Clear36040:=actual_recognition_clear 36040%num 32893%num 36041%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,37)36040%num _ Logic.eq_refl Logic.eq_refl)(or_introl Active).
 have Clear36039:=actual_recognition_clear 36039%num 32868%num 36040%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,38)36039%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36040).
 have Clear36038:=actual_recognition_clear 36038%num 32843%num 36039%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,39)36038%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36039).
 have Clear36037:=actual_recognition_clear 36037%num 32818%num 36038%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,40)36037%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36038).
 have Clear36036:=actual_recognition_clear 36036%num 32793%num 36037%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,41)36036%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36037).
 have Clear36035:=actual_recognition_clear 36035%num 32768%num 36036%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,42)36035%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36036).
 have Clear36034:=actual_recognition_clear 36034%num 32743%num 36035%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,43)36034%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36035).
 have Clear36033:=actual_recognition_clear 36033%num 32400%num 36034%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,44)36033%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36034).
 have Clear36032:=actual_recognition_clear 36032%num 32041%num 36033%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,45)36032%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36033).
 have Clear36031:=actual_recognition_clear 36031%num 31682%num 36032%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,46)36031%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36032).
 have Clear36030:=actual_recognition_clear 36030%num 31377%num 36031%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,47)36030%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36031).
 have Clear36029:=actual_recognition_clear 36029%num 31021%num 36030%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,48)36029%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36030).
 have Clear36028:=actual_recognition_clear 36028%num 30795%num 36029%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,49)36028%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36029).
 have Clear36027:=actual_recognition_clear 36027%num 30547%num 36028%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,50)36027%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36028).
 have Clear36026:=actual_recognition_clear 36026%num 30298%num 36027%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,51)36026%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36027).
 have Clear36025:=actual_recognition_clear 36025%num 30289%num 36026%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,52)36025%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36026).
 have Clear36024:=actual_recognition_clear 36024%num 30276%num 36025%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,53)36024%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36025).
 have Clear36023:=actual_recognition_clear 36023%num 30269%num 36024%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,54)36023%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36024).
 have Clear36022:=actual_recognition_clear 36022%num 30189%num 36023%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,55)36022%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36023).
 have Clear36021:=actual_recognition_clear 36021%num 30114%num 36022%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,56)36021%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36022).
 have Clear36020:=actual_recognition_clear 36020%num 30039%num 36021%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,57)36020%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36021).
 have Clear36019:=actual_recognition_clear 36019%num 29962%num 36020%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,58)36019%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36020).
 have Clear36018:=actual_recognition_clear 36018%num 29881%num 36019%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,59)36018%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36019).
 have Clear36017:=actual_recognition_clear 36017%num 29801%num 36018%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,60)36017%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36018).
 have Clear36016:=actual_recognition_clear 36016%num 29719%num 36017%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,61)36016%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36017).
 have Clear36015:=actual_recognition_clear 36015%num 29641%num 36016%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,62)36015%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36016).
 have Clear36014:=actual_recognition_clear 36014%num 29563%num 36015%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,63)36014%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36015).
 have Clear36013:=actual_recognition_clear 36013%num 29483%num 36014%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,64)36013%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36014).
 have Clear36012:=actual_recognition_clear 36012%num 29398%num 36013%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,65)36012%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36013).
 have Clear36011:=actual_recognition_clear 36011%num 29314%num 36012%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,66)36011%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36012).
 have Clear36010:=actual_recognition_clear 36010%num 29230%num 36011%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,67)36010%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36011).
 have Clear36009:=actual_recognition_clear 36009%num 29145%num 36010%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,68)36009%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36010).
 have Clear36008:=actual_recognition_clear 36008%num 29060%num 36009%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,69)36008%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36009).
 have Clear36007:=actual_recognition_clear 36007%num 28704%num 36008%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,70)36007%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36008).
 have Clear36006:=actual_recognition_clear 36006%num 28347%num 36007%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,71)36006%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36007).
 have Clear36005:=actual_recognition_clear 36005%num 28098%num 36006%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,72)36005%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36006).
 have Clear36004:=actual_recognition_clear 36004%num 27790%num 36005%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,73)36004%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36005).
 have Clear36003:=actual_recognition_clear 36003%num 27562%num 36004%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,74)36003%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36004).
 have Clear36002:=actual_recognition_clear 36002%num 27167%num 36003%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,75)36002%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36003).
 have Clear36001:=actual_recognition_clear 36001%num 26844%num 36002%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,76)36001%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36002).
 have Clear36000:=actual_recognition_clear 36000%num 26832%num 36001%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,77)36000%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36001).
 have Clear35999:=actual_recognition_clear 35999%num 26816%num 36000%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,78)35999%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear36000).
 have Clear35998:=actual_recognition_clear 35998%num 26805%num 35999%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,79)35998%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35999).
 have Clear35997:=actual_recognition_clear 35997%num 26790%num 35998%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,80)35997%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35998).
 have Clear35996:=actual_recognition_clear 35996%num 26736%num 35997%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,81)35996%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35997).
 have Clear35995:=actual_recognition_clear 35995%num 26682%num 35996%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,82)35995%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35996).
 have Clear35994:=actual_recognition_clear 35994%num 26604%num 35995%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,83)35994%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35995).
 have Clear35993:=actual_recognition_clear 35993%num 26510%num 35994%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,84)35993%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35994).
 have Clear35992:=actual_recognition_clear 35992%num 26383%num 35993%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,85)35992%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35993).
 have Clear35991:=actual_recognition_clear 35991%num 26351%num 35992%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,86)35991%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35992).
 have Clear35990:=actual_recognition_clear 35990%num 26257%num 35991%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,87)35990%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35991).
 have Clear35989:=actual_recognition_clear 35989%num 26176%num 35990%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,88)35989%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35990).
 have Clear35988:=actual_recognition_clear 35988%num 26061%num 35989%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,89)35988%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35989).
 have Clear35987:=actual_recognition_clear 35987%num 25944%num 35988%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,90)35987%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35988).
 have Clear35986:=actual_recognition_clear 35986%num 25830%num 35987%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,91)35986%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35987).
 have Clear35985:=actual_recognition_clear 35985%num 25755%num 35986%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,92)35985%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35986).
 have Clear35984:=actual_recognition_clear 35984%num 25679%num 35985%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,93)35984%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35985).
 have Clear35983:=actual_recognition_clear 35983%num 25536%num 35984%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,94)35983%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35984).
 have Clear35982:=actual_recognition_clear 35982%num 25391%num 35983%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,95)35982%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35983).
 have Clear35981:=actual_recognition_clear 35981%num 25246%num 35982%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,96)35981%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35982).
 have Clear35980:=actual_recognition_clear 35980%num 25100%num 35981%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,97)35980%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35981).
 have Clear35979:=actual_recognition_clear 35979%num 25087%num 35980%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,98)35979%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35980).
 have Clear35978:=actual_recognition_clear 35978%num 24778%num 35979%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,99)35978%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35979).
 have Clear35977:=actual_recognition_clear 35977%num 24549%num 35978%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,100)35977%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35978).
 have Clear35976:=actual_recognition_clear 35976%num 24204%num 35977%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,101)35976%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35977).
 have Clear35975:=actual_recognition_clear 35975%num 23905%num 35976%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,102)35975%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35976).
 have Clear35974:=actual_recognition_clear 35974%num 23817%num 35975%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,103)35974%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35975).
 have Clear35973:=actual_recognition_clear 35973%num 23665%num 35974%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,104)35973%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35974).
 have Clear35972:=actual_recognition_clear 35972%num 23511%num 35973%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,105)35972%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35973).
 have Clear35971:=actual_recognition_clear 35971%num 23433%num 35972%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,106)35971%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35972).
 have Clear35970:=actual_recognition_clear 35970%num 23352%num 35971%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,107)35970%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35971).
 have Clear35969:=actual_recognition_clear 35969%num 23269%num 35970%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,108)35969%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35970).
 have Clear35968:=actual_recognition_clear 35968%num 23191%num 35969%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,109)35968%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35969).
 have Clear35967:=actual_recognition_clear 35967%num 23094%num 35968%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,110)35967%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35968).
 have Clear35966:=actual_recognition_clear 35966%num 23013%num 35967%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,111)35966%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35967).
 have Clear35965:=actual_recognition_clear 35965%num 22919%num 35966%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,112)35965%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35966).
 have Clear35964:=actual_recognition_clear 35964%num 22838%num 35965%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,113)35964%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35965).
 have Clear35963:=actual_recognition_clear 35963%num 22754%num 35964%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,114)35963%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35964).
 have Clear35962:=actual_recognition_clear 35962%num 22654%num 35963%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,115)35962%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35963).
 have Clear35961:=actual_recognition_clear 35961%num 22568%num 35962%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,116)35961%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35962).
 have Clear35960:=actual_recognition_clear 35960%num 22472%num 35961%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,117)35960%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35961).
 have Clear35959:=actual_recognition_clear 35959%num 22386%num 35960%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,118)35959%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35960).
 have Clear35958:=actual_recognition_clear 35958%num 21070%num 35959%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,119)35958%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35959).
 have Clear35957:=actual_recognition_clear 35957%num 20870%num 35958%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,120)35957%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35958).
 have Clear35956:=actual_recognition_clear 35956%num 20863%num 35957%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,121)35956%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35957).
 have Clear35955:=actual_recognition_clear 35955%num 20856%num 35956%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,122)35955%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35956).
 have Clear35954:=actual_recognition_clear 35954%num 19917%num 35955%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,123)35954%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35955).
 have Clear35953:=actual_recognition_clear 35953%num 18992%num 35954%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,124)35953%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35954).
 have Clear35952:=actual_recognition_clear 35952%num 18066%num 35953%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,125)35952%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35953).
 have Clear35951:=actual_recognition_clear 35951%num 17133%num 35952%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,126)35951%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35952).
 have Clear35950:=actual_recognition_clear 35950%num 16207%num 35951%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,127)35950%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35951).
 have Clear35949:=actual_recognition_clear 35949%num 15276%num 35950%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(227,0)35949%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35950).
 have Clear35948:=actual_recognition_clear 35948%num 15269%num 35949%num (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(227,1)35948%num _ Logic.eq_refl Logic.eq_refl)(or_intror Clear35949).
 have Gated:=NutProof.ReferenceMRecognition.ReferenceMRecognition.gated_clear view 35947%num 9772%num 35948%num ltac:(recmember)Clear35948.
 exact(NutProof.ReferenceMRecognition.ReferenceMRecognition.alias_clear view 22229%num 35947%num ltac:(recmember)Gated).
Qed.
Theorem jalr_normal_control:
 is_zero(Store.acc 32893%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 32968%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\Store.acc 15241%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Active Success.
 have Recognized:=jalr_recognized Active.
 have Exception:=ReferenceJALRNormalException.ReferenceJALRNormalException.selected_exception_clear view Active Success.
 have Clear22227:=NutProof.ReferenceMSequentialPC.ReferenceMSequentialPC.skip view 22227%num 22229%num (@Econst VarOrder.T(Fuint 1)[::true])(@Eref VarOrder.T 22228%num)Logic.eq_refl ltac:(member)Recognized ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact Exception).
 have Clear22226:=NutProof.ReferenceMSequentialPC.ReferenceMSequentialPC.gated_clear view 22226%num 9772%num 22227%num ltac:(member)Clear22227.
 have Clear:=NutProof.ReferenceMSequentialPC.ReferenceMSequentialPC.alias_clear view 14810%num 22226%num ltac:(member)Clear22226.
 have[Valid _]:=ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.active_instruction view Active.
 have SetPC:=ReferenceJumpSetPCControl.ReferenceJumpSetPCControl.jalr_setpc_success view Active Success Clear Valid.
 have TFlag:=ReferenceMSetPCFlagType.ReferenceMSetPCFlagType.actual_type view.
 have[_ Flag]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.actual_node view 15241%num _ ltac:(member))Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Flag.
 cbn[LoFirrtl.type_of_fexpr]in Flag. rewrite TFlag SetPC in Flag.
 split;[exact Clear|exact Flag].
Qed.
Theorem jalr_next_success:
 is_zero(Store.acc 32893%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 32968%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 9699%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then low 64(Store.acc 33002%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Active Success.
 have[Clear Flag]:=jalr_normal_control Active Success.
 have[Valid _]:=ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.active_instruction view Active.
 rewrite(ReferenceJumpExplicitPC.ReferenceJumpExplicitPC.jalr_next_priority view Active)Valid Clear Flag Success.
 reflexivity.
Qed.
End Actual.
Print Assumptions jalr_next_success.
End ReferenceJumpNormalPC.
