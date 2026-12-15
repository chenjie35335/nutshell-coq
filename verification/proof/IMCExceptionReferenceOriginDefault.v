From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ReferenceAddPathTypeMembers.
From NutProof Require ReferenceImmediateMuxSemantics ReferenceRFActiveEffectBindings.
From NutProof Require IMCExceptionReferenceOrigin.

Module IMCExceptionReferenceOriginDefault.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionReferenceOrigin.IMCExceptionReferenceOrigin.
Local Opaque Store.acc TE.vtyp.
Definition guards : seq VarOrder.T :=
[::15269%num;15276%num;16207%num;17133%num;18066%num;18992%num;19917%num;20856%num;20863%num;20870%num;21070%num;22386%num;22472%num;22568%num;22654%num;22754%num;22838%num;22919%num;23013%num;23094%num;23191%num;23269%num;23352%num;23433%num;23511%num;23665%num;23817%num;23905%num;24204%num;24549%num;24778%num;25087%num;25100%num;25246%num;25391%num;25536%num;25679%num;25755%num;25830%num;25944%num;26061%num;26176%num;26257%num;26351%num;26383%num;26510%num;26604%num;26682%num;26736%num;26790%num;26805%num;26816%num;26832%num;26844%num;27167%num;27562%num;27790%num;28098%num;28347%num;28704%num;29060%num;29145%num;29230%num;29314%num;29398%num;29483%num;29563%num;29641%num;29719%num;29801%num;29881%num;29962%num;30039%num;30114%num;30189%num;30269%num;30276%num;30289%num;30298%num;30547%num;30795%num;31021%num;31377%num;31682%num;32041%num;32400%num;32743%num;32768%num;32793%num;32818%num;32843%num;32868%num;32893%num;33018%num;33131%num;33211%num;33289%num;33367%num;33445%num;33522%num;33599%num;33676%num;33754%num;33834%num;33911%num;33982%num;34051%num;34128%num;34203%num;34278%num;34352%num;34426%num;34500%num;34575%num;34651%num].
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).
Local Notation equation := (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view).
Definition set_bit n b := TE.vtyp n te=Fuint 1 /\ Store.acc n s=[::b].
Lemma suppress position sink guard next b :
 reference_type_position_statement position=@Snode VarOrder.T sink
   (@Emux VarOrder.T (@Eref VarOrder.T guard) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T next)) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 set_bit next b -> set_bit sink (is_zero (Store.acc guard s) && b).
Proof.
 move=>Same Valid [T B]. have [U V]:=node_legacy _ _ _ _ _ _ _
   (equation position sink _ Same Valid) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V.
 cbn[LoFirrtl.type_of_fexpr] in U,V. rewrite T in U. rewrite T B in V.
 split; first exact U. rewrite V. by case:(is_zero (Store.acc guard s)); destruct b.
Qed.
Theorem no_handler :
 set_bit 35948%num (all (fun id=>is_zero (Store.acc id s)) guards).
Proof.
 have B36062:set_bit 36062%num (is_zero (Store.acc 34651%num s) && true).
 { have [U V]:=node_legacy _ _ _ _ _ _ _
     (equation (226,15) 36062%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
   rewrite value_mux value_ref !value_literal in V.
   split; first exact U. rewrite V. by case:(is_zero (Store.acc 34651%num s)). }
 have B36061:=suppress (226,16) 36061%num 34575%num 36062%num _ Logic.eq_refl Logic.eq_refl B36062.
 have B36060:=suppress (226,17) 36060%num 34500%num 36061%num _ Logic.eq_refl Logic.eq_refl B36061.
 have B36059:=suppress (226,18) 36059%num 34426%num 36060%num _ Logic.eq_refl Logic.eq_refl B36060.
 have B36058:=suppress (226,19) 36058%num 34352%num 36059%num _ Logic.eq_refl Logic.eq_refl B36059.
 have B36057:=suppress (226,20) 36057%num 34278%num 36058%num _ Logic.eq_refl Logic.eq_refl B36058.
 have B36056:=suppress (226,21) 36056%num 34203%num 36057%num _ Logic.eq_refl Logic.eq_refl B36057.
 have B36055:=suppress (226,22) 36055%num 34128%num 36056%num _ Logic.eq_refl Logic.eq_refl B36056.
 have B36054:=suppress (226,23) 36054%num 34051%num 36055%num _ Logic.eq_refl Logic.eq_refl B36055.
 have B36053:=suppress (226,24) 36053%num 33982%num 36054%num _ Logic.eq_refl Logic.eq_refl B36054.
 have B36052:=suppress (226,25) 36052%num 33911%num 36053%num _ Logic.eq_refl Logic.eq_refl B36053.
 have B36051:=suppress (226,26) 36051%num 33834%num 36052%num _ Logic.eq_refl Logic.eq_refl B36052.
 have B36050:=suppress (226,27) 36050%num 33754%num 36051%num _ Logic.eq_refl Logic.eq_refl B36051.
 have B36049:=suppress (226,28) 36049%num 33676%num 36050%num _ Logic.eq_refl Logic.eq_refl B36050.
 have B36048:=suppress (226,29) 36048%num 33599%num 36049%num _ Logic.eq_refl Logic.eq_refl B36049.
 have B36047:=suppress (226,30) 36047%num 33522%num 36048%num _ Logic.eq_refl Logic.eq_refl B36048.
 have B36046:=suppress (226,31) 36046%num 33445%num 36047%num _ Logic.eq_refl Logic.eq_refl B36047.
 have B36045:=suppress (226,32) 36045%num 33367%num 36046%num _ Logic.eq_refl Logic.eq_refl B36046.
 have B36044:=suppress (226,33) 36044%num 33289%num 36045%num _ Logic.eq_refl Logic.eq_refl B36045.
 have B36043:=suppress (226,34) 36043%num 33211%num 36044%num _ Logic.eq_refl Logic.eq_refl B36044.
 have B36042:=suppress (226,35) 36042%num 33131%num 36043%num _ Logic.eq_refl Logic.eq_refl B36043.
 have B36041:=suppress (226,36) 36041%num 33018%num 36042%num _ Logic.eq_refl Logic.eq_refl B36042.
 have B36040:=suppress (226,37) 36040%num 32893%num 36041%num _ Logic.eq_refl Logic.eq_refl B36041.
 have B36039:=suppress (226,38) 36039%num 32868%num 36040%num _ Logic.eq_refl Logic.eq_refl B36040.
 have B36038:=suppress (226,39) 36038%num 32843%num 36039%num _ Logic.eq_refl Logic.eq_refl B36039.
 have B36037:=suppress (226,40) 36037%num 32818%num 36038%num _ Logic.eq_refl Logic.eq_refl B36038.
 have B36036:=suppress (226,41) 36036%num 32793%num 36037%num _ Logic.eq_refl Logic.eq_refl B36037.
 have B36035:=suppress (226,42) 36035%num 32768%num 36036%num _ Logic.eq_refl Logic.eq_refl B36036.
 have B36034:=suppress (226,43) 36034%num 32743%num 36035%num _ Logic.eq_refl Logic.eq_refl B36035.
 have B36033:=suppress (226,44) 36033%num 32400%num 36034%num _ Logic.eq_refl Logic.eq_refl B36034.
 have B36032:=suppress (226,45) 36032%num 32041%num 36033%num _ Logic.eq_refl Logic.eq_refl B36033.
 have B36031:=suppress (226,46) 36031%num 31682%num 36032%num _ Logic.eq_refl Logic.eq_refl B36032.
 have B36030:=suppress (226,47) 36030%num 31377%num 36031%num _ Logic.eq_refl Logic.eq_refl B36031.
 have B36029:=suppress (226,48) 36029%num 31021%num 36030%num _ Logic.eq_refl Logic.eq_refl B36030.
 have B36028:=suppress (226,49) 36028%num 30795%num 36029%num _ Logic.eq_refl Logic.eq_refl B36029.
 have B36027:=suppress (226,50) 36027%num 30547%num 36028%num _ Logic.eq_refl Logic.eq_refl B36028.
 have B36026:=suppress (226,51) 36026%num 30298%num 36027%num _ Logic.eq_refl Logic.eq_refl B36027.
 have B36025:=suppress (226,52) 36025%num 30289%num 36026%num _ Logic.eq_refl Logic.eq_refl B36026.
 have B36024:=suppress (226,53) 36024%num 30276%num 36025%num _ Logic.eq_refl Logic.eq_refl B36025.
 have B36023:=suppress (226,54) 36023%num 30269%num 36024%num _ Logic.eq_refl Logic.eq_refl B36024.
 have B36022:=suppress (226,55) 36022%num 30189%num 36023%num _ Logic.eq_refl Logic.eq_refl B36023.
 have B36021:=suppress (226,56) 36021%num 30114%num 36022%num _ Logic.eq_refl Logic.eq_refl B36022.
 have B36020:=suppress (226,57) 36020%num 30039%num 36021%num _ Logic.eq_refl Logic.eq_refl B36021.
 have B36019:=suppress (226,58) 36019%num 29962%num 36020%num _ Logic.eq_refl Logic.eq_refl B36020.
 have B36018:=suppress (226,59) 36018%num 29881%num 36019%num _ Logic.eq_refl Logic.eq_refl B36019.
 have B36017:=suppress (226,60) 36017%num 29801%num 36018%num _ Logic.eq_refl Logic.eq_refl B36018.
 have B36016:=suppress (226,61) 36016%num 29719%num 36017%num _ Logic.eq_refl Logic.eq_refl B36017.
 have B36015:=suppress (226,62) 36015%num 29641%num 36016%num _ Logic.eq_refl Logic.eq_refl B36016.
 have B36014:=suppress (226,63) 36014%num 29563%num 36015%num _ Logic.eq_refl Logic.eq_refl B36015.
 have B36013:=suppress (226,64) 36013%num 29483%num 36014%num _ Logic.eq_refl Logic.eq_refl B36014.
 have B36012:=suppress (226,65) 36012%num 29398%num 36013%num _ Logic.eq_refl Logic.eq_refl B36013.
 have B36011:=suppress (226,66) 36011%num 29314%num 36012%num _ Logic.eq_refl Logic.eq_refl B36012.
 have B36010:=suppress (226,67) 36010%num 29230%num 36011%num _ Logic.eq_refl Logic.eq_refl B36011.
 have B36009:=suppress (226,68) 36009%num 29145%num 36010%num _ Logic.eq_refl Logic.eq_refl B36010.
 have B36008:=suppress (226,69) 36008%num 29060%num 36009%num _ Logic.eq_refl Logic.eq_refl B36009.
 have B36007:=suppress (226,70) 36007%num 28704%num 36008%num _ Logic.eq_refl Logic.eq_refl B36008.
 have B36006:=suppress (226,71) 36006%num 28347%num 36007%num _ Logic.eq_refl Logic.eq_refl B36007.
 have B36005:=suppress (226,72) 36005%num 28098%num 36006%num _ Logic.eq_refl Logic.eq_refl B36006.
 have B36004:=suppress (226,73) 36004%num 27790%num 36005%num _ Logic.eq_refl Logic.eq_refl B36005.
 have B36003:=suppress (226,74) 36003%num 27562%num 36004%num _ Logic.eq_refl Logic.eq_refl B36004.
 have B36002:=suppress (226,75) 36002%num 27167%num 36003%num _ Logic.eq_refl Logic.eq_refl B36003.
 have B36001:=suppress (226,76) 36001%num 26844%num 36002%num _ Logic.eq_refl Logic.eq_refl B36002.
 have B36000:=suppress (226,77) 36000%num 26832%num 36001%num _ Logic.eq_refl Logic.eq_refl B36001.
 have B35999:=suppress (226,78) 35999%num 26816%num 36000%num _ Logic.eq_refl Logic.eq_refl B36000.
 have B35998:=suppress (226,79) 35998%num 26805%num 35999%num _ Logic.eq_refl Logic.eq_refl B35999.
 have B35997:=suppress (226,80) 35997%num 26790%num 35998%num _ Logic.eq_refl Logic.eq_refl B35998.
 have B35996:=suppress (226,81) 35996%num 26736%num 35997%num _ Logic.eq_refl Logic.eq_refl B35997.
 have B35995:=suppress (226,82) 35995%num 26682%num 35996%num _ Logic.eq_refl Logic.eq_refl B35996.
 have B35994:=suppress (226,83) 35994%num 26604%num 35995%num _ Logic.eq_refl Logic.eq_refl B35995.
 have B35993:=suppress (226,84) 35993%num 26510%num 35994%num _ Logic.eq_refl Logic.eq_refl B35994.
 have B35992:=suppress (226,85) 35992%num 26383%num 35993%num _ Logic.eq_refl Logic.eq_refl B35993.
 have B35991:=suppress (226,86) 35991%num 26351%num 35992%num _ Logic.eq_refl Logic.eq_refl B35992.
 have B35990:=suppress (226,87) 35990%num 26257%num 35991%num _ Logic.eq_refl Logic.eq_refl B35991.
 have B35989:=suppress (226,88) 35989%num 26176%num 35990%num _ Logic.eq_refl Logic.eq_refl B35990.
 have B35988:=suppress (226,89) 35988%num 26061%num 35989%num _ Logic.eq_refl Logic.eq_refl B35989.
 have B35987:=suppress (226,90) 35987%num 25944%num 35988%num _ Logic.eq_refl Logic.eq_refl B35988.
 have B35986:=suppress (226,91) 35986%num 25830%num 35987%num _ Logic.eq_refl Logic.eq_refl B35987.
 have B35985:=suppress (226,92) 35985%num 25755%num 35986%num _ Logic.eq_refl Logic.eq_refl B35986.
 have B35984:=suppress (226,93) 35984%num 25679%num 35985%num _ Logic.eq_refl Logic.eq_refl B35985.
 have B35983:=suppress (226,94) 35983%num 25536%num 35984%num _ Logic.eq_refl Logic.eq_refl B35984.
 have B35982:=suppress (226,95) 35982%num 25391%num 35983%num _ Logic.eq_refl Logic.eq_refl B35983.
 have B35981:=suppress (226,96) 35981%num 25246%num 35982%num _ Logic.eq_refl Logic.eq_refl B35982.
 have B35980:=suppress (226,97) 35980%num 25100%num 35981%num _ Logic.eq_refl Logic.eq_refl B35981.
 have B35979:=suppress (226,98) 35979%num 25087%num 35980%num _ Logic.eq_refl Logic.eq_refl B35980.
 have B35978:=suppress (226,99) 35978%num 24778%num 35979%num _ Logic.eq_refl Logic.eq_refl B35979.
 have B35977:=suppress (226,100) 35977%num 24549%num 35978%num _ Logic.eq_refl Logic.eq_refl B35978.
 have B35976:=suppress (226,101) 35976%num 24204%num 35977%num _ Logic.eq_refl Logic.eq_refl B35977.
 have B35975:=suppress (226,102) 35975%num 23905%num 35976%num _ Logic.eq_refl Logic.eq_refl B35976.
 have B35974:=suppress (226,103) 35974%num 23817%num 35975%num _ Logic.eq_refl Logic.eq_refl B35975.
 have B35973:=suppress (226,104) 35973%num 23665%num 35974%num _ Logic.eq_refl Logic.eq_refl B35974.
 have B35972:=suppress (226,105) 35972%num 23511%num 35973%num _ Logic.eq_refl Logic.eq_refl B35973.
 have B35971:=suppress (226,106) 35971%num 23433%num 35972%num _ Logic.eq_refl Logic.eq_refl B35972.
 have B35970:=suppress (226,107) 35970%num 23352%num 35971%num _ Logic.eq_refl Logic.eq_refl B35971.
 have B35969:=suppress (226,108) 35969%num 23269%num 35970%num _ Logic.eq_refl Logic.eq_refl B35970.
 have B35968:=suppress (226,109) 35968%num 23191%num 35969%num _ Logic.eq_refl Logic.eq_refl B35969.
 have B35967:=suppress (226,110) 35967%num 23094%num 35968%num _ Logic.eq_refl Logic.eq_refl B35968.
 have B35966:=suppress (226,111) 35966%num 23013%num 35967%num _ Logic.eq_refl Logic.eq_refl B35967.
 have B35965:=suppress (226,112) 35965%num 22919%num 35966%num _ Logic.eq_refl Logic.eq_refl B35966.
 have B35964:=suppress (226,113) 35964%num 22838%num 35965%num _ Logic.eq_refl Logic.eq_refl B35965.
 have B35963:=suppress (226,114) 35963%num 22754%num 35964%num _ Logic.eq_refl Logic.eq_refl B35964.
 have B35962:=suppress (226,115) 35962%num 22654%num 35963%num _ Logic.eq_refl Logic.eq_refl B35963.
 have B35961:=suppress (226,116) 35961%num 22568%num 35962%num _ Logic.eq_refl Logic.eq_refl B35962.
 have B35960:=suppress (226,117) 35960%num 22472%num 35961%num _ Logic.eq_refl Logic.eq_refl B35961.
 have B35959:=suppress (226,118) 35959%num 22386%num 35960%num _ Logic.eq_refl Logic.eq_refl B35960.
 have B35958:=suppress (226,119) 35958%num 21070%num 35959%num _ Logic.eq_refl Logic.eq_refl B35959.
 have B35957:=suppress (226,120) 35957%num 20870%num 35958%num _ Logic.eq_refl Logic.eq_refl B35958.
 have B35956:=suppress (226,121) 35956%num 20863%num 35957%num _ Logic.eq_refl Logic.eq_refl B35957.
 have B35955:=suppress (226,122) 35955%num 20856%num 35956%num _ Logic.eq_refl Logic.eq_refl B35956.
 have B35954:=suppress (226,123) 35954%num 19917%num 35955%num _ Logic.eq_refl Logic.eq_refl B35955.
 have B35953:=suppress (226,124) 35953%num 18992%num 35954%num _ Logic.eq_refl Logic.eq_refl B35954.
 have B35952:=suppress (226,125) 35952%num 18066%num 35953%num _ Logic.eq_refl Logic.eq_refl B35953.
 have B35951:=suppress (226,126) 35951%num 17133%num 35952%num _ Logic.eq_refl Logic.eq_refl B35952.
 have B35950:=suppress (226,127) 35950%num 16207%num 35951%num _ Logic.eq_refl Logic.eq_refl B35951.
 have B35949:=suppress (227,0) 35949%num 15276%num 35950%num _ Logic.eq_refl Logic.eq_refl B35950.
 have B35948:=suppress (227,1) 35948%num 15269%num 35949%num _ Logic.eq_refl Logic.eq_refl B35949.
 exact B35948.
Qed.

(* The valid gate is part of the default signal, before event selection. *)
Theorem default_exact :
 default_event view = (enabled s 9772%num && all (fun id=>is_zero (Store.acc id s)) guards).
Proof.
 have [T B]:=no_handler.
 have [U V]:=node_legacy _ _ _ _ _ _ _
   (equation (227,2) 35947%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 have [_ W]:=node_legacy _ _ _ _ _ _ _
   (equation (227,3) 22229%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in V. cbn[LoFirrtl.type_of_fexpr] in U,V.
 rewrite T in U. rewrite T B in V. change (TE.vtyp 35947%num te=Fuint 1) in U.
 rewrite value_ref in W. cbn[LoFirrtl.type_of_fexpr] in W. rewrite U V in W.
 rewrite /default_event /enabled W.
 case:(is_zero (Store.acc 9772%num s));
 case:(all (fun id=>is_zero (Store.acc id s)) guards); reflexivity.
Qed.
Theorem active_default :
 is_zero (Store.acc 9772%num s)=false ->
 (is_zero (Store.acc 22229%num s)=false <->
  forall id,List.In id guards -> is_zero (Store.acc id s)=true).
Proof.
 move=>V. have E:=default_exact. rewrite /default_event /enabled V in E.
 split.
 - move=>Active id In. rewrite Active in E.
   change (true=all (fun id=>is_zero (Store.acc id s)) guards) in E.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (Logic.eq_sym E) In).
 - move=>All.
   have H:all (fun id=>is_zero (Store.acc id s)) guards=true.
   { apply/allP. move=>id In. exact (All id (listed _ _ In)). }
   rewrite H in E. by case:(is_zero (Store.acc 22229%num s)) in E|-*.
Qed.
End Actual.
Print Assumptions no_handler.
Print Assumptions default_exact.
Print Assumptions active_default.
End IMCExceptionReferenceOriginDefault.
