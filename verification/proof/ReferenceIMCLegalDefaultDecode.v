From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers TypeFlowCertificates LoExpressionFacts.
From NutProof Require ReferenceBitwiseImmediateI ReferenceImmediateMuxSemantics ReferenceRFActiveEffectBindings ReferenceRFSharedTypeCertificates ReferenceBranchNoExceptionPC ReferenceBitwiseGuardExclusion ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module ReferenceIMCLegalDefaultDecode.
Definition guards:seq VarOrder.T:=[::15269%num;15276%num;16207%num;17133%num;18066%num;18992%num;19917%num;20856%num;20863%num;20870%num;21070%num;22386%num;22472%num;22568%num;22654%num;22754%num;22838%num;22919%num;23013%num;23094%num;23191%num;23269%num;23352%num;23433%num;23511%num;23665%num;23817%num;23905%num;24204%num;24549%num;24778%num;25087%num;25100%num;25246%num;25391%num;25536%num;25679%num;25755%num;25830%num;25944%num;26061%num;26176%num;26257%num;26351%num;26383%num;26510%num;26604%num;26682%num;26736%num;26790%num;26805%num;26816%num;26832%num;26844%num;27167%num;27562%num;27790%num;28098%num;28347%num;28704%num;29060%num;29145%num;29230%num;29314%num;29398%num;29483%num;29563%num;29641%num;29719%num;29801%num;29881%num;29962%num;30039%num;30114%num;30189%num;30269%num;30276%num;30289%num;30298%num;30547%num;30795%num;31021%num;31377%num;31682%num;32041%num;32400%num;32743%num;32768%num;32793%num;32818%num;32843%num;32868%num;32893%num;33018%num;33131%num;33211%num;33289%num;33367%num;33445%num;33522%num;33599%num;33676%num;33754%num;33834%num;33911%num;33982%num;34051%num;34128%num;34203%num;34278%num;34352%num;34426%num;34500%num;34575%num;34651%num].
Definition positions:seq(nat*nat):=[::(226,15);(226,16);(226,17);(226,18);(226,19);(226,20);(226,21);(226,22);(226,23);(226,24);(226,25);(226,26);(226,27);(226,28);(226,29);(226,30);(226,31);(226,32);(226,33);(226,34);(226,35);(226,36);(226,37);(226,38);(226,39);(226,40);(226,41);(226,42);(226,43);(226,44);(226,45);(226,46);(226,47);(226,48);(226,49);(226,50);(226,51);(226,52);(226,53);(226,54);(226,55);(226,56);(226,57);(226,58);(226,59);(226,60);(226,61);(226,62);(226,63);(226,64);(226,65);(226,66);(226,67);(226,68);(226,69);(226,70);(226,71);(226,72);(226,73);(226,74);(226,75);(226,76);(226,77);(226,78);(226,79);(226,80);(226,81);(226,82);(226,83);(226,84);(226,85);(226,86);(226,87);(226,88);(226,89);(226,90);(226,91);(226,92);(226,93);(226,94);(226,95);(226,96);(226,97);(226,98);(226,99);(226,100);(226,101);(226,102);(226,103);(226,104);(226,105);(226,106);(226,107);(226,108);(226,109);(226,110);(226,111);(226,112);(226,113);(226,114);(226,115);(226,116);(226,117);(226,118);(226,119);(226,120);(226,121);(226,122);(226,123);(226,124);(226,125);(226,126);(226,127);(227,0);(227,1);(227,2);(227,3)].
Definition nodes:=map reference_type_position_statement positions.
Definition targets:seq VarOrder.T:=[::35948%num;35949%num;35950%num;35951%num;35952%num;35953%num;35954%num;35955%num;35956%num;35957%num;35958%num;35959%num;35960%num;35961%num;35962%num;35963%num;35964%num;35965%num;35966%num;35967%num;35968%num;35969%num;35970%num;35971%num;35972%num;35973%num;35974%num;35975%num;35976%num;35977%num;35978%num;35979%num;35980%num;35981%num;35982%num;35983%num;35984%num;35985%num;35986%num;35987%num;35988%num;35989%num;35990%num;35991%num;35992%num;35993%num;35994%num;35995%num;35996%num;35997%num;35998%num;35999%num;36000%num;36001%num;36002%num;36003%num;36004%num;36005%num;36006%num;36007%num;36008%num;36009%num;36010%num;36011%num;36012%num;36013%num;36014%num;36015%num;36016%num;36017%num;36018%num;36019%num;36020%num;36021%num;36022%num;36023%num;36024%num;36025%num;36026%num;36027%num;36028%num;36029%num;36030%num;36031%num;36032%num;36033%num;36034%num;36035%num;36036%num;36037%num;36038%num;36039%num;36040%num;36041%num;36042%num;36043%num;36044%num;36045%num;36046%num;36047%num;36048%num;36049%num;36050%num;36051%num;36052%num;36053%num;36054%num;36055%num;36056%num;36057%num;36058%num;36059%num;36060%num;36061%num;36062%num;35947%num;22229%num].
Lemma valid:all ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma tags:all reference_type_is_node nodes=true.
Proof. vm_compute;reflexivity. Qed.
Lemma types:check_type_targets targets(Fuint 1)(propagate_node_types nodes(frontier_type_table[::]))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma member st:List.In st nodes ->List.In st lo_module_0_stmts.
Proof.
 move=>InNodes. unfold nodes in InNodes. apply List.in_map_iff in InNodes as[pos[Same Member]]. subst st.
 exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member pos(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ valid Member)).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp nodes.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type1 id:id \in targets ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 move=>Member. apply(checked_type_targets_sound[::]nodes targets(Fuint 1)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - constructor.
 - apply(formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)nodes).
   apply List.Forall_forall. move=>st InNodes.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags InNodes.
   have Actual:=member st InNodes. destruct st;try discriminate Tag.
   apply(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply type_source_snode_pending. exact Actual.
 - exact types.
 - exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member).
Qed.
Lemma inactive_false position sink guard next:
 reference_type_position_statement position=@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T next)) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp next(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc next(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Same Valid Next Zero.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view position sink _ Same Valid)Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Next Zero in Value.
 change(Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(zext 0(Store.acc next(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 by rewrite zext0 in Value.
Qed.
Theorem no_handler_defaults:
 (forall id,List.In id guards ->is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view))=true) ->
 Store.acc 35948%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof. move=>Zero.
 have Z34651:=Zero 34651%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 34651%num guards Logic.eq_refl).
 have[_ V36062]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(226,15)36062%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V36062. rewrite Z34651 in V36062. change(Store.acc 36062%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36062.
 have Z34575:=Zero 34575%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 34575%num guards Logic.eq_refl).
 have V36061:=inactive_false(226,16)36061%num 34575%num 36062%num Logic.eq_refl Logic.eq_refl(type1 36062%num Logic.eq_refl)Z34575. rewrite V36062 in V36061. change(Store.acc 36061%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36061.
 have Z34500:=Zero 34500%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 34500%num guards Logic.eq_refl).
 have V36060:=inactive_false(226,17)36060%num 34500%num 36061%num Logic.eq_refl Logic.eq_refl(type1 36061%num Logic.eq_refl)Z34500. rewrite V36061 in V36060. change(Store.acc 36060%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36060.
 have Z34426:=Zero 34426%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 34426%num guards Logic.eq_refl).
 have V36059:=inactive_false(226,18)36059%num 34426%num 36060%num Logic.eq_refl Logic.eq_refl(type1 36060%num Logic.eq_refl)Z34426. rewrite V36060 in V36059. change(Store.acc 36059%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36059.
 have Z34352:=Zero 34352%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 34352%num guards Logic.eq_refl).
 have V36058:=inactive_false(226,19)36058%num 34352%num 36059%num Logic.eq_refl Logic.eq_refl(type1 36059%num Logic.eq_refl)Z34352. rewrite V36059 in V36058. change(Store.acc 36058%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36058.
 have Z34278:=Zero 34278%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 34278%num guards Logic.eq_refl).
 have V36057:=inactive_false(226,20)36057%num 34278%num 36058%num Logic.eq_refl Logic.eq_refl(type1 36058%num Logic.eq_refl)Z34278. rewrite V36058 in V36057. change(Store.acc 36057%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36057.
 have Z34203:=Zero 34203%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 34203%num guards Logic.eq_refl).
 have V36056:=inactive_false(226,21)36056%num 34203%num 36057%num Logic.eq_refl Logic.eq_refl(type1 36057%num Logic.eq_refl)Z34203. rewrite V36057 in V36056. change(Store.acc 36056%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36056.
 have Z34128:=Zero 34128%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 34128%num guards Logic.eq_refl).
 have V36055:=inactive_false(226,22)36055%num 34128%num 36056%num Logic.eq_refl Logic.eq_refl(type1 36056%num Logic.eq_refl)Z34128. rewrite V36056 in V36055. change(Store.acc 36055%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36055.
 have Z34051:=Zero 34051%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 34051%num guards Logic.eq_refl).
 have V36054:=inactive_false(226,23)36054%num 34051%num 36055%num Logic.eq_refl Logic.eq_refl(type1 36055%num Logic.eq_refl)Z34051. rewrite V36055 in V36054. change(Store.acc 36054%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36054.
 have Z33982:=Zero 33982%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 33982%num guards Logic.eq_refl).
 have V36053:=inactive_false(226,24)36053%num 33982%num 36054%num Logic.eq_refl Logic.eq_refl(type1 36054%num Logic.eq_refl)Z33982. rewrite V36054 in V36053. change(Store.acc 36053%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36053.
 have Z33911:=Zero 33911%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 33911%num guards Logic.eq_refl).
 have V36052:=inactive_false(226,25)36052%num 33911%num 36053%num Logic.eq_refl Logic.eq_refl(type1 36053%num Logic.eq_refl)Z33911. rewrite V36053 in V36052. change(Store.acc 36052%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36052.
 have Z33834:=Zero 33834%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 33834%num guards Logic.eq_refl).
 have V36051:=inactive_false(226,26)36051%num 33834%num 36052%num Logic.eq_refl Logic.eq_refl(type1 36052%num Logic.eq_refl)Z33834. rewrite V36052 in V36051. change(Store.acc 36051%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36051.
 have Z33754:=Zero 33754%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 33754%num guards Logic.eq_refl).
 have V36050:=inactive_false(226,27)36050%num 33754%num 36051%num Logic.eq_refl Logic.eq_refl(type1 36051%num Logic.eq_refl)Z33754. rewrite V36051 in V36050. change(Store.acc 36050%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36050.
 have Z33676:=Zero 33676%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 33676%num guards Logic.eq_refl).
 have V36049:=inactive_false(226,28)36049%num 33676%num 36050%num Logic.eq_refl Logic.eq_refl(type1 36050%num Logic.eq_refl)Z33676. rewrite V36050 in V36049. change(Store.acc 36049%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36049.
 have Z33599:=Zero 33599%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 33599%num guards Logic.eq_refl).
 have V36048:=inactive_false(226,29)36048%num 33599%num 36049%num Logic.eq_refl Logic.eq_refl(type1 36049%num Logic.eq_refl)Z33599. rewrite V36049 in V36048. change(Store.acc 36048%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36048.
 have Z33522:=Zero 33522%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 33522%num guards Logic.eq_refl).
 have V36047:=inactive_false(226,30)36047%num 33522%num 36048%num Logic.eq_refl Logic.eq_refl(type1 36048%num Logic.eq_refl)Z33522. rewrite V36048 in V36047. change(Store.acc 36047%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36047.
 have Z33445:=Zero 33445%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 33445%num guards Logic.eq_refl).
 have V36046:=inactive_false(226,31)36046%num 33445%num 36047%num Logic.eq_refl Logic.eq_refl(type1 36047%num Logic.eq_refl)Z33445. rewrite V36047 in V36046. change(Store.acc 36046%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36046.
 have Z33367:=Zero 33367%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 33367%num guards Logic.eq_refl).
 have V36045:=inactive_false(226,32)36045%num 33367%num 36046%num Logic.eq_refl Logic.eq_refl(type1 36046%num Logic.eq_refl)Z33367. rewrite V36046 in V36045. change(Store.acc 36045%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36045.
 have Z33289:=Zero 33289%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 33289%num guards Logic.eq_refl).
 have V36044:=inactive_false(226,33)36044%num 33289%num 36045%num Logic.eq_refl Logic.eq_refl(type1 36045%num Logic.eq_refl)Z33289. rewrite V36045 in V36044. change(Store.acc 36044%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36044.
 have Z33211:=Zero 33211%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 33211%num guards Logic.eq_refl).
 have V36043:=inactive_false(226,34)36043%num 33211%num 36044%num Logic.eq_refl Logic.eq_refl(type1 36044%num Logic.eq_refl)Z33211. rewrite V36044 in V36043. change(Store.acc 36043%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36043.
 have Z33131:=Zero 33131%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 33131%num guards Logic.eq_refl).
 have V36042:=inactive_false(226,35)36042%num 33131%num 36043%num Logic.eq_refl Logic.eq_refl(type1 36043%num Logic.eq_refl)Z33131. rewrite V36043 in V36042. change(Store.acc 36042%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36042.
 have Z33018:=Zero 33018%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 33018%num guards Logic.eq_refl).
 have V36041:=inactive_false(226,36)36041%num 33018%num 36042%num Logic.eq_refl Logic.eq_refl(type1 36042%num Logic.eq_refl)Z33018. rewrite V36042 in V36041. change(Store.acc 36041%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36041.
 have Z32893:=Zero 32893%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 32893%num guards Logic.eq_refl).
 have V36040:=inactive_false(226,37)36040%num 32893%num 36041%num Logic.eq_refl Logic.eq_refl(type1 36041%num Logic.eq_refl)Z32893. rewrite V36041 in V36040. change(Store.acc 36040%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36040.
 have Z32868:=Zero 32868%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 32868%num guards Logic.eq_refl).
 have V36039:=inactive_false(226,38)36039%num 32868%num 36040%num Logic.eq_refl Logic.eq_refl(type1 36040%num Logic.eq_refl)Z32868. rewrite V36040 in V36039. change(Store.acc 36039%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36039.
 have Z32843:=Zero 32843%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 32843%num guards Logic.eq_refl).
 have V36038:=inactive_false(226,39)36038%num 32843%num 36039%num Logic.eq_refl Logic.eq_refl(type1 36039%num Logic.eq_refl)Z32843. rewrite V36039 in V36038. change(Store.acc 36038%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36038.
 have Z32818:=Zero 32818%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 32818%num guards Logic.eq_refl).
 have V36037:=inactive_false(226,40)36037%num 32818%num 36038%num Logic.eq_refl Logic.eq_refl(type1 36038%num Logic.eq_refl)Z32818. rewrite V36038 in V36037. change(Store.acc 36037%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36037.
 have Z32793:=Zero 32793%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 32793%num guards Logic.eq_refl).
 have V36036:=inactive_false(226,41)36036%num 32793%num 36037%num Logic.eq_refl Logic.eq_refl(type1 36037%num Logic.eq_refl)Z32793. rewrite V36037 in V36036. change(Store.acc 36036%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36036.
 have Z32768:=Zero 32768%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 32768%num guards Logic.eq_refl).
 have V36035:=inactive_false(226,42)36035%num 32768%num 36036%num Logic.eq_refl Logic.eq_refl(type1 36036%num Logic.eq_refl)Z32768. rewrite V36036 in V36035. change(Store.acc 36035%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36035.
 have Z32743:=Zero 32743%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 32743%num guards Logic.eq_refl).
 have V36034:=inactive_false(226,43)36034%num 32743%num 36035%num Logic.eq_refl Logic.eq_refl(type1 36035%num Logic.eq_refl)Z32743. rewrite V36035 in V36034. change(Store.acc 36034%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36034.
 have Z32400:=Zero 32400%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 32400%num guards Logic.eq_refl).
 have V36033:=inactive_false(226,44)36033%num 32400%num 36034%num Logic.eq_refl Logic.eq_refl(type1 36034%num Logic.eq_refl)Z32400. rewrite V36034 in V36033. change(Store.acc 36033%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36033.
 have Z32041:=Zero 32041%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 32041%num guards Logic.eq_refl).
 have V36032:=inactive_false(226,45)36032%num 32041%num 36033%num Logic.eq_refl Logic.eq_refl(type1 36033%num Logic.eq_refl)Z32041. rewrite V36033 in V36032. change(Store.acc 36032%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36032.
 have Z31682:=Zero 31682%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 31682%num guards Logic.eq_refl).
 have V36031:=inactive_false(226,46)36031%num 31682%num 36032%num Logic.eq_refl Logic.eq_refl(type1 36032%num Logic.eq_refl)Z31682. rewrite V36032 in V36031. change(Store.acc 36031%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36031.
 have Z31377:=Zero 31377%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 31377%num guards Logic.eq_refl).
 have V36030:=inactive_false(226,47)36030%num 31377%num 36031%num Logic.eq_refl Logic.eq_refl(type1 36031%num Logic.eq_refl)Z31377. rewrite V36031 in V36030. change(Store.acc 36030%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36030.
 have Z31021:=Zero 31021%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 31021%num guards Logic.eq_refl).
 have V36029:=inactive_false(226,48)36029%num 31021%num 36030%num Logic.eq_refl Logic.eq_refl(type1 36030%num Logic.eq_refl)Z31021. rewrite V36030 in V36029. change(Store.acc 36029%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36029.
 have Z30795:=Zero 30795%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 30795%num guards Logic.eq_refl).
 have V36028:=inactive_false(226,49)36028%num 30795%num 36029%num Logic.eq_refl Logic.eq_refl(type1 36029%num Logic.eq_refl)Z30795. rewrite V36029 in V36028. change(Store.acc 36028%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36028.
 have Z30547:=Zero 30547%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 30547%num guards Logic.eq_refl).
 have V36027:=inactive_false(226,50)36027%num 30547%num 36028%num Logic.eq_refl Logic.eq_refl(type1 36028%num Logic.eq_refl)Z30547. rewrite V36028 in V36027. change(Store.acc 36027%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36027.
 have Z30298:=Zero 30298%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 30298%num guards Logic.eq_refl).
 have V36026:=inactive_false(226,51)36026%num 30298%num 36027%num Logic.eq_refl Logic.eq_refl(type1 36027%num Logic.eq_refl)Z30298. rewrite V36027 in V36026. change(Store.acc 36026%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36026.
 have Z30289:=Zero 30289%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 30289%num guards Logic.eq_refl).
 have V36025:=inactive_false(226,52)36025%num 30289%num 36026%num Logic.eq_refl Logic.eq_refl(type1 36026%num Logic.eq_refl)Z30289. rewrite V36026 in V36025. change(Store.acc 36025%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36025.
 have Z30276:=Zero 30276%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 30276%num guards Logic.eq_refl).
 have V36024:=inactive_false(226,53)36024%num 30276%num 36025%num Logic.eq_refl Logic.eq_refl(type1 36025%num Logic.eq_refl)Z30276. rewrite V36025 in V36024. change(Store.acc 36024%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36024.
 have Z30269:=Zero 30269%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 30269%num guards Logic.eq_refl).
 have V36023:=inactive_false(226,54)36023%num 30269%num 36024%num Logic.eq_refl Logic.eq_refl(type1 36024%num Logic.eq_refl)Z30269. rewrite V36024 in V36023. change(Store.acc 36023%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36023.
 have Z30189:=Zero 30189%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 30189%num guards Logic.eq_refl).
 have V36022:=inactive_false(226,55)36022%num 30189%num 36023%num Logic.eq_refl Logic.eq_refl(type1 36023%num Logic.eq_refl)Z30189. rewrite V36023 in V36022. change(Store.acc 36022%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36022.
 have Z30114:=Zero 30114%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 30114%num guards Logic.eq_refl).
 have V36021:=inactive_false(226,56)36021%num 30114%num 36022%num Logic.eq_refl Logic.eq_refl(type1 36022%num Logic.eq_refl)Z30114. rewrite V36022 in V36021. change(Store.acc 36021%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36021.
 have Z30039:=Zero 30039%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 30039%num guards Logic.eq_refl).
 have V36020:=inactive_false(226,57)36020%num 30039%num 36021%num Logic.eq_refl Logic.eq_refl(type1 36021%num Logic.eq_refl)Z30039. rewrite V36021 in V36020. change(Store.acc 36020%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36020.
 have Z29962:=Zero 29962%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 29962%num guards Logic.eq_refl).
 have V36019:=inactive_false(226,58)36019%num 29962%num 36020%num Logic.eq_refl Logic.eq_refl(type1 36020%num Logic.eq_refl)Z29962. rewrite V36020 in V36019. change(Store.acc 36019%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36019.
 have Z29881:=Zero 29881%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 29881%num guards Logic.eq_refl).
 have V36018:=inactive_false(226,59)36018%num 29881%num 36019%num Logic.eq_refl Logic.eq_refl(type1 36019%num Logic.eq_refl)Z29881. rewrite V36019 in V36018. change(Store.acc 36018%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36018.
 have Z29801:=Zero 29801%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 29801%num guards Logic.eq_refl).
 have V36017:=inactive_false(226,60)36017%num 29801%num 36018%num Logic.eq_refl Logic.eq_refl(type1 36018%num Logic.eq_refl)Z29801. rewrite V36018 in V36017. change(Store.acc 36017%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36017.
 have Z29719:=Zero 29719%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 29719%num guards Logic.eq_refl).
 have V36016:=inactive_false(226,61)36016%num 29719%num 36017%num Logic.eq_refl Logic.eq_refl(type1 36017%num Logic.eq_refl)Z29719. rewrite V36017 in V36016. change(Store.acc 36016%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36016.
 have Z29641:=Zero 29641%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 29641%num guards Logic.eq_refl).
 have V36015:=inactive_false(226,62)36015%num 29641%num 36016%num Logic.eq_refl Logic.eq_refl(type1 36016%num Logic.eq_refl)Z29641. rewrite V36016 in V36015. change(Store.acc 36015%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36015.
 have Z29563:=Zero 29563%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 29563%num guards Logic.eq_refl).
 have V36014:=inactive_false(226,63)36014%num 29563%num 36015%num Logic.eq_refl Logic.eq_refl(type1 36015%num Logic.eq_refl)Z29563. rewrite V36015 in V36014. change(Store.acc 36014%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36014.
 have Z29483:=Zero 29483%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 29483%num guards Logic.eq_refl).
 have V36013:=inactive_false(226,64)36013%num 29483%num 36014%num Logic.eq_refl Logic.eq_refl(type1 36014%num Logic.eq_refl)Z29483. rewrite V36014 in V36013. change(Store.acc 36013%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36013.
 have Z29398:=Zero 29398%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 29398%num guards Logic.eq_refl).
 have V36012:=inactive_false(226,65)36012%num 29398%num 36013%num Logic.eq_refl Logic.eq_refl(type1 36013%num Logic.eq_refl)Z29398. rewrite V36013 in V36012. change(Store.acc 36012%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36012.
 have Z29314:=Zero 29314%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 29314%num guards Logic.eq_refl).
 have V36011:=inactive_false(226,66)36011%num 29314%num 36012%num Logic.eq_refl Logic.eq_refl(type1 36012%num Logic.eq_refl)Z29314. rewrite V36012 in V36011. change(Store.acc 36011%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36011.
 have Z29230:=Zero 29230%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 29230%num guards Logic.eq_refl).
 have V36010:=inactive_false(226,67)36010%num 29230%num 36011%num Logic.eq_refl Logic.eq_refl(type1 36011%num Logic.eq_refl)Z29230. rewrite V36011 in V36010. change(Store.acc 36010%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36010.
 have Z29145:=Zero 29145%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 29145%num guards Logic.eq_refl).
 have V36009:=inactive_false(226,68)36009%num 29145%num 36010%num Logic.eq_refl Logic.eq_refl(type1 36010%num Logic.eq_refl)Z29145. rewrite V36010 in V36009. change(Store.acc 36009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36009.
 have Z29060:=Zero 29060%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 29060%num guards Logic.eq_refl).
 have V36008:=inactive_false(226,69)36008%num 29060%num 36009%num Logic.eq_refl Logic.eq_refl(type1 36009%num Logic.eq_refl)Z29060. rewrite V36009 in V36008. change(Store.acc 36008%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36008.
 have Z28704:=Zero 28704%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 28704%num guards Logic.eq_refl).
 have V36007:=inactive_false(226,70)36007%num 28704%num 36008%num Logic.eq_refl Logic.eq_refl(type1 36008%num Logic.eq_refl)Z28704. rewrite V36008 in V36007. change(Store.acc 36007%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36007.
 have Z28347:=Zero 28347%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 28347%num guards Logic.eq_refl).
 have V36006:=inactive_false(226,71)36006%num 28347%num 36007%num Logic.eq_refl Logic.eq_refl(type1 36007%num Logic.eq_refl)Z28347. rewrite V36007 in V36006. change(Store.acc 36006%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36006.
 have Z28098:=Zero 28098%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 28098%num guards Logic.eq_refl).
 have V36005:=inactive_false(226,72)36005%num 28098%num 36006%num Logic.eq_refl Logic.eq_refl(type1 36006%num Logic.eq_refl)Z28098. rewrite V36006 in V36005. change(Store.acc 36005%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36005.
 have Z27790:=Zero 27790%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 27790%num guards Logic.eq_refl).
 have V36004:=inactive_false(226,73)36004%num 27790%num 36005%num Logic.eq_refl Logic.eq_refl(type1 36005%num Logic.eq_refl)Z27790. rewrite V36005 in V36004. change(Store.acc 36004%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36004.
 have Z27562:=Zero 27562%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 27562%num guards Logic.eq_refl).
 have V36003:=inactive_false(226,74)36003%num 27562%num 36004%num Logic.eq_refl Logic.eq_refl(type1 36004%num Logic.eq_refl)Z27562. rewrite V36004 in V36003. change(Store.acc 36003%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36003.
 have Z27167:=Zero 27167%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 27167%num guards Logic.eq_refl).
 have V36002:=inactive_false(226,75)36002%num 27167%num 36003%num Logic.eq_refl Logic.eq_refl(type1 36003%num Logic.eq_refl)Z27167. rewrite V36003 in V36002. change(Store.acc 36002%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36002.
 have Z26844:=Zero 26844%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 26844%num guards Logic.eq_refl).
 have V36001:=inactive_false(226,76)36001%num 26844%num 36002%num Logic.eq_refl Logic.eq_refl(type1 36002%num Logic.eq_refl)Z26844. rewrite V36002 in V36001. change(Store.acc 36001%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36001.
 have Z26832:=Zero 26832%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 26832%num guards Logic.eq_refl).
 have V36000:=inactive_false(226,77)36000%num 26832%num 36001%num Logic.eq_refl Logic.eq_refl(type1 36001%num Logic.eq_refl)Z26832. rewrite V36001 in V36000. change(Store.acc 36000%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V36000.
 have Z26816:=Zero 26816%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 26816%num guards Logic.eq_refl).
 have V35999:=inactive_false(226,78)35999%num 26816%num 36000%num Logic.eq_refl Logic.eq_refl(type1 36000%num Logic.eq_refl)Z26816. rewrite V36000 in V35999. change(Store.acc 35999%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35999.
 have Z26805:=Zero 26805%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 26805%num guards Logic.eq_refl).
 have V35998:=inactive_false(226,79)35998%num 26805%num 35999%num Logic.eq_refl Logic.eq_refl(type1 35999%num Logic.eq_refl)Z26805. rewrite V35999 in V35998. change(Store.acc 35998%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35998.
 have Z26790:=Zero 26790%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 26790%num guards Logic.eq_refl).
 have V35997:=inactive_false(226,80)35997%num 26790%num 35998%num Logic.eq_refl Logic.eq_refl(type1 35998%num Logic.eq_refl)Z26790. rewrite V35998 in V35997. change(Store.acc 35997%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35997.
 have Z26736:=Zero 26736%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 26736%num guards Logic.eq_refl).
 have V35996:=inactive_false(226,81)35996%num 26736%num 35997%num Logic.eq_refl Logic.eq_refl(type1 35997%num Logic.eq_refl)Z26736. rewrite V35997 in V35996. change(Store.acc 35996%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35996.
 have Z26682:=Zero 26682%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 26682%num guards Logic.eq_refl).
 have V35995:=inactive_false(226,82)35995%num 26682%num 35996%num Logic.eq_refl Logic.eq_refl(type1 35996%num Logic.eq_refl)Z26682. rewrite V35996 in V35995. change(Store.acc 35995%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35995.
 have Z26604:=Zero 26604%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 26604%num guards Logic.eq_refl).
 have V35994:=inactive_false(226,83)35994%num 26604%num 35995%num Logic.eq_refl Logic.eq_refl(type1 35995%num Logic.eq_refl)Z26604. rewrite V35995 in V35994. change(Store.acc 35994%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35994.
 have Z26510:=Zero 26510%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 26510%num guards Logic.eq_refl).
 have V35993:=inactive_false(226,84)35993%num 26510%num 35994%num Logic.eq_refl Logic.eq_refl(type1 35994%num Logic.eq_refl)Z26510. rewrite V35994 in V35993. change(Store.acc 35993%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35993.
 have Z26383:=Zero 26383%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 26383%num guards Logic.eq_refl).
 have V35992:=inactive_false(226,85)35992%num 26383%num 35993%num Logic.eq_refl Logic.eq_refl(type1 35993%num Logic.eq_refl)Z26383. rewrite V35993 in V35992. change(Store.acc 35992%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35992.
 have Z26351:=Zero 26351%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 26351%num guards Logic.eq_refl).
 have V35991:=inactive_false(226,86)35991%num 26351%num 35992%num Logic.eq_refl Logic.eq_refl(type1 35992%num Logic.eq_refl)Z26351. rewrite V35992 in V35991. change(Store.acc 35991%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35991.
 have Z26257:=Zero 26257%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 26257%num guards Logic.eq_refl).
 have V35990:=inactive_false(226,87)35990%num 26257%num 35991%num Logic.eq_refl Logic.eq_refl(type1 35991%num Logic.eq_refl)Z26257. rewrite V35991 in V35990. change(Store.acc 35990%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35990.
 have Z26176:=Zero 26176%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 26176%num guards Logic.eq_refl).
 have V35989:=inactive_false(226,88)35989%num 26176%num 35990%num Logic.eq_refl Logic.eq_refl(type1 35990%num Logic.eq_refl)Z26176. rewrite V35990 in V35989. change(Store.acc 35989%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35989.
 have Z26061:=Zero 26061%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 26061%num guards Logic.eq_refl).
 have V35988:=inactive_false(226,89)35988%num 26061%num 35989%num Logic.eq_refl Logic.eq_refl(type1 35989%num Logic.eq_refl)Z26061. rewrite V35989 in V35988. change(Store.acc 35988%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35988.
 have Z25944:=Zero 25944%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 25944%num guards Logic.eq_refl).
 have V35987:=inactive_false(226,90)35987%num 25944%num 35988%num Logic.eq_refl Logic.eq_refl(type1 35988%num Logic.eq_refl)Z25944. rewrite V35988 in V35987. change(Store.acc 35987%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35987.
 have Z25830:=Zero 25830%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 25830%num guards Logic.eq_refl).
 have V35986:=inactive_false(226,91)35986%num 25830%num 35987%num Logic.eq_refl Logic.eq_refl(type1 35987%num Logic.eq_refl)Z25830. rewrite V35987 in V35986. change(Store.acc 35986%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35986.
 have Z25755:=Zero 25755%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 25755%num guards Logic.eq_refl).
 have V35985:=inactive_false(226,92)35985%num 25755%num 35986%num Logic.eq_refl Logic.eq_refl(type1 35986%num Logic.eq_refl)Z25755. rewrite V35986 in V35985. change(Store.acc 35985%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35985.
 have Z25679:=Zero 25679%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 25679%num guards Logic.eq_refl).
 have V35984:=inactive_false(226,93)35984%num 25679%num 35985%num Logic.eq_refl Logic.eq_refl(type1 35985%num Logic.eq_refl)Z25679. rewrite V35985 in V35984. change(Store.acc 35984%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35984.
 have Z25536:=Zero 25536%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 25536%num guards Logic.eq_refl).
 have V35983:=inactive_false(226,94)35983%num 25536%num 35984%num Logic.eq_refl Logic.eq_refl(type1 35984%num Logic.eq_refl)Z25536. rewrite V35984 in V35983. change(Store.acc 35983%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35983.
 have Z25391:=Zero 25391%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 25391%num guards Logic.eq_refl).
 have V35982:=inactive_false(226,95)35982%num 25391%num 35983%num Logic.eq_refl Logic.eq_refl(type1 35983%num Logic.eq_refl)Z25391. rewrite V35983 in V35982. change(Store.acc 35982%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35982.
 have Z25246:=Zero 25246%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 25246%num guards Logic.eq_refl).
 have V35981:=inactive_false(226,96)35981%num 25246%num 35982%num Logic.eq_refl Logic.eq_refl(type1 35982%num Logic.eq_refl)Z25246. rewrite V35982 in V35981. change(Store.acc 35981%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35981.
 have Z25100:=Zero 25100%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 25100%num guards Logic.eq_refl).
 have V35980:=inactive_false(226,97)35980%num 25100%num 35981%num Logic.eq_refl Logic.eq_refl(type1 35981%num Logic.eq_refl)Z25100. rewrite V35981 in V35980. change(Store.acc 35980%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35980.
 have Z25087:=Zero 25087%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 25087%num guards Logic.eq_refl).
 have V35979:=inactive_false(226,98)35979%num 25087%num 35980%num Logic.eq_refl Logic.eq_refl(type1 35980%num Logic.eq_refl)Z25087. rewrite V35980 in V35979. change(Store.acc 35979%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35979.
 have Z24778:=Zero 24778%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 24778%num guards Logic.eq_refl).
 have V35978:=inactive_false(226,99)35978%num 24778%num 35979%num Logic.eq_refl Logic.eq_refl(type1 35979%num Logic.eq_refl)Z24778. rewrite V35979 in V35978. change(Store.acc 35978%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35978.
 have Z24549:=Zero 24549%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 24549%num guards Logic.eq_refl).
 have V35977:=inactive_false(226,100)35977%num 24549%num 35978%num Logic.eq_refl Logic.eq_refl(type1 35978%num Logic.eq_refl)Z24549. rewrite V35978 in V35977. change(Store.acc 35977%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35977.
 have Z24204:=Zero 24204%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 24204%num guards Logic.eq_refl).
 have V35976:=inactive_false(226,101)35976%num 24204%num 35977%num Logic.eq_refl Logic.eq_refl(type1 35977%num Logic.eq_refl)Z24204. rewrite V35977 in V35976. change(Store.acc 35976%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35976.
 have Z23905:=Zero 23905%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 23905%num guards Logic.eq_refl).
 have V35975:=inactive_false(226,102)35975%num 23905%num 35976%num Logic.eq_refl Logic.eq_refl(type1 35976%num Logic.eq_refl)Z23905. rewrite V35976 in V35975. change(Store.acc 35975%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35975.
 have Z23817:=Zero 23817%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 23817%num guards Logic.eq_refl).
 have V35974:=inactive_false(226,103)35974%num 23817%num 35975%num Logic.eq_refl Logic.eq_refl(type1 35975%num Logic.eq_refl)Z23817. rewrite V35975 in V35974. change(Store.acc 35974%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35974.
 have Z23665:=Zero 23665%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 23665%num guards Logic.eq_refl).
 have V35973:=inactive_false(226,104)35973%num 23665%num 35974%num Logic.eq_refl Logic.eq_refl(type1 35974%num Logic.eq_refl)Z23665. rewrite V35974 in V35973. change(Store.acc 35973%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35973.
 have Z23511:=Zero 23511%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 23511%num guards Logic.eq_refl).
 have V35972:=inactive_false(226,105)35972%num 23511%num 35973%num Logic.eq_refl Logic.eq_refl(type1 35973%num Logic.eq_refl)Z23511. rewrite V35973 in V35972. change(Store.acc 35972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35972.
 have Z23433:=Zero 23433%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 23433%num guards Logic.eq_refl).
 have V35971:=inactive_false(226,106)35971%num 23433%num 35972%num Logic.eq_refl Logic.eq_refl(type1 35972%num Logic.eq_refl)Z23433. rewrite V35972 in V35971. change(Store.acc 35971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35971.
 have Z23352:=Zero 23352%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 23352%num guards Logic.eq_refl).
 have V35970:=inactive_false(226,107)35970%num 23352%num 35971%num Logic.eq_refl Logic.eq_refl(type1 35971%num Logic.eq_refl)Z23352. rewrite V35971 in V35970. change(Store.acc 35970%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35970.
 have Z23269:=Zero 23269%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 23269%num guards Logic.eq_refl).
 have V35969:=inactive_false(226,108)35969%num 23269%num 35970%num Logic.eq_refl Logic.eq_refl(type1 35970%num Logic.eq_refl)Z23269. rewrite V35970 in V35969. change(Store.acc 35969%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35969.
 have Z23191:=Zero 23191%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 23191%num guards Logic.eq_refl).
 have V35968:=inactive_false(226,109)35968%num 23191%num 35969%num Logic.eq_refl Logic.eq_refl(type1 35969%num Logic.eq_refl)Z23191. rewrite V35969 in V35968. change(Store.acc 35968%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35968.
 have Z23094:=Zero 23094%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 23094%num guards Logic.eq_refl).
 have V35967:=inactive_false(226,110)35967%num 23094%num 35968%num Logic.eq_refl Logic.eq_refl(type1 35968%num Logic.eq_refl)Z23094. rewrite V35968 in V35967. change(Store.acc 35967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35967.
 have Z23013:=Zero 23013%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 23013%num guards Logic.eq_refl).
 have V35966:=inactive_false(226,111)35966%num 23013%num 35967%num Logic.eq_refl Logic.eq_refl(type1 35967%num Logic.eq_refl)Z23013. rewrite V35967 in V35966. change(Store.acc 35966%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35966.
 have Z22919:=Zero 22919%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 22919%num guards Logic.eq_refl).
 have V35965:=inactive_false(226,112)35965%num 22919%num 35966%num Logic.eq_refl Logic.eq_refl(type1 35966%num Logic.eq_refl)Z22919. rewrite V35966 in V35965. change(Store.acc 35965%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35965.
 have Z22838:=Zero 22838%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 22838%num guards Logic.eq_refl).
 have V35964:=inactive_false(226,113)35964%num 22838%num 35965%num Logic.eq_refl Logic.eq_refl(type1 35965%num Logic.eq_refl)Z22838. rewrite V35965 in V35964. change(Store.acc 35964%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35964.
 have Z22754:=Zero 22754%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 22754%num guards Logic.eq_refl).
 have V35963:=inactive_false(226,114)35963%num 22754%num 35964%num Logic.eq_refl Logic.eq_refl(type1 35964%num Logic.eq_refl)Z22754. rewrite V35964 in V35963. change(Store.acc 35963%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35963.
 have Z22654:=Zero 22654%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 22654%num guards Logic.eq_refl).
 have V35962:=inactive_false(226,115)35962%num 22654%num 35963%num Logic.eq_refl Logic.eq_refl(type1 35963%num Logic.eq_refl)Z22654. rewrite V35963 in V35962. change(Store.acc 35962%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35962.
 have Z22568:=Zero 22568%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 22568%num guards Logic.eq_refl).
 have V35961:=inactive_false(226,116)35961%num 22568%num 35962%num Logic.eq_refl Logic.eq_refl(type1 35962%num Logic.eq_refl)Z22568. rewrite V35962 in V35961. change(Store.acc 35961%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35961.
 have Z22472:=Zero 22472%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 22472%num guards Logic.eq_refl).
 have V35960:=inactive_false(226,117)35960%num 22472%num 35961%num Logic.eq_refl Logic.eq_refl(type1 35961%num Logic.eq_refl)Z22472. rewrite V35961 in V35960. change(Store.acc 35960%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35960.
 have Z22386:=Zero 22386%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 22386%num guards Logic.eq_refl).
 have V35959:=inactive_false(226,118)35959%num 22386%num 35960%num Logic.eq_refl Logic.eq_refl(type1 35960%num Logic.eq_refl)Z22386. rewrite V35960 in V35959. change(Store.acc 35959%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35959.
 have Z21070:=Zero 21070%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 21070%num guards Logic.eq_refl).
 have V35958:=inactive_false(226,119)35958%num 21070%num 35959%num Logic.eq_refl Logic.eq_refl(type1 35959%num Logic.eq_refl)Z21070. rewrite V35959 in V35958. change(Store.acc 35958%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35958.
 have Z20870:=Zero 20870%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 20870%num guards Logic.eq_refl).
 have V35957:=inactive_false(226,120)35957%num 20870%num 35958%num Logic.eq_refl Logic.eq_refl(type1 35958%num Logic.eq_refl)Z20870. rewrite V35958 in V35957. change(Store.acc 35957%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35957.
 have Z20863:=Zero 20863%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 20863%num guards Logic.eq_refl).
 have V35956:=inactive_false(226,121)35956%num 20863%num 35957%num Logic.eq_refl Logic.eq_refl(type1 35957%num Logic.eq_refl)Z20863. rewrite V35957 in V35956. change(Store.acc 35956%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35956.
 have Z20856:=Zero 20856%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 20856%num guards Logic.eq_refl).
 have V35955:=inactive_false(226,122)35955%num 20856%num 35956%num Logic.eq_refl Logic.eq_refl(type1 35956%num Logic.eq_refl)Z20856. rewrite V35956 in V35955. change(Store.acc 35955%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35955.
 have Z19917:=Zero 19917%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 19917%num guards Logic.eq_refl).
 have V35954:=inactive_false(226,123)35954%num 19917%num 35955%num Logic.eq_refl Logic.eq_refl(type1 35955%num Logic.eq_refl)Z19917. rewrite V35955 in V35954. change(Store.acc 35954%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35954.
 have Z18992:=Zero 18992%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 18992%num guards Logic.eq_refl).
 have V35953:=inactive_false(226,124)35953%num 18992%num 35954%num Logic.eq_refl Logic.eq_refl(type1 35954%num Logic.eq_refl)Z18992. rewrite V35954 in V35953. change(Store.acc 35953%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35953.
 have Z18066:=Zero 18066%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 18066%num guards Logic.eq_refl).
 have V35952:=inactive_false(226,125)35952%num 18066%num 35953%num Logic.eq_refl Logic.eq_refl(type1 35953%num Logic.eq_refl)Z18066. rewrite V35953 in V35952. change(Store.acc 35952%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35952.
 have Z17133:=Zero 17133%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 17133%num guards Logic.eq_refl).
 have V35951:=inactive_false(226,126)35951%num 17133%num 35952%num Logic.eq_refl Logic.eq_refl(type1 35952%num Logic.eq_refl)Z17133. rewrite V35952 in V35951. change(Store.acc 35951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35951.
 have Z16207:=Zero 16207%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 16207%num guards Logic.eq_refl).
 have V35950:=inactive_false(226,127)35950%num 16207%num 35951%num Logic.eq_refl Logic.eq_refl(type1 35951%num Logic.eq_refl)Z16207. rewrite V35951 in V35950. change(Store.acc 35950%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35950.
 have Z15276:=Zero 15276%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 15276%num guards Logic.eq_refl).
 have V35949:=inactive_false(227,0)35949%num 15276%num 35950%num Logic.eq_refl Logic.eq_refl(type1 35950%num Logic.eq_refl)Z15276. rewrite V35950 in V35949. change(Store.acc 35949%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35949.
 have Z15269:=Zero 15269%num(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ 15269%num guards Logic.eq_refl).
 have V35948:=inactive_false(227,1)35948%num 15269%num 35949%num Logic.eq_refl Logic.eq_refl(type1 35949%num Logic.eq_refl)Z15269. rewrite V35949 in V35948. change(Store.acc 35948%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in V35948.
 exact V35948. Qed.
Theorem default_raises:
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 35948%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 14810%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof. move=>Valid Default.
 have Gate:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(227,2)35947%num 35948%num 1 Logic.eq_refl Logic.eq_refl(type1 35948%num Logic.eq_refl)Valid.
 have Alias:=ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(227,3)22229%num 35947%num 1 Logic.eq_refl Logic.eq_refl(type1 35947%num Logic.eq_refl).
 have Illegal:is_zero(Store.acc 22229%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Alias Gate Default.
 rewrite(ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_14810 view)(ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22226 view)Valid(ReferenceBranchNoExceptionPC.ReferenceBranchNoExceptionPC.value_22227 view)Illegal. reflexivity.
Qed.
Theorem clear_selects_handler:
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 14810%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 exists id,List.In id guards /\is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. move=>Valid Clear.
 case All:(all(fun id=>is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)))guards).
 - have Default:=no_handler_defaults ltac:(move=>id Member;exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ All Member)).
   have Raised:=default_raises Valid Default. rewrite Raised in Clear. discriminate Clear.
 - have /allPn[id Member Nonzero]:~~all(fun id=>is_zero(Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)))guards by rewrite All.
   exists id. split;first exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Member).
   exact(negPf Nonzero).
Qed.
End Actual.
End ReferenceIMCLegalDefaultDecode.
