From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import LoInputKeys.
From NutFixed Require Import SharedCircuitAliases FixedNutCoreModel UpdatedStatic CheckerSnapshot TLBAddressSourceCore.
From NutFixed Require Import CheckerRows TLBReferenceAddressShape MemoryPayloadSelect.
From NutFixed Require Import MemoryPayloadSource MemoryPayloadProceed.
Module MemoryPayloadParents.
Import CheckerRows.CheckerRows MemoryPayloadSelect MemoryPayloadSource MemoryPayloadProceed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma same c a b:a=None ->b=None ->pick s c a b=None.
Proof. move=> -> ->. by rewrite /pick;case:(is_zero _). Qed.
Lemma skip c a b:is_zero (Store.acc c s)=true ->b=None ->pick s c a b=None.
Proof. move=> H ->. by rewrite /pick H. Qed.
Theorem arm0_steps a:arm0 s=Some a ->steps s true=true.
Proof.
 move=> On. case E:(steps s true);first reflexivity.
 have Off:=blocked snap true E.
 have H64705:wire64705 s=None:=skip 64843%num (wire64767 s) (wire19198 s) (Off 64843%num Logic.eq_refl) (Logic.eq_refl).
 have H64687:wire64687 s=None:=same 64699%num (wire64705 s) (wire19198 s) (H64705) (Logic.eq_refl).
 have H64572:wire64572 s=None:=same 64678%num (wire64687 s) (wire19198 s) (H64687) (Logic.eq_refl).
 have H64177:wire64177 s=None:=same 64497%num (wire64572 s) (wire19198 s) (H64572) (Logic.eq_refl).
 have H64318:wire64318 s=None:=skip 64456%num (wire64380 s) (wire64177 s) (Off 64456%num Logic.eq_refl) (H64177).
 have H64300:wire64300 s=None:=same 64312%num (wire64318 s) (wire64177 s) (H64318) (H64177).
 have H64178:wire64178 s=None:=same 64291%num (wire64300 s) (wire64177 s) (H64300) (H64177).
 have H63774:wire63774 s=None:=same 64094%num (wire64178 s) (wire64177 s) (H64178) (H64177).
 have H63915:wire63915 s=None:=skip 64053%num (wire63977 s) (wire63774 s) (Off 64053%num Logic.eq_refl) (H63774).
 have H63897:wire63897 s=None:=same 63909%num (wire63915 s) (wire63774 s) (H63915) (H63774).
 have H63775:wire63775 s=None:=same 63888%num (wire63897 s) (wire63774 s) (H63897) (H63774).
 have H63374:wire63374 s=None:=same 63691%num (wire63775 s) (wire63774 s) (H63775) (H63774).
 have H63512:wire63512 s=None:=skip 63650%num (wire63574 s) (wire63374 s) (Off 63650%num Logic.eq_refl) (H63374).
 have H63494:wire63494 s=None:=same 63506%num (wire63512 s) (wire63374 s) (H63512) (H63374).
 have H63375:wire63375 s=None:=same 63485%num (wire63494 s) (wire63374 s) (H63494) (H63374).
 have H62974:wire62974 s=None:=same 63291%num (wire63375 s) (wire63374 s) (H63375) (H63374).
 have H63112:wire63112 s=None:=skip 63250%num (wire63174 s) (wire62974 s) (Off 63250%num Logic.eq_refl) (H62974).
 have H63094:wire63094 s=None:=same 63106%num (wire63112 s) (wire62974 s) (H63112) (H62974).
 have H62975:wire62975 s=None:=same 63085%num (wire63094 s) (wire62974 s) (H63094) (H62974).
 have H62645:wire62645 s=None:=same 62891%num (wire62975 s) (wire62974 s) (H62975) (H62974).
 have H62712:wire62712 s=None:=skip 62850%num (wire62774 s) (wire62645 s) (Off 62850%num Logic.eq_refl) (H62645).
 have H62694:wire62694 s=None:=same 62706%num (wire62712 s) (wire62645 s) (H62712) (H62645).
 have H62646:wire62646 s=None:=same 62684%num (wire62694 s) (wire62645 s) (H62694) (H62645).
 have H62386:wire62386 s=None:=same 62631%num (wire62646 s) (wire62645 s) (H62646) (H62645).
 have H62453:wire62453 s=None:=skip 62591%num (wire62515 s) (wire62386 s) (Off 62591%num Logic.eq_refl) (H62386).
 have H62435:wire62435 s=None:=same 62447%num (wire62453 s) (wire62386 s) (H62453) (H62386).
 have H62387:wire62387 s=None:=same 62425%num (wire62435 s) (wire62386 s) (H62435) (H62386).
 have H62123:wire62123 s=None:=same 62369%num (wire62387 s) (wire62386 s) (H62387) (H62386).
 have H62190:wire62190 s=None:=skip 62328%num (wire62252 s) (wire62123 s) (Off 62328%num Logic.eq_refl) (H62123).
 have H62172:wire62172 s=None:=same 62184%num (wire62190 s) (wire62123 s) (H62190) (H62123).
 have H62124:wire62124 s=None:=same 62162%num (wire62172 s) (wire62123 s) (H62172) (H62123).
 have H59562:wire59562 s=None:=same 62106%num (wire62124 s) (wire62123 s) (H62124) (H62123).
 have H59700:wire59700 s=None:=skip 59838%num (wire59762 s) (wire59562 s) (Off 59838%num Logic.eq_refl) (H59562).
 have H59682:wire59682 s=None:=same 59694%num (wire59700 s) (wire59562 s) (H59700) (H59562).
 have H59563:wire59563 s=None:=same 59673%num (wire59682 s) (wire59562 s) (H59682) (H59562).
 have H59161:wire59161 s=None:=same 59479%num (wire59563 s) (wire59562 s) (H59563) (H59562).
 have H59300:wire59300 s=None:=skip 59438%num (wire59362 s) (wire59161 s) (Off 59438%num Logic.eq_refl) (H59161).
 have H59282:wire59282 s=None:=same 59294%num (wire59300 s) (wire59161 s) (H59300) (H59161).
 have H59162:wire59162 s=None:=same 59273%num (wire59282 s) (wire59161 s) (H59282) (H59161).
 have H58832:wire58832 s=None:=same 59078%num (wire59162 s) (wire59161 s) (H59162) (H59161).
 have H58899:wire58899 s=None:=skip 59037%num (wire58961 s) (wire58832 s) (Off 59037%num Logic.eq_refl) (H58832).
 have H58881:wire58881 s=None:=same 58893%num (wire58899 s) (wire58832 s) (H58899) (H58832).
 have H58833:wire58833 s=None:=same 58871%num (wire58881 s) (wire58832 s) (H58881) (H58832).
 have H57392:wire57392 s=None:=same 58815%num (wire58833 s) (wire58832 s) (H58833) (H58832).
 have H57534:wire57534 s=None:=skip 57672%num (wire57596 s) (wire57392 s) (Off 57672%num Logic.eq_refl) (H57392).
 have H57516:wire57516 s=None:=same 57528%num (wire57534 s) (wire57392 s) (H57534) (H57392).
 have H57393:wire57393 s=None:=same 57507%num (wire57516 s) (wire57392 s) (H57516) (H57392).
 have H57061:wire57061 s=None:=same 57309%num (wire57393 s) (wire57392 s) (H57393) (H57392).
 have H57129:wire57129 s=None:=skip 57267%num (wire57191 s) (wire57061 s) (Off 57267%num Logic.eq_refl) (H57061).
 have H57111:wire57111 s=None:=same 57123%num (wire57129 s) (wire57061 s) (H57129) (H57061).
 have H57062:wire57062 s=None:=same 57101%num (wire57111 s) (wire57061 s) (H57111) (H57061).
 have H56698:wire56698 s=None:=same 57044%num (wire57062 s) (wire57061 s) (H57062) (H57061).
 have H56862:wire56862 s=None:=skip 57000%num (wire56924 s) (wire56698 s) (Off 57000%num Logic.eq_refl) (H56698).
 have H56844:wire56844 s=None:=same 56856%num (wire56862 s) (wire56698 s) (H56862) (H56698).
 have H56699:wire56699 s=None:=same 56835%num (wire56844 s) (wire56698 s) (H56844) (H56698).
 have H56304:wire56304 s=None:=same 56615%num (wire56699 s) (wire56698 s) (H56699) (H56698).
 have H56409:wire56409 s=None:=skip 56547%num (wire56471 s) (wire56304 s) (Off 56547%num Logic.eq_refl) (H56304).
 have H56391:wire56391 s=None:=same 56403%num (wire56409 s) (wire56304 s) (H56409) (H56304).
 have H56305:wire56305 s=None:=same 56381%num (wire56391 s) (wire56304 s) (H56391) (H56304).
 have H53635:wire53635 s=None:=same 56287%num (wire56305 s) (wire56304 s) (H56305) (H56304).
 have H53778:wire53778 s=None:=skip 53916%num (wire53840 s) (wire53635 s) (Off 53916%num Logic.eq_refl) (H53635).
 have H53760:wire53760 s=None:=same 53772%num (wire53778 s) (wire53635 s) (H53778) (H53635).
 have H53636:wire53636 s=None:=same 53751%num (wire53760 s) (wire53635 s) (H53760) (H53635).
 have H53303:wire53303 s=None:=same 53552%num (wire53636 s) (wire53635 s) (H53636) (H53635).
 have H53372:wire53372 s=None:=skip 53510%num (wire53434 s) (wire53303 s) (Off 53510%num Logic.eq_refl) (H53303).
 have H53354:wire53354 s=None:=same 53366%num (wire53372 s) (wire53303 s) (H53372) (H53303).
 have H53304:wire53304 s=None:=same 53344%num (wire53354 s) (wire53303 s) (H53354) (H53303).
 have H52959:wire52959 s=None:=same 53286%num (wire53304 s) (wire53303 s) (H53304) (H53303).
 have H53105:wire53105 s=None:=skip 53243%num (wire53167 s) (wire52959 s) (Off 53243%num Logic.eq_refl) (H52959).
 have H53087:wire53087 s=None:=same 53099%num (wire53105 s) (wire52959 s) (H53105) (H52959).
 have H52960:wire52960 s=None:=same 53078%num (wire53087 s) (wire52959 s) (H53087) (H52959).
 have H52590:wire52590 s=None:=same 52876%num (wire52960 s) (wire52959 s) (H52960) (H52959).
 have H52695:wire52695 s=None:=skip 52833%num (wire52757 s) (wire52590 s) (Off 52833%num Logic.eq_refl) (H52590).
 have H52677:wire52677 s=None:=same 52689%num (wire52695 s) (wire52590 s) (H52695) (H52590).
 have H52591:wire52591 s=None:=same 52667%num (wire52677 s) (wire52590 s) (H52677) (H52590).
 have H19199:wire19199 s=None:=same 52573%num (wire52591 s) (wire52590 s) (H52591) (H52590).
 have H19032:wire19032 s=None:=same 11610%num (wire19199 s) (wire19198 s) (H19199) (Logic.eq_refl).
 change (wire19032 s=Some a) in On. rewrite H19032 in On. discriminate On.
Qed.
Theorem arm1_steps a:arm1 s=Some a ->steps s false=true.
Proof.
 move=> On. case E:(steps s false);first reflexivity.
 have Off:=blocked snap false E.
 have H64708:wire64708 s=None:=skip 64847%num (wire64766 s) (wire19204 s) (Off 64847%num Logic.eq_refl) (Logic.eq_refl).
 have H64690:wire64690 s=None:=same 64699%num (wire64708 s) (wire19204 s) (H64708) (Logic.eq_refl).
 have H64575:wire64575 s=None:=same 64678%num (wire64690 s) (wire19204 s) (H64690) (Logic.eq_refl).
 have H64183:wire64183 s=None:=same 64497%num (wire64575 s) (wire19204 s) (H64575) (Logic.eq_refl).
 have H64321:wire64321 s=None:=skip 64460%num (wire64379 s) (wire64183 s) (Off 64460%num Logic.eq_refl) (H64183).
 have H64303:wire64303 s=None:=same 64312%num (wire64321 s) (wire64183 s) (H64321) (H64183).
 have H64184:wire64184 s=None:=same 64291%num (wire64303 s) (wire64183 s) (H64303) (H64183).
 have H63780:wire63780 s=None:=same 64094%num (wire64184 s) (wire64183 s) (H64184) (H64183).
 have H63918:wire63918 s=None:=skip 64057%num (wire63976 s) (wire63780 s) (Off 64057%num Logic.eq_refl) (H63780).
 have H63900:wire63900 s=None:=same 63909%num (wire63918 s) (wire63780 s) (H63918) (H63780).
 have H63781:wire63781 s=None:=same 63888%num (wire63900 s) (wire63780 s) (H63900) (H63780).
 have H63380:wire63380 s=None:=same 63691%num (wire63781 s) (wire63780 s) (H63781) (H63780).
 have H63515:wire63515 s=None:=skip 63654%num (wire63573 s) (wire63380 s) (Off 63654%num Logic.eq_refl) (H63380).
 have H63497:wire63497 s=None:=same 63506%num (wire63515 s) (wire63380 s) (H63515) (H63380).
 have H63381:wire63381 s=None:=same 63485%num (wire63497 s) (wire63380 s) (H63497) (H63380).
 have H62980:wire62980 s=None:=same 63291%num (wire63381 s) (wire63380 s) (H63381) (H63380).
 have H63115:wire63115 s=None:=skip 63254%num (wire63173 s) (wire62980 s) (Off 63254%num Logic.eq_refl) (H62980).
 have H63097:wire63097 s=None:=same 63106%num (wire63115 s) (wire62980 s) (H63115) (H62980).
 have H62981:wire62981 s=None:=same 63085%num (wire63097 s) (wire62980 s) (H63097) (H62980).
 have H62651:wire62651 s=None:=same 62891%num (wire62981 s) (wire62980 s) (H62981) (H62980).
 have H62715:wire62715 s=None:=skip 62854%num (wire62773 s) (wire62651 s) (Off 62854%num Logic.eq_refl) (H62651).
 have H62697:wire62697 s=None:=same 62706%num (wire62715 s) (wire62651 s) (H62715) (H62651).
 have H62652:wire62652 s=None:=same 62684%num (wire62697 s) (wire62651 s) (H62697) (H62651).
 have H62392:wire62392 s=None:=same 62631%num (wire62652 s) (wire62651 s) (H62652) (H62651).
 have H62456:wire62456 s=None:=skip 62595%num (wire62514 s) (wire62392 s) (Off 62595%num Logic.eq_refl) (H62392).
 have H62438:wire62438 s=None:=same 62447%num (wire62456 s) (wire62392 s) (H62456) (H62392).
 have H62393:wire62393 s=None:=same 62425%num (wire62438 s) (wire62392 s) (H62438) (H62392).
 have H62129:wire62129 s=None:=same 62369%num (wire62393 s) (wire62392 s) (H62393) (H62392).
 have H62193:wire62193 s=None:=skip 62332%num (wire62251 s) (wire62129 s) (Off 62332%num Logic.eq_refl) (H62129).
 have H62175:wire62175 s=None:=same 62184%num (wire62193 s) (wire62129 s) (H62193) (H62129).
 have H62130:wire62130 s=None:=same 62162%num (wire62175 s) (wire62129 s) (H62175) (H62129).
 have H59568:wire59568 s=None:=same 62106%num (wire62130 s) (wire62129 s) (H62130) (H62129).
 have H59703:wire59703 s=None:=skip 59842%num (wire59761 s) (wire59568 s) (Off 59842%num Logic.eq_refl) (H59568).
 have H59685:wire59685 s=None:=same 59694%num (wire59703 s) (wire59568 s) (H59703) (H59568).
 have H59569:wire59569 s=None:=same 59673%num (wire59685 s) (wire59568 s) (H59685) (H59568).
 have H59167:wire59167 s=None:=same 59479%num (wire59569 s) (wire59568 s) (H59569) (H59568).
 have H59303:wire59303 s=None:=skip 59442%num (wire59361 s) (wire59167 s) (Off 59442%num Logic.eq_refl) (H59167).
 have H59285:wire59285 s=None:=same 59294%num (wire59303 s) (wire59167 s) (H59303) (H59167).
 have H59168:wire59168 s=None:=same 59273%num (wire59285 s) (wire59167 s) (H59285) (H59167).
 have H58838:wire58838 s=None:=same 59078%num (wire59168 s) (wire59167 s) (H59168) (H59167).
 have H58902:wire58902 s=None:=skip 59041%num (wire58960 s) (wire58838 s) (Off 59041%num Logic.eq_refl) (H58838).
 have H58884:wire58884 s=None:=same 58893%num (wire58902 s) (wire58838 s) (H58902) (H58838).
 have H58839:wire58839 s=None:=same 58871%num (wire58884 s) (wire58838 s) (H58884) (H58838).
 have H57398:wire57398 s=None:=same 58815%num (wire58839 s) (wire58838 s) (H58839) (H58838).
 have H57537:wire57537 s=None:=skip 57676%num (wire57595 s) (wire57398 s) (Off 57676%num Logic.eq_refl) (H57398).
 have H57519:wire57519 s=None:=same 57528%num (wire57537 s) (wire57398 s) (H57537) (H57398).
 have H57399:wire57399 s=None:=same 57507%num (wire57519 s) (wire57398 s) (H57519) (H57398).
 have H57067:wire57067 s=None:=same 57309%num (wire57399 s) (wire57398 s) (H57399) (H57398).
 have H57132:wire57132 s=None:=skip 57271%num (wire57190 s) (wire57067 s) (Off 57271%num Logic.eq_refl) (H57067).
 have H57114:wire57114 s=None:=same 57123%num (wire57132 s) (wire57067 s) (H57132) (H57067).
 have H57068:wire57068 s=None:=same 57101%num (wire57114 s) (wire57067 s) (H57114) (H57067).
 have H56704:wire56704 s=None:=same 57044%num (wire57068 s) (wire57067 s) (H57068) (H57067).
 have H56865:wire56865 s=None:=skip 57004%num (wire56923 s) (wire56704 s) (Off 57004%num Logic.eq_refl) (H56704).
 have H56847:wire56847 s=None:=same 56856%num (wire56865 s) (wire56704 s) (H56865) (H56704).
 have H56705:wire56705 s=None:=same 56835%num (wire56847 s) (wire56704 s) (H56847) (H56704).
 have H56310:wire56310 s=None:=same 56615%num (wire56705 s) (wire56704 s) (H56705) (H56704).
 have H56412:wire56412 s=None:=skip 56551%num (wire56470 s) (wire56310 s) (Off 56551%num Logic.eq_refl) (H56310).
 have H56394:wire56394 s=None:=same 56403%num (wire56412 s) (wire56310 s) (H56412) (H56310).
 have H56311:wire56311 s=None:=same 56381%num (wire56394 s) (wire56310 s) (H56394) (H56310).
 have H53641:wire53641 s=None:=same 56287%num (wire56311 s) (wire56310 s) (H56311) (H56310).
 have H53781:wire53781 s=None:=skip 53920%num (wire53839 s) (wire53641 s) (Off 53920%num Logic.eq_refl) (H53641).
 have H53763:wire53763 s=None:=same 53772%num (wire53781 s) (wire53641 s) (H53781) (H53641).
 have H53642:wire53642 s=None:=same 53751%num (wire53763 s) (wire53641 s) (H53763) (H53641).
 have H53309:wire53309 s=None:=same 53552%num (wire53642 s) (wire53641 s) (H53642) (H53641).
 have H53375:wire53375 s=None:=skip 53514%num (wire53433 s) (wire53309 s) (Off 53514%num Logic.eq_refl) (H53309).
 have H53357:wire53357 s=None:=same 53366%num (wire53375 s) (wire53309 s) (H53375) (H53309).
 have H53310:wire53310 s=None:=same 53344%num (wire53357 s) (wire53309 s) (H53357) (H53309).
 have H52965:wire52965 s=None:=same 53286%num (wire53310 s) (wire53309 s) (H53310) (H53309).
 have H53108:wire53108 s=None:=skip 53247%num (wire53166 s) (wire52965 s) (Off 53247%num Logic.eq_refl) (H52965).
 have H53090:wire53090 s=None:=same 53099%num (wire53108 s) (wire52965 s) (H53108) (H52965).
 have H52966:wire52966 s=None:=same 53078%num (wire53090 s) (wire52965 s) (H53090) (H52965).
 have H52596:wire52596 s=None:=same 52876%num (wire52966 s) (wire52965 s) (H52966) (H52965).
 have H52698:wire52698 s=None:=skip 52837%num (wire52756 s) (wire52596 s) (Off 52837%num Logic.eq_refl) (H52596).
 have H52680:wire52680 s=None:=same 52689%num (wire52698 s) (wire52596 s) (H52698) (H52596).
 have H52597:wire52597 s=None:=same 52667%num (wire52680 s) (wire52596 s) (H52680) (H52596).
 have H19205:wire19205 s=None:=same 52573%num (wire52597 s) (wire52596 s) (H52597) (H52596).
 have H19035:wire19035 s=None:=same 11610%num (wire19205 s) (wire19204 s) (H19205) (Logic.eq_refl).
 change (wire19035 s=Some a) in On. rewrite H19035 in On. discriminate On.
Qed.
End Snapshot.
Print Assumptions arm0_steps.
Print Assumptions arm1_steps.
End MemoryPayloadParents.
