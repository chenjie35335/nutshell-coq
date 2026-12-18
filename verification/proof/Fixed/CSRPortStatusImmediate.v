From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CheckerRows.
From NutFixed Require Import CSRPortStatusCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CSRPortTrapMux.
From NutFixed Require Import PCRegisterCapture CSRPortReserved CSRPortStatusFields CSRPortStatusSources.
Import CSRPortArithmetic.CSRPortArithmetic CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortReserved.CSRPortReserved CSRPortStatusFields.CSRPortStatusFields CSRPortStatusSourceCones.
From NutFixed Require Import CSRPortStatusPacked.
Import CSRPortStatusPacked.CSRPortStatusPacked.
Module CSRPortStatusImmediate.
Definition nodes41743 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_62686;
 lo_module_0_stmt_62687;
 lo_module_0_stmt_62688;
 lo_module_0_stmt_62689;
 lo_module_0_stmt_62690;
 lo_module_0_stmt_62691;
 lo_module_0_stmt_62692;
 lo_module_0_stmt_62693;
 lo_module_0_stmt_62694;
 lo_module_0_stmt_62695;
 lo_module_0_stmt_62696;
 lo_module_0_stmt_62697;
 lo_module_0_stmt_62698;
 lo_module_0_stmt_62699;
 lo_module_0_stmt_62700;
 lo_module_0_stmt_62701;
 lo_module_0_stmt_62702;
 lo_module_0_stmt_62703;
 lo_module_0_stmt_62704;
 lo_module_0_stmt_62705;
 lo_module_0_stmt_62706;
 lo_module_0_stmt_62707;
 lo_module_0_stmt_62708;
 lo_module_0_stmt_62709;
 lo_module_0_stmt_62710;
 lo_module_0_stmt_62711;
 lo_module_0_stmt_62712;
 lo_module_0_stmt_62713;
 lo_module_0_stmt_62714;
 lo_module_0_stmt_62715;
 lo_module_0_stmt_62716;
 lo_module_0_stmt_62717;
 lo_module_0_stmt_62718;
 lo_module_0_stmt_62719;
 lo_module_0_stmt_62720;
 lo_module_0_stmt_62721;
 lo_module_0_stmt_62722;
 lo_module_0_stmt_62723;
 lo_module_0_stmt_62724;
 lo_module_0_stmt_62725;
 lo_module_0_stmt_62726;
 lo_module_0_stmt_62727;
 lo_module_0_stmt_62728;
 lo_module_0_stmt_62729;
 lo_module_0_stmt_62730;
 lo_module_0_stmt_62731;
 lo_module_0_stmt_62732;
 lo_module_0_stmt_62733;
 lo_module_0_stmt_62734;
 lo_module_0_stmt_62735;
 lo_module_0_stmt_62736;
 lo_module_0_stmt_62737;
 lo_module_0_stmt_62738;
 lo_module_0_stmt_62739;
 lo_module_0_stmt_62740;
 lo_module_0_stmt_62741;
 lo_module_0_stmt_62742;
 lo_module_0_stmt_62743;
 lo_module_0_stmt_62744;
 lo_module_0_stmt_62745;
 lo_module_0_stmt_62746;
 lo_module_0_stmt_62747;
 lo_module_0_stmt_62748;
 lo_module_0_stmt_62749;
 lo_module_0_stmt_62750;
 lo_module_0_stmt_62751;
 lo_module_0_stmt_62752;
 lo_module_0_stmt_62753;
 lo_module_0_stmt_62754;
 lo_module_0_stmt_62755;
 lo_module_0_stmt_62756;
 lo_module_0_stmt_62757;
 lo_module_0_stmt_62758;
 lo_module_0_stmt_62759;
 lo_module_0_stmt_62760;
 lo_module_0_stmt_62761;
 lo_module_0_stmt_62762;
 lo_module_0_stmt_62763;
 lo_module_0_stmt_62764;
 lo_module_0_stmt_62765;
 lo_module_0_stmt_62766;
 lo_module_0_stmt_62767;
 lo_module_0_stmt_62768;
 lo_module_0_stmt_62769;
 lo_module_0_stmt_62770;
 lo_module_0_stmt_62771;
 lo_module_0_stmt_62772;
 lo_module_0_stmt_62773;
 lo_module_0_stmt_62774;
 lo_module_0_stmt_62775;
 lo_module_0_stmt_62776;
 lo_module_0_stmt_62777;
 lo_module_0_stmt_62778;
 lo_module_0_stmt_62779;
 lo_module_0_stmt_62780;
 lo_module_0_stmt_62781;
 lo_module_0_stmt_62782;
 lo_module_0_stmt_62783;
 lo_module_0_stmt_62784;
 lo_module_0_stmt_62785;
 lo_module_0_stmt_62786;
 lo_module_0_stmt_62787;
 lo_module_0_stmt_62788;
 lo_module_0_stmt_62789;
 lo_module_0_stmt_62790;
 lo_module_0_stmt_62791;
 lo_module_0_stmt_62792;
 lo_module_0_stmt_62793;
 lo_module_0_stmt_62794;
 lo_module_0_stmt_62795;
 lo_module_0_stmt_62796;
 lo_module_0_stmt_62797;
 lo_module_0_stmt_62798;
 lo_module_0_stmt_62799;
 lo_module_0_stmt_62800;
 lo_module_0_stmt_62801;
 lo_module_0_stmt_62802;
 lo_module_0_stmt_62803;
 lo_module_0_stmt_62804;
 lo_module_0_stmt_62805;
 lo_module_0_stmt_62806;
 lo_module_0_stmt_62807;
 lo_module_0_stmt_62808;
 lo_module_0_stmt_62809;
 lo_module_0_stmt_62810;
 lo_module_0_stmt_62811;
 lo_module_0_stmt_62812;
 lo_module_0_stmt_62813;
 lo_module_0_stmt_62814;
 lo_module_0_stmt_62815;
 lo_module_0_stmt_62816;
 lo_module_0_stmt_62817;
 lo_module_0_stmt_62818;
 lo_module_0_stmt_62819;
 lo_module_0_stmt_62820;
 lo_module_0_stmt_62821;
 lo_module_0_stmt_62822;
 lo_module_0_stmt_62823;
 lo_module_0_stmt_62824].
Lemma eval41743 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes41743 ->
 (Store.acc (41743%num) s) = recompute (referenceM (Store.acc (21061%num) s) (Store.acc (30753%num) s)).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E42310 E].
 destruct E as [E42309 E].
 destruct E as [E42308 E].
 destruct E as [E42307 E].
 destruct E as [E42188 E].
 destruct E as [E42306 E].
 destruct E as [E42305 E].
 destruct E as [E42222 E].
 destruct E as [E42174 E].
 destruct E as [E42304 E].
 destruct E as [E42303 E].
 destruct E as [E42300 E].
 destruct E as [E42302 E].
 destruct E as [E42301 E].
 destruct E as [E42299 E].
 destruct E as [E42296 E].
 destruct E as [E42298 E].
 destruct E as [E42297 E].
 destruct E as [E42295 E].
 destruct E as [E42288 E].
 destruct E as [E42294 E].
 destruct E as [E42293 E].
 destruct E as [E42290 E].
 destruct E as [E42292 E].
 destruct E as [E42291 E].
 destruct E as [E42289 E].
 destruct E as [E42287 E].
 destruct E as [E42272 E].
 destruct E as [E42286 E].
 destruct E as [E42285 E].
 destruct E as [E42282 E].
 destruct E as [E42284 E].
 destruct E as [E42283 E].
 destruct E as [E42281 E].
 destruct E as [E42274 E].
 destruct E as [E42280 E].
 destruct E as [E42279 E].
 destruct E as [E42276 E].
 destruct E as [E42278 E].
 destruct E as [E42277 E].
 destruct E as [E42275 E].
 destruct E as [E42273 E].
 destruct E as [E42271 E].
 destruct E as [E42240 E].
 destruct E as [E42270 E].
 destruct E as [E42269 E].
 destruct E as [E42266 E].
 destruct E as [E42268 E].
 destruct E as [E42267 E].
 destruct E as [E42265 E].
 destruct E as [E42258 E].
 destruct E as [E42264 E].
 destruct E as [E42263 E].
 destruct E as [E42260 E].
 destruct E as [E42262 E].
 destruct E as [E42261 E].
 destruct E as [E42259 E].
 destruct E as [E42257 E].
 destruct E as [E42242 E].
 destruct E as [E42256 E].
 destruct E as [E42255 E].
 destruct E as [E42252 E].
 destruct E as [E42254 E].
 destruct E as [E42253 E].
 destruct E as [E42251 E].
 destruct E as [E42244 E].
 destruct E as [E42250 E].
 destruct E as [E42249 E].
 destruct E as [E42246 E].
 destruct E as [E42248 E].
 destruct E as [E42247 E].
 destruct E as [E42245 E].
 destruct E as [E42243 E].
 destruct E as [E42241 E].
 destruct E as [E42239 E].
 destruct E as [E42177 E].
 destruct E as [E42238 E].
 destruct E as [E42237 E].
 destruct E as [E42234 E].
 destruct E as [E42236 E].
 destruct E as [E42235 E].
 destruct E as [E42233 E].
 destruct E as [E42226 E].
 destruct E as [E42232 E].
 destruct E as [E42231 E].
 destruct E as [E42228 E].
 destruct E as [E42230 E].
 destruct E as [E42229 E].
 destruct E as [E42227 E].
 destruct E as [E42225 E].
 destruct E as [E42212 E].
 destruct E as [E42224 E].
 destruct E as [E42223 E].
 destruct E as [E42221 E].
 destruct E as [E42214 E].
 destruct E as [E42220 E].
 destruct E as [E42219 E].
 destruct E as [E42216 E].
 destruct E as [E42218 E].
 destruct E as [E42217 E].
 destruct E as [E42215 E].
 destruct E as [E42213 E].
 destruct E as [E42211 E].
 destruct E as [E42179 E].
 destruct E as [E42210 E].
 destruct E as [E42209 E].
 destruct E as [E42206 E].
 destruct E as [E42208 E].
 destruct E as [E42207 E].
 destruct E as [E42205 E].
 destruct E as [E42198 E].
 destruct E as [E42204 E].
 destruct E as [E42203 E].
 destruct E as [E42200 E].
 destruct E as [E42202 E].
 destruct E as [E42201 E].
 destruct E as [E42199 E].
 destruct E as [E42197 E].
 destruct E as [E42181 E].
 destruct E as [E42196 E].
 destruct E as [E42195 E].
 destruct E as [E42192 E].
 destruct E as [E42194 E].
 destruct E as [E42193 E].
 destruct E as [E42191 E].
 destruct E as [E42183 E].
 destruct E as [E42190 E].
 destruct E as [E42189 E].
 destruct E as [E42185 E].
 destruct E as [E42187 E].
 destruct E as [E42186 E].
 destruct E as [E42184 E].
 destruct E as [E42182 E].
 destruct E as [E42180 E].
 destruct E as [E42178 E].
 destruct E as [E42176 E].
 destruct E as [E42175 E].
 destruct E as [E42173 E].
 destruct E as [E41743 E].
 have [T42310 V42310] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E42310 Logic.eq_refl.
 have A42309 := band_wire choices phase te s (42309%num) (21061%num) (42310%num) 64 _ E42309 T21061 T42310 V42310 Logic.eq_refl.
 have A42308 := band_literal choices phase te s (42308%num) (30753%num) 64 _ E42308 T30753 Logic.eq_refl.
 have A42307 := join choices phase te s (42307%num) (42309%num) (42308%num) _ _ E42307 A42309 A42308.
 pose merged := referenceM (Store.acc (21061%num) s) (Store.acc (30753%num) s).
 have M : field te s (42307%num) 64 merged := A42307.
 have H42307 := expand_field te s (42307%num) 64 merged M (size_union _ _).
 pose o := nth false merged.
 have H42188 : field te s (42188%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (42188%num) (42307%num) _ _ E42188 H42307 Logic.eq_refl.
 have H42306 : field te s (42306%num) 2 [::o 13;o 14] := cut_field choices phase te s (42306%num) (42188%num) _ _ 14 13 E42306 H42188.
 have H42305 : field te s (42305%num) 2 [::o 13;o 14] := copy_field choices phase te s (42305%num) (42306%num) _ _ E42305 H42306 Logic.eq_refl.
 have H42222 : field te s (42222%num) 2 [::o 13;o 14] := copy_field choices phase te s (42222%num) (42305%num) _ _ E42222 H42305 Logic.eq_refl.
 have H42174 : field te s (42174%num) 1 [::sd o].
 { have A := CSRPortDecode.CSRPortDecode.right choices phase te s (42174%num) (42222%num) 2 2 [::true;true] (Bcomp Beq) E42174 (proj1 H42222).
   rewrite (proj2 H42222) in A. split; first exact (proj1 E42174). exact A. }
 have H42304 : field te s (42304%num) 1 [::o 63] := cut_field choices phase te s (42304%num) (42188%num) _ _ 63 63 E42304 H42188.
 have H42303 : field te s (42303%num) 1 [::o 63] := copy_field choices phase te s (42303%num) (42304%num) _ _ E42303 H42304 Logic.eq_refl.
 have H42300 : field te s (42300%num) 1 [::o 63] := copy_field choices phase te s (42300%num) (42303%num) _ _ E42300 H42303 Logic.eq_refl.
 have H42302 : field te s (42302%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (42302%num) (42188%num) _ _ 62 43 E42302 H42188.
 have H42301 : field te s (42301%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (42301%num) (42302%num) _ _ E42301 H42302 Logic.eq_refl.
 have H42299 : field te s (42299%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (42299%num) (42301%num) _ _ E42299 H42301 Logic.eq_refl.
 have H42296 : field te s (42296%num) 21 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42296%num) (42300%num) (42299%num) _ _ _ _ E42296 H42300 H42299 Logic.eq_refl Logic.eq_refl.
 have H42298 : field te s (42298%num) 1 [::o 42] := cut_field choices phase te s (42298%num) (42188%num) _ _ 42 42 E42298 H42188.
 have H42297 : field te s (42297%num) 1 [::o 42] := copy_field choices phase te s (42297%num) (42298%num) _ _ E42297 H42298 Logic.eq_refl.
 have H42295 : field te s (42295%num) 1 [::o 42] := copy_field choices phase te s (42295%num) (42297%num) _ _ E42295 H42297 Logic.eq_refl.
 have H42288 : field te s (42288%num) 22 [::o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42288%num) (42296%num) (42295%num) _ _ _ _ E42288 H42296 H42295 Logic.eq_refl Logic.eq_refl.
 have H42294 : field te s (42294%num) 1 [::o 41] := cut_field choices phase te s (42294%num) (42188%num) _ _ 41 41 E42294 H42188.
 have H42293 : field te s (42293%num) 1 [::o 41] := copy_field choices phase te s (42293%num) (42294%num) _ _ E42293 H42294 Logic.eq_refl.
 have H42290 : field te s (42290%num) 1 [::o 41] := copy_field choices phase te s (42290%num) (42293%num) _ _ E42290 H42293 Logic.eq_refl.
 have H42292 : field te s (42292%num) 1 [::o 40] := cut_field choices phase te s (42292%num) (42188%num) _ _ 40 40 E42292 H42188.
 have H42291 : field te s (42291%num) 1 [::o 40] := copy_field choices phase te s (42291%num) (42292%num) _ _ E42291 H42292 Logic.eq_refl.
 have H42289 : field te s (42289%num) 1 [::o 40] := copy_field choices phase te s (42289%num) (42291%num) _ _ E42289 H42291 Logic.eq_refl.
 have H42287 : field te s (42287%num) 2 [::o 40;o 41] := glue choices phase te s (42287%num) (42290%num) (42289%num) _ _ _ _ E42287 H42290 H42289 Logic.eq_refl Logic.eq_refl.
 have H42272 : field te s (42272%num) 24 [::o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42272%num) (42288%num) (42287%num) _ _ _ _ E42272 H42288 H42287 Logic.eq_refl Logic.eq_refl.
 have H42286 : field te s (42286%num) 1 [::o 39] := cut_field choices phase te s (42286%num) (42188%num) _ _ 39 39 E42286 H42188.
 have H42285 : field te s (42285%num) 1 [::o 39] := copy_field choices phase te s (42285%num) (42286%num) _ _ E42285 H42286 Logic.eq_refl.
 have H42282 : field te s (42282%num) 1 [::o 39] := copy_field choices phase te s (42282%num) (42285%num) _ _ E42282 H42285 Logic.eq_refl.
 have H42284 : field te s (42284%num) 1 [::o 38] := cut_field choices phase te s (42284%num) (42188%num) _ _ 38 38 E42284 H42188.
 have H42283 : field te s (42283%num) 1 [::o 38] := copy_field choices phase te s (42283%num) (42284%num) _ _ E42283 H42284 Logic.eq_refl.
 have H42281 : field te s (42281%num) 1 [::o 38] := copy_field choices phase te s (42281%num) (42283%num) _ _ E42281 H42283 Logic.eq_refl.
 have H42274 : field te s (42274%num) 2 [::o 38;o 39] := glue choices phase te s (42274%num) (42282%num) (42281%num) _ _ _ _ E42274 H42282 H42281 Logic.eq_refl Logic.eq_refl.
 have H42280 : field te s (42280%num) 1 [::o 37] := cut_field choices phase te s (42280%num) (42188%num) _ _ 37 37 E42280 H42188.
 have H42279 : field te s (42279%num) 1 [::o 37] := copy_field choices phase te s (42279%num) (42280%num) _ _ E42279 H42280 Logic.eq_refl.
 have H42276 : field te s (42276%num) 1 [::o 37] := copy_field choices phase te s (42276%num) (42279%num) _ _ E42276 H42279 Logic.eq_refl.
 have H42278 : field te s (42278%num) 1 [::o 36] := cut_field choices phase te s (42278%num) (42188%num) _ _ 36 36 E42278 H42188.
 have H42277 : field te s (42277%num) 1 [::o 36] := copy_field choices phase te s (42277%num) (42278%num) _ _ E42277 H42278 Logic.eq_refl.
 have H42275 : field te s (42275%num) 1 [::o 36] := copy_field choices phase te s (42275%num) (42277%num) _ _ E42275 H42277 Logic.eq_refl.
 have H42273 : field te s (42273%num) 2 [::o 36;o 37] := glue choices phase te s (42273%num) (42276%num) (42275%num) _ _ _ _ E42273 H42276 H42275 Logic.eq_refl Logic.eq_refl.
 have H42271 : field te s (42271%num) 4 [::o 36;o 37;o 38;o 39] := glue choices phase te s (42271%num) (42274%num) (42273%num) _ _ _ _ E42271 H42274 H42273 Logic.eq_refl Logic.eq_refl.
 have H42240 : field te s (42240%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42240%num) (42272%num) (42271%num) _ _ _ _ E42240 H42272 H42271 Logic.eq_refl Logic.eq_refl.
 have H42270 : field te s (42270%num) 2 [::o 34;o 35] := cut_field choices phase te s (42270%num) (42188%num) _ _ 35 34 E42270 H42188.
 have H42269 : field te s (42269%num) 2 [::o 34;o 35] := copy_field choices phase te s (42269%num) (42270%num) _ _ E42269 H42270 Logic.eq_refl.
 have H42266 : field te s (42266%num) 2 [::o 34;o 35] := copy_field choices phase te s (42266%num) (42269%num) _ _ E42266 H42269 Logic.eq_refl.
 have H42268 : field te s (42268%num) 2 [::o 32;o 33] := cut_field choices phase te s (42268%num) (42188%num) _ _ 33 32 E42268 H42188.
 have H42267 : field te s (42267%num) 2 [::o 32;o 33] := copy_field choices phase te s (42267%num) (42268%num) _ _ E42267 H42268 Logic.eq_refl.
 have H42265 : field te s (42265%num) 2 [::o 32;o 33] := copy_field choices phase te s (42265%num) (42267%num) _ _ E42265 H42267 Logic.eq_refl.
 have H42258 : field te s (42258%num) 4 [::o 32;o 33;o 34;o 35] := glue choices phase te s (42258%num) (42266%num) (42265%num) _ _ _ _ E42258 H42266 H42265 Logic.eq_refl Logic.eq_refl.
 have H42264 : field te s (42264%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (42264%num) (42188%num) _ _ 31 25 E42264 H42188.
 have H42263 : field te s (42263%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (42263%num) (42264%num) _ _ E42263 H42264 Logic.eq_refl.
 have H42260 : field te s (42260%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (42260%num) (42263%num) _ _ E42260 H42263 Logic.eq_refl.
 have H42262 : field te s (42262%num) 1 [::o 24] := cut_field choices phase te s (42262%num) (42188%num) _ _ 24 24 E42262 H42188.
 have H42261 : field te s (42261%num) 1 [::o 24] := copy_field choices phase te s (42261%num) (42262%num) _ _ E42261 H42262 Logic.eq_refl.
 have H42259 : field te s (42259%num) 1 [::o 24] := copy_field choices phase te s (42259%num) (42261%num) _ _ E42259 H42261 Logic.eq_refl.
 have H42257 : field te s (42257%num) 8 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := glue choices phase te s (42257%num) (42260%num) (42259%num) _ _ _ _ E42257 H42260 H42259 Logic.eq_refl Logic.eq_refl.
 have H42242 : field te s (42242%num) 12 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (42242%num) (42258%num) (42257%num) _ _ _ _ E42242 H42258 H42257 Logic.eq_refl Logic.eq_refl.
 have H42256 : field te s (42256%num) 1 [::o 23] := cut_field choices phase te s (42256%num) (42188%num) _ _ 23 23 E42256 H42188.
 have H42255 : field te s (42255%num) 1 [::o 23] := copy_field choices phase te s (42255%num) (42256%num) _ _ E42255 H42256 Logic.eq_refl.
 have H42252 : field te s (42252%num) 1 [::o 23] := copy_field choices phase te s (42252%num) (42255%num) _ _ E42252 H42255 Logic.eq_refl.
 have H42254 : field te s (42254%num) 1 [::o 22] := cut_field choices phase te s (42254%num) (42188%num) _ _ 22 22 E42254 H42188.
 have H42253 : field te s (42253%num) 1 [::o 22] := copy_field choices phase te s (42253%num) (42254%num) _ _ E42253 H42254 Logic.eq_refl.
 have H42251 : field te s (42251%num) 1 [::o 22] := copy_field choices phase te s (42251%num) (42253%num) _ _ E42251 H42253 Logic.eq_refl.
 have H42244 : field te s (42244%num) 2 [::o 22;o 23] := glue choices phase te s (42244%num) (42252%num) (42251%num) _ _ _ _ E42244 H42252 H42251 Logic.eq_refl Logic.eq_refl.
 have H42250 : field te s (42250%num) 1 [::o 21] := cut_field choices phase te s (42250%num) (42188%num) _ _ 21 21 E42250 H42188.
 have H42249 : field te s (42249%num) 1 [::o 21] := copy_field choices phase te s (42249%num) (42250%num) _ _ E42249 H42250 Logic.eq_refl.
 have H42246 : field te s (42246%num) 1 [::o 21] := copy_field choices phase te s (42246%num) (42249%num) _ _ E42246 H42249 Logic.eq_refl.
 have H42248 : field te s (42248%num) 1 [::o 20] := cut_field choices phase te s (42248%num) (42188%num) _ _ 20 20 E42248 H42188.
 have H42247 : field te s (42247%num) 1 [::o 20] := copy_field choices phase te s (42247%num) (42248%num) _ _ E42247 H42248 Logic.eq_refl.
 have H42245 : field te s (42245%num) 1 [::o 20] := copy_field choices phase te s (42245%num) (42247%num) _ _ E42245 H42247 Logic.eq_refl.
 have H42243 : field te s (42243%num) 2 [::o 20;o 21] := glue choices phase te s (42243%num) (42246%num) (42245%num) _ _ _ _ E42243 H42246 H42245 Logic.eq_refl Logic.eq_refl.
 have H42241 : field te s (42241%num) 4 [::o 20;o 21;o 22;o 23] := glue choices phase te s (42241%num) (42244%num) (42243%num) _ _ _ _ E42241 H42244 H42243 Logic.eq_refl Logic.eq_refl.
 have H42239 : field te s (42239%num) 16 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (42239%num) (42242%num) (42241%num) _ _ _ _ E42239 H42242 H42241 Logic.eq_refl Logic.eq_refl.
 have H42177 : field te s (42177%num) 44 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42177%num) (42240%num) (42239%num) _ _ _ _ E42177 H42240 H42239 Logic.eq_refl Logic.eq_refl.
 have H42238 : field te s (42238%num) 1 [::o 19] := cut_field choices phase te s (42238%num) (42188%num) _ _ 19 19 E42238 H42188.
 have H42237 : field te s (42237%num) 1 [::o 19] := copy_field choices phase te s (42237%num) (42238%num) _ _ E42237 H42238 Logic.eq_refl.
 have H42234 : field te s (42234%num) 1 [::o 19] := copy_field choices phase te s (42234%num) (42237%num) _ _ E42234 H42237 Logic.eq_refl.
 have H42236 : field te s (42236%num) 1 [::o 18] := cut_field choices phase te s (42236%num) (42188%num) _ _ 18 18 E42236 H42188.
 have H42235 : field te s (42235%num) 1 [::o 18] := copy_field choices phase te s (42235%num) (42236%num) _ _ E42235 H42236 Logic.eq_refl.
 have H42233 : field te s (42233%num) 1 [::o 18] := copy_field choices phase te s (42233%num) (42235%num) _ _ E42233 H42235 Logic.eq_refl.
 have H42226 : field te s (42226%num) 2 [::o 18;o 19] := glue choices phase te s (42226%num) (42234%num) (42233%num) _ _ _ _ E42226 H42234 H42233 Logic.eq_refl Logic.eq_refl.
 have H42232 : field te s (42232%num) 1 [::o 17] := cut_field choices phase te s (42232%num) (42188%num) _ _ 17 17 E42232 H42188.
 have H42231 : field te s (42231%num) 1 [::o 17] := copy_field choices phase te s (42231%num) (42232%num) _ _ E42231 H42232 Logic.eq_refl.
 have H42228 : field te s (42228%num) 1 [::o 17] := copy_field choices phase te s (42228%num) (42231%num) _ _ E42228 H42231 Logic.eq_refl.
 have H42230 : field te s (42230%num) 2 [::o 15;o 16] := cut_field choices phase te s (42230%num) (42188%num) _ _ 16 15 E42230 H42188.
 have H42229 : field te s (42229%num) 2 [::o 15;o 16] := copy_field choices phase te s (42229%num) (42230%num) _ _ E42229 H42230 Logic.eq_refl.
 have H42227 : field te s (42227%num) 2 [::o 15;o 16] := copy_field choices phase te s (42227%num) (42229%num) _ _ E42227 H42229 Logic.eq_refl.
 have H42225 : field te s (42225%num) 3 [::o 15;o 16;o 17] := glue choices phase te s (42225%num) (42228%num) (42227%num) _ _ _ _ E42225 H42228 H42227 Logic.eq_refl Logic.eq_refl.
 have H42212 : field te s (42212%num) 5 [::o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42212%num) (42226%num) (42225%num) _ _ _ _ E42212 H42226 H42225 Logic.eq_refl Logic.eq_refl.
 have H42224 : field te s (42224%num) 2 [::o 11;o 12] := cut_field choices phase te s (42224%num) (42188%num) _ _ 12 11 E42224 H42188.
 have H42223 : field te s (42223%num) 2 [::o 11;o 12] := copy_field choices phase te s (42223%num) (42224%num) _ _ E42223 H42224 Logic.eq_refl.
 have H42221 : field te s (42221%num) 2 [::o 11;o 12] := copy_field choices phase te s (42221%num) (42223%num) _ _ E42221 H42223 Logic.eq_refl.
 have H42214 : field te s (42214%num) 4 [::o 11;o 12;o 13;o 14] := glue choices phase te s (42214%num) (42222%num) (42221%num) _ _ _ _ E42214 H42222 H42221 Logic.eq_refl Logic.eq_refl.
 have H42220 : field te s (42220%num) 2 [::o 9;o 10] := cut_field choices phase te s (42220%num) (42188%num) _ _ 10 9 E42220 H42188.
 have H42219 : field te s (42219%num) 2 [::o 9;o 10] := copy_field choices phase te s (42219%num) (42220%num) _ _ E42219 H42220 Logic.eq_refl.
 have H42216 : field te s (42216%num) 2 [::o 9;o 10] := copy_field choices phase te s (42216%num) (42219%num) _ _ E42216 H42219 Logic.eq_refl.
 have H42218 : field te s (42218%num) 1 [::o 8] := cut_field choices phase te s (42218%num) (42188%num) _ _ 8 8 E42218 H42188.
 have H42217 : field te s (42217%num) 1 [::o 8] := copy_field choices phase te s (42217%num) (42218%num) _ _ E42217 H42218 Logic.eq_refl.
 have H42215 : field te s (42215%num) 1 [::o 8] := copy_field choices phase te s (42215%num) (42217%num) _ _ E42215 H42217 Logic.eq_refl.
 have H42213 : field te s (42213%num) 3 [::o 8;o 9;o 10] := glue choices phase te s (42213%num) (42216%num) (42215%num) _ _ _ _ E42213 H42216 H42215 Logic.eq_refl Logic.eq_refl.
 have H42211 : field te s (42211%num) 7 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (42211%num) (42214%num) (42213%num) _ _ _ _ E42211 H42214 H42213 Logic.eq_refl Logic.eq_refl.
 have H42179 : field te s (42179%num) 12 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42179%num) (42212%num) (42211%num) _ _ _ _ E42179 H42212 H42211 Logic.eq_refl Logic.eq_refl.
 have H42210 : field te s (42210%num) 1 [::o 7] := cut_field choices phase te s (42210%num) (42188%num) _ _ 7 7 E42210 H42188.
 have H42209 : field te s (42209%num) 1 [::o 7] := copy_field choices phase te s (42209%num) (42210%num) _ _ E42209 H42210 Logic.eq_refl.
 have H42206 : field te s (42206%num) 1 [::o 7] := copy_field choices phase te s (42206%num) (42209%num) _ _ E42206 H42209 Logic.eq_refl.
 have H42208 : field te s (42208%num) 1 [::o 6] := cut_field choices phase te s (42208%num) (42188%num) _ _ 6 6 E42208 H42188.
 have H42207 : field te s (42207%num) 1 [::o 6] := copy_field choices phase te s (42207%num) (42208%num) _ _ E42207 H42208 Logic.eq_refl.
 have H42205 : field te s (42205%num) 1 [::o 6] := copy_field choices phase te s (42205%num) (42207%num) _ _ E42205 H42207 Logic.eq_refl.
 have H42198 : field te s (42198%num) 2 [::o 6;o 7] := glue choices phase te s (42198%num) (42206%num) (42205%num) _ _ _ _ E42198 H42206 H42205 Logic.eq_refl Logic.eq_refl.
 have H42204 : field te s (42204%num) 1 [::o 5] := cut_field choices phase te s (42204%num) (42188%num) _ _ 5 5 E42204 H42188.
 have H42203 : field te s (42203%num) 1 [::o 5] := copy_field choices phase te s (42203%num) (42204%num) _ _ E42203 H42204 Logic.eq_refl.
 have H42200 : field te s (42200%num) 1 [::o 5] := copy_field choices phase te s (42200%num) (42203%num) _ _ E42200 H42203 Logic.eq_refl.
 have H42202 : field te s (42202%num) 1 [::o 4] := cut_field choices phase te s (42202%num) (42188%num) _ _ 4 4 E42202 H42188.
 have H42201 : field te s (42201%num) 1 [::o 4] := copy_field choices phase te s (42201%num) (42202%num) _ _ E42201 H42202 Logic.eq_refl.
 have H42199 : field te s (42199%num) 1 [::o 4] := copy_field choices phase te s (42199%num) (42201%num) _ _ E42199 H42201 Logic.eq_refl.
 have H42197 : field te s (42197%num) 2 [::o 4;o 5] := glue choices phase te s (42197%num) (42200%num) (42199%num) _ _ _ _ E42197 H42200 H42199 Logic.eq_refl Logic.eq_refl.
 have H42181 : field te s (42181%num) 4 [::o 4;o 5;o 6;o 7] := glue choices phase te s (42181%num) (42198%num) (42197%num) _ _ _ _ E42181 H42198 H42197 Logic.eq_refl Logic.eq_refl.
 have H42196 : field te s (42196%num) 1 [::o 3] := cut_field choices phase te s (42196%num) (42188%num) _ _ 3 3 E42196 H42188.
 have H42195 : field te s (42195%num) 1 [::o 3] := copy_field choices phase te s (42195%num) (42196%num) _ _ E42195 H42196 Logic.eq_refl.
 have H42192 : field te s (42192%num) 1 [::o 3] := copy_field choices phase te s (42192%num) (42195%num) _ _ E42192 H42195 Logic.eq_refl.
 have H42194 : field te s (42194%num) 1 [::o 2] := cut_field choices phase te s (42194%num) (42188%num) _ _ 2 2 E42194 H42188.
 have H42193 : field te s (42193%num) 1 [::o 2] := copy_field choices phase te s (42193%num) (42194%num) _ _ E42193 H42194 Logic.eq_refl.
 have H42191 : field te s (42191%num) 1 [::o 2] := copy_field choices phase te s (42191%num) (42193%num) _ _ E42191 H42193 Logic.eq_refl.
 have H42183 : field te s (42183%num) 2 [::o 2;o 3] := glue choices phase te s (42183%num) (42192%num) (42191%num) _ _ _ _ E42183 H42192 H42191 Logic.eq_refl Logic.eq_refl.
 have H42190 : field te s (42190%num) 1 [::o 1] := cut_field choices phase te s (42190%num) (42188%num) _ _ 1 1 E42190 H42188.
 have H42189 : field te s (42189%num) 1 [::o 1] := copy_field choices phase te s (42189%num) (42190%num) _ _ E42189 H42190 Logic.eq_refl.
 have H42185 : field te s (42185%num) 1 [::o 1] := copy_field choices phase te s (42185%num) (42189%num) _ _ E42185 H42189 Logic.eq_refl.
 have H42187 : field te s (42187%num) 1 [::o 0] := cut_field choices phase te s (42187%num) (42188%num) _ _ 0 0 E42187 H42188.
 have H42186 : field te s (42186%num) 1 [::o 0] := copy_field choices phase te s (42186%num) (42187%num) _ _ E42186 H42187 Logic.eq_refl.
 have H42184 : field te s (42184%num) 1 [::o 0] := copy_field choices phase te s (42184%num) (42186%num) _ _ E42184 H42186 Logic.eq_refl.
 have H42182 : field te s (42182%num) 2 [::o 0;o 1] := glue choices phase te s (42182%num) (42185%num) (42184%num) _ _ _ _ E42182 H42185 H42184 Logic.eq_refl Logic.eq_refl.
 have H42180 : field te s (42180%num) 4 [::o 0;o 1;o 2;o 3] := glue choices phase te s (42180%num) (42183%num) (42182%num) _ _ _ _ E42180 H42183 H42182 Logic.eq_refl Logic.eq_refl.
 have H42178 : field te s (42178%num) 8 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7] := glue choices phase te s (42178%num) (42181%num) (42180%num) _ _ _ _ E42178 H42181 H42180 Logic.eq_refl Logic.eq_refl.
 have H42176 : field te s (42176%num) 20 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42176%num) (42179%num) (42178%num) _ _ _ _ E42176 H42179 H42178 Logic.eq_refl Logic.eq_refl.
 have H42175 : field te s (42175%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42175%num) (42177%num) (42176%num) _ _ _ _ E42175 H42177 H42176 Logic.eq_refl Logic.eq_refl.
 have H42173 : field te s (42173%num) 63 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (42173%num) (42175%num) _ _ 62 0 E42173 H42175.
 have H41743 : field te s (41743%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;sd o] := glue choices phase te s (41743%num) (42174%num) (42173%num) _ _ _ _ E41743 H42174 H42173 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H41743).
Qed.
Definition nodes41750 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_62826;
 lo_module_0_stmt_62827;
 lo_module_0_stmt_62828;
 lo_module_0_stmt_62829;
 lo_module_0_stmt_62830;
 lo_module_0_stmt_62831;
 lo_module_0_stmt_62832;
 lo_module_0_stmt_62833;
 lo_module_0_stmt_62834;
 lo_module_0_stmt_62835;
 lo_module_0_stmt_62836;
 lo_module_0_stmt_62837;
 lo_module_0_stmt_62838;
 lo_module_0_stmt_62839;
 lo_module_0_stmt_62840;
 lo_module_0_stmt_62841;
 lo_module_0_stmt_62842;
 lo_module_0_stmt_62843;
 lo_module_0_stmt_62844;
 lo_module_0_stmt_62845;
 lo_module_0_stmt_62846;
 lo_module_0_stmt_62847;
 lo_module_0_stmt_62848;
 lo_module_0_stmt_62849;
 lo_module_0_stmt_62850;
 lo_module_0_stmt_62851;
 lo_module_0_stmt_62852;
 lo_module_0_stmt_62853;
 lo_module_0_stmt_62854;
 lo_module_0_stmt_62855;
 lo_module_0_stmt_62856;
 lo_module_0_stmt_62857;
 lo_module_0_stmt_62858;
 lo_module_0_stmt_62859;
 lo_module_0_stmt_62860;
 lo_module_0_stmt_62861;
 lo_module_0_stmt_62862;
 lo_module_0_stmt_62863;
 lo_module_0_stmt_62864;
 lo_module_0_stmt_62865;
 lo_module_0_stmt_62866;
 lo_module_0_stmt_62867;
 lo_module_0_stmt_62868;
 lo_module_0_stmt_62869;
 lo_module_0_stmt_62870;
 lo_module_0_stmt_62871;
 lo_module_0_stmt_62872;
 lo_module_0_stmt_62873;
 lo_module_0_stmt_62874;
 lo_module_0_stmt_62875;
 lo_module_0_stmt_62876;
 lo_module_0_stmt_62877;
 lo_module_0_stmt_62878;
 lo_module_0_stmt_62879;
 lo_module_0_stmt_62880;
 lo_module_0_stmt_62881;
 lo_module_0_stmt_62882;
 lo_module_0_stmt_62883;
 lo_module_0_stmt_62884;
 lo_module_0_stmt_62885;
 lo_module_0_stmt_62886;
 lo_module_0_stmt_62887;
 lo_module_0_stmt_62888;
 lo_module_0_stmt_62889;
 lo_module_0_stmt_62890;
 lo_module_0_stmt_62891;
 lo_module_0_stmt_62892;
 lo_module_0_stmt_62893;
 lo_module_0_stmt_62894;
 lo_module_0_stmt_62895;
 lo_module_0_stmt_62896;
 lo_module_0_stmt_62897;
 lo_module_0_stmt_62898;
 lo_module_0_stmt_62899;
 lo_module_0_stmt_62900;
 lo_module_0_stmt_62901;
 lo_module_0_stmt_62902;
 lo_module_0_stmt_62903;
 lo_module_0_stmt_62904;
 lo_module_0_stmt_62905;
 lo_module_0_stmt_62906;
 lo_module_0_stmt_62907;
 lo_module_0_stmt_62908;
 lo_module_0_stmt_62909;
 lo_module_0_stmt_62910;
 lo_module_0_stmt_62911;
 lo_module_0_stmt_62912;
 lo_module_0_stmt_62913;
 lo_module_0_stmt_62914;
 lo_module_0_stmt_62915;
 lo_module_0_stmt_62916;
 lo_module_0_stmt_62917;
 lo_module_0_stmt_62918;
 lo_module_0_stmt_62919;
 lo_module_0_stmt_62920;
 lo_module_0_stmt_62921;
 lo_module_0_stmt_62922;
 lo_module_0_stmt_62923;
 lo_module_0_stmt_62924;
 lo_module_0_stmt_62925;
 lo_module_0_stmt_62926;
 lo_module_0_stmt_62927;
 lo_module_0_stmt_62928;
 lo_module_0_stmt_62929;
 lo_module_0_stmt_62930;
 lo_module_0_stmt_62931;
 lo_module_0_stmt_62932;
 lo_module_0_stmt_62933;
 lo_module_0_stmt_62934;
 lo_module_0_stmt_62935;
 lo_module_0_stmt_62936;
 lo_module_0_stmt_62937;
 lo_module_0_stmt_62938;
 lo_module_0_stmt_62939;
 lo_module_0_stmt_62940;
 lo_module_0_stmt_62941;
 lo_module_0_stmt_62942;
 lo_module_0_stmt_62943;
 lo_module_0_stmt_62944;
 lo_module_0_stmt_62945;
 lo_module_0_stmt_62946;
 lo_module_0_stmt_62947;
 lo_module_0_stmt_62948;
 lo_module_0_stmt_62949;
 lo_module_0_stmt_62950;
 lo_module_0_stmt_62951;
 lo_module_0_stmt_62952;
 lo_module_0_stmt_62953;
 lo_module_0_stmt_62954;
 lo_module_0_stmt_62955;
 lo_module_0_stmt_62956;
 lo_module_0_stmt_62957;
 lo_module_0_stmt_62958;
 lo_module_0_stmt_62959;
 lo_module_0_stmt_62960;
 lo_module_0_stmt_62961;
 lo_module_0_stmt_62962;
 lo_module_0_stmt_62963;
 lo_module_0_stmt_62964].
Lemma eval41750 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes41750 ->
 (Store.acc (41750%num) s) = recompute (referenceS (Store.acc (21061%num) s) (Store.acc (30749%num) s)).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E42172 E].
 destruct E as [E42171 E].
 destruct E as [E42170 E].
 destruct E as [E42169 E].
 destruct E as [E42050 E].
 destruct E as [E42168 E].
 destruct E as [E42167 E].
 destruct E as [E42084 E].
 destruct E as [E42036 E].
 destruct E as [E42166 E].
 destruct E as [E42165 E].
 destruct E as [E42162 E].
 destruct E as [E42164 E].
 destruct E as [E42163 E].
 destruct E as [E42161 E].
 destruct E as [E42158 E].
 destruct E as [E42160 E].
 destruct E as [E42159 E].
 destruct E as [E42157 E].
 destruct E as [E42150 E].
 destruct E as [E42156 E].
 destruct E as [E42155 E].
 destruct E as [E42152 E].
 destruct E as [E42154 E].
 destruct E as [E42153 E].
 destruct E as [E42151 E].
 destruct E as [E42149 E].
 destruct E as [E42134 E].
 destruct E as [E42148 E].
 destruct E as [E42147 E].
 destruct E as [E42144 E].
 destruct E as [E42146 E].
 destruct E as [E42145 E].
 destruct E as [E42143 E].
 destruct E as [E42136 E].
 destruct E as [E42142 E].
 destruct E as [E42141 E].
 destruct E as [E42138 E].
 destruct E as [E42140 E].
 destruct E as [E42139 E].
 destruct E as [E42137 E].
 destruct E as [E42135 E].
 destruct E as [E42133 E].
 destruct E as [E42102 E].
 destruct E as [E42132 E].
 destruct E as [E42131 E].
 destruct E as [E42128 E].
 destruct E as [E42130 E].
 destruct E as [E42129 E].
 destruct E as [E42127 E].
 destruct E as [E42120 E].
 destruct E as [E42126 E].
 destruct E as [E42125 E].
 destruct E as [E42122 E].
 destruct E as [E42124 E].
 destruct E as [E42123 E].
 destruct E as [E42121 E].
 destruct E as [E42119 E].
 destruct E as [E42104 E].
 destruct E as [E42118 E].
 destruct E as [E42117 E].
 destruct E as [E42114 E].
 destruct E as [E42116 E].
 destruct E as [E42115 E].
 destruct E as [E42113 E].
 destruct E as [E42106 E].
 destruct E as [E42112 E].
 destruct E as [E42111 E].
 destruct E as [E42108 E].
 destruct E as [E42110 E].
 destruct E as [E42109 E].
 destruct E as [E42107 E].
 destruct E as [E42105 E].
 destruct E as [E42103 E].
 destruct E as [E42101 E].
 destruct E as [E42039 E].
 destruct E as [E42100 E].
 destruct E as [E42099 E].
 destruct E as [E42096 E].
 destruct E as [E42098 E].
 destruct E as [E42097 E].
 destruct E as [E42095 E].
 destruct E as [E42088 E].
 destruct E as [E42094 E].
 destruct E as [E42093 E].
 destruct E as [E42090 E].
 destruct E as [E42092 E].
 destruct E as [E42091 E].
 destruct E as [E42089 E].
 destruct E as [E42087 E].
 destruct E as [E42074 E].
 destruct E as [E42086 E].
 destruct E as [E42085 E].
 destruct E as [E42083 E].
 destruct E as [E42076 E].
 destruct E as [E42082 E].
 destruct E as [E42081 E].
 destruct E as [E42078 E].
 destruct E as [E42080 E].
 destruct E as [E42079 E].
 destruct E as [E42077 E].
 destruct E as [E42075 E].
 destruct E as [E42073 E].
 destruct E as [E42041 E].
 destruct E as [E42072 E].
 destruct E as [E42071 E].
 destruct E as [E42068 E].
 destruct E as [E42070 E].
 destruct E as [E42069 E].
 destruct E as [E42067 E].
 destruct E as [E42060 E].
 destruct E as [E42066 E].
 destruct E as [E42065 E].
 destruct E as [E42062 E].
 destruct E as [E42064 E].
 destruct E as [E42063 E].
 destruct E as [E42061 E].
 destruct E as [E42059 E].
 destruct E as [E42043 E].
 destruct E as [E42058 E].
 destruct E as [E42057 E].
 destruct E as [E42054 E].
 destruct E as [E42056 E].
 destruct E as [E42055 E].
 destruct E as [E42053 E].
 destruct E as [E42045 E].
 destruct E as [E42052 E].
 destruct E as [E42051 E].
 destruct E as [E42047 E].
 destruct E as [E42049 E].
 destruct E as [E42048 E].
 destruct E as [E42046 E].
 destruct E as [E42044 E].
 destruct E as [E42042 E].
 destruct E as [E42040 E].
 destruct E as [E42038 E].
 destruct E as [E42037 E].
 destruct E as [E42035 E].
 destruct E as [E41750 E].
 have [T42172 V42172] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E42172 Logic.eq_refl.
 have A42171 := band_wire choices phase te s (42171%num) (21061%num) (42172%num) 64 _ E42171 T21061 T42172 V42172 Logic.eq_refl.
 have A42170 := band_literal choices phase te s (42170%num) (30749%num) 64 _ E42170 T30749 Logic.eq_refl.
 have A42169 := join choices phase te s (42169%num) (42171%num) (42170%num) _ _ E42169 A42171 A42170.
 pose merged := referenceS (Store.acc (21061%num) s) (Store.acc (30749%num) s).
 have M : field te s (42169%num) 64 merged := A42169.
 have H42169 := expand_field te s (42169%num) 64 merged M (size_union _ _).
 pose o := nth false merged.
 have H42050 : field te s (42050%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (42050%num) (42169%num) _ _ E42050 H42169 Logic.eq_refl.
 have H42168 : field te s (42168%num) 2 [::o 13;o 14] := cut_field choices phase te s (42168%num) (42050%num) _ _ 14 13 E42168 H42050.
 have H42167 : field te s (42167%num) 2 [::o 13;o 14] := copy_field choices phase te s (42167%num) (42168%num) _ _ E42167 H42168 Logic.eq_refl.
 have H42084 : field te s (42084%num) 2 [::o 13;o 14] := copy_field choices phase te s (42084%num) (42167%num) _ _ E42084 H42167 Logic.eq_refl.
 have H42036 : field te s (42036%num) 1 [::sd o].
 { have A := CSRPortDecode.CSRPortDecode.right choices phase te s (42036%num) (42084%num) 2 2 [::true;true] (Bcomp Beq) E42036 (proj1 H42084).
   rewrite (proj2 H42084) in A. split; first exact (proj1 E42036). exact A. }
 have H42166 : field te s (42166%num) 1 [::o 63] := cut_field choices phase te s (42166%num) (42050%num) _ _ 63 63 E42166 H42050.
 have H42165 : field te s (42165%num) 1 [::o 63] := copy_field choices phase te s (42165%num) (42166%num) _ _ E42165 H42166 Logic.eq_refl.
 have H42162 : field te s (42162%num) 1 [::o 63] := copy_field choices phase te s (42162%num) (42165%num) _ _ E42162 H42165 Logic.eq_refl.
 have H42164 : field te s (42164%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (42164%num) (42050%num) _ _ 62 43 E42164 H42050.
 have H42163 : field te s (42163%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (42163%num) (42164%num) _ _ E42163 H42164 Logic.eq_refl.
 have H42161 : field te s (42161%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (42161%num) (42163%num) _ _ E42161 H42163 Logic.eq_refl.
 have H42158 : field te s (42158%num) 21 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42158%num) (42162%num) (42161%num) _ _ _ _ E42158 H42162 H42161 Logic.eq_refl Logic.eq_refl.
 have H42160 : field te s (42160%num) 1 [::o 42] := cut_field choices phase te s (42160%num) (42050%num) _ _ 42 42 E42160 H42050.
 have H42159 : field te s (42159%num) 1 [::o 42] := copy_field choices phase te s (42159%num) (42160%num) _ _ E42159 H42160 Logic.eq_refl.
 have H42157 : field te s (42157%num) 1 [::o 42] := copy_field choices phase te s (42157%num) (42159%num) _ _ E42157 H42159 Logic.eq_refl.
 have H42150 : field te s (42150%num) 22 [::o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42150%num) (42158%num) (42157%num) _ _ _ _ E42150 H42158 H42157 Logic.eq_refl Logic.eq_refl.
 have H42156 : field te s (42156%num) 1 [::o 41] := cut_field choices phase te s (42156%num) (42050%num) _ _ 41 41 E42156 H42050.
 have H42155 : field te s (42155%num) 1 [::o 41] := copy_field choices phase te s (42155%num) (42156%num) _ _ E42155 H42156 Logic.eq_refl.
 have H42152 : field te s (42152%num) 1 [::o 41] := copy_field choices phase te s (42152%num) (42155%num) _ _ E42152 H42155 Logic.eq_refl.
 have H42154 : field te s (42154%num) 1 [::o 40] := cut_field choices phase te s (42154%num) (42050%num) _ _ 40 40 E42154 H42050.
 have H42153 : field te s (42153%num) 1 [::o 40] := copy_field choices phase te s (42153%num) (42154%num) _ _ E42153 H42154 Logic.eq_refl.
 have H42151 : field te s (42151%num) 1 [::o 40] := copy_field choices phase te s (42151%num) (42153%num) _ _ E42151 H42153 Logic.eq_refl.
 have H42149 : field te s (42149%num) 2 [::o 40;o 41] := glue choices phase te s (42149%num) (42152%num) (42151%num) _ _ _ _ E42149 H42152 H42151 Logic.eq_refl Logic.eq_refl.
 have H42134 : field te s (42134%num) 24 [::o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42134%num) (42150%num) (42149%num) _ _ _ _ E42134 H42150 H42149 Logic.eq_refl Logic.eq_refl.
 have H42148 : field te s (42148%num) 1 [::o 39] := cut_field choices phase te s (42148%num) (42050%num) _ _ 39 39 E42148 H42050.
 have H42147 : field te s (42147%num) 1 [::o 39] := copy_field choices phase te s (42147%num) (42148%num) _ _ E42147 H42148 Logic.eq_refl.
 have H42144 : field te s (42144%num) 1 [::o 39] := copy_field choices phase te s (42144%num) (42147%num) _ _ E42144 H42147 Logic.eq_refl.
 have H42146 : field te s (42146%num) 1 [::o 38] := cut_field choices phase te s (42146%num) (42050%num) _ _ 38 38 E42146 H42050.
 have H42145 : field te s (42145%num) 1 [::o 38] := copy_field choices phase te s (42145%num) (42146%num) _ _ E42145 H42146 Logic.eq_refl.
 have H42143 : field te s (42143%num) 1 [::o 38] := copy_field choices phase te s (42143%num) (42145%num) _ _ E42143 H42145 Logic.eq_refl.
 have H42136 : field te s (42136%num) 2 [::o 38;o 39] := glue choices phase te s (42136%num) (42144%num) (42143%num) _ _ _ _ E42136 H42144 H42143 Logic.eq_refl Logic.eq_refl.
 have H42142 : field te s (42142%num) 1 [::o 37] := cut_field choices phase te s (42142%num) (42050%num) _ _ 37 37 E42142 H42050.
 have H42141 : field te s (42141%num) 1 [::o 37] := copy_field choices phase te s (42141%num) (42142%num) _ _ E42141 H42142 Logic.eq_refl.
 have H42138 : field te s (42138%num) 1 [::o 37] := copy_field choices phase te s (42138%num) (42141%num) _ _ E42138 H42141 Logic.eq_refl.
 have H42140 : field te s (42140%num) 1 [::o 36] := cut_field choices phase te s (42140%num) (42050%num) _ _ 36 36 E42140 H42050.
 have H42139 : field te s (42139%num) 1 [::o 36] := copy_field choices phase te s (42139%num) (42140%num) _ _ E42139 H42140 Logic.eq_refl.
 have H42137 : field te s (42137%num) 1 [::o 36] := copy_field choices phase te s (42137%num) (42139%num) _ _ E42137 H42139 Logic.eq_refl.
 have H42135 : field te s (42135%num) 2 [::o 36;o 37] := glue choices phase te s (42135%num) (42138%num) (42137%num) _ _ _ _ E42135 H42138 H42137 Logic.eq_refl Logic.eq_refl.
 have H42133 : field te s (42133%num) 4 [::o 36;o 37;o 38;o 39] := glue choices phase te s (42133%num) (42136%num) (42135%num) _ _ _ _ E42133 H42136 H42135 Logic.eq_refl Logic.eq_refl.
 have H42102 : field te s (42102%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42102%num) (42134%num) (42133%num) _ _ _ _ E42102 H42134 H42133 Logic.eq_refl Logic.eq_refl.
 have H42132 : field te s (42132%num) 2 [::o 34;o 35] := cut_field choices phase te s (42132%num) (42050%num) _ _ 35 34 E42132 H42050.
 have H42131 : field te s (42131%num) 2 [::o 34;o 35] := copy_field choices phase te s (42131%num) (42132%num) _ _ E42131 H42132 Logic.eq_refl.
 have H42128 : field te s (42128%num) 2 [::o 34;o 35] := copy_field choices phase te s (42128%num) (42131%num) _ _ E42128 H42131 Logic.eq_refl.
 have H42130 : field te s (42130%num) 2 [::o 32;o 33] := cut_field choices phase te s (42130%num) (42050%num) _ _ 33 32 E42130 H42050.
 have H42129 : field te s (42129%num) 2 [::o 32;o 33] := copy_field choices phase te s (42129%num) (42130%num) _ _ E42129 H42130 Logic.eq_refl.
 have H42127 : field te s (42127%num) 2 [::o 32;o 33] := copy_field choices phase te s (42127%num) (42129%num) _ _ E42127 H42129 Logic.eq_refl.
 have H42120 : field te s (42120%num) 4 [::o 32;o 33;o 34;o 35] := glue choices phase te s (42120%num) (42128%num) (42127%num) _ _ _ _ E42120 H42128 H42127 Logic.eq_refl Logic.eq_refl.
 have H42126 : field te s (42126%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (42126%num) (42050%num) _ _ 31 25 E42126 H42050.
 have H42125 : field te s (42125%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (42125%num) (42126%num) _ _ E42125 H42126 Logic.eq_refl.
 have H42122 : field te s (42122%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (42122%num) (42125%num) _ _ E42122 H42125 Logic.eq_refl.
 have H42124 : field te s (42124%num) 1 [::o 24] := cut_field choices phase te s (42124%num) (42050%num) _ _ 24 24 E42124 H42050.
 have H42123 : field te s (42123%num) 1 [::o 24] := copy_field choices phase te s (42123%num) (42124%num) _ _ E42123 H42124 Logic.eq_refl.
 have H42121 : field te s (42121%num) 1 [::o 24] := copy_field choices phase te s (42121%num) (42123%num) _ _ E42121 H42123 Logic.eq_refl.
 have H42119 : field te s (42119%num) 8 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := glue choices phase te s (42119%num) (42122%num) (42121%num) _ _ _ _ E42119 H42122 H42121 Logic.eq_refl Logic.eq_refl.
 have H42104 : field te s (42104%num) 12 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (42104%num) (42120%num) (42119%num) _ _ _ _ E42104 H42120 H42119 Logic.eq_refl Logic.eq_refl.
 have H42118 : field te s (42118%num) 1 [::o 23] := cut_field choices phase te s (42118%num) (42050%num) _ _ 23 23 E42118 H42050.
 have H42117 : field te s (42117%num) 1 [::o 23] := copy_field choices phase te s (42117%num) (42118%num) _ _ E42117 H42118 Logic.eq_refl.
 have H42114 : field te s (42114%num) 1 [::o 23] := copy_field choices phase te s (42114%num) (42117%num) _ _ E42114 H42117 Logic.eq_refl.
 have H42116 : field te s (42116%num) 1 [::o 22] := cut_field choices phase te s (42116%num) (42050%num) _ _ 22 22 E42116 H42050.
 have H42115 : field te s (42115%num) 1 [::o 22] := copy_field choices phase te s (42115%num) (42116%num) _ _ E42115 H42116 Logic.eq_refl.
 have H42113 : field te s (42113%num) 1 [::o 22] := copy_field choices phase te s (42113%num) (42115%num) _ _ E42113 H42115 Logic.eq_refl.
 have H42106 : field te s (42106%num) 2 [::o 22;o 23] := glue choices phase te s (42106%num) (42114%num) (42113%num) _ _ _ _ E42106 H42114 H42113 Logic.eq_refl Logic.eq_refl.
 have H42112 : field te s (42112%num) 1 [::o 21] := cut_field choices phase te s (42112%num) (42050%num) _ _ 21 21 E42112 H42050.
 have H42111 : field te s (42111%num) 1 [::o 21] := copy_field choices phase te s (42111%num) (42112%num) _ _ E42111 H42112 Logic.eq_refl.
 have H42108 : field te s (42108%num) 1 [::o 21] := copy_field choices phase te s (42108%num) (42111%num) _ _ E42108 H42111 Logic.eq_refl.
 have H42110 : field te s (42110%num) 1 [::o 20] := cut_field choices phase te s (42110%num) (42050%num) _ _ 20 20 E42110 H42050.
 have H42109 : field te s (42109%num) 1 [::o 20] := copy_field choices phase te s (42109%num) (42110%num) _ _ E42109 H42110 Logic.eq_refl.
 have H42107 : field te s (42107%num) 1 [::o 20] := copy_field choices phase te s (42107%num) (42109%num) _ _ E42107 H42109 Logic.eq_refl.
 have H42105 : field te s (42105%num) 2 [::o 20;o 21] := glue choices phase te s (42105%num) (42108%num) (42107%num) _ _ _ _ E42105 H42108 H42107 Logic.eq_refl Logic.eq_refl.
 have H42103 : field te s (42103%num) 4 [::o 20;o 21;o 22;o 23] := glue choices phase te s (42103%num) (42106%num) (42105%num) _ _ _ _ E42103 H42106 H42105 Logic.eq_refl Logic.eq_refl.
 have H42101 : field te s (42101%num) 16 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (42101%num) (42104%num) (42103%num) _ _ _ _ E42101 H42104 H42103 Logic.eq_refl Logic.eq_refl.
 have H42039 : field te s (42039%num) 44 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42039%num) (42102%num) (42101%num) _ _ _ _ E42039 H42102 H42101 Logic.eq_refl Logic.eq_refl.
 have H42100 : field te s (42100%num) 1 [::o 19] := cut_field choices phase te s (42100%num) (42050%num) _ _ 19 19 E42100 H42050.
 have H42099 : field te s (42099%num) 1 [::o 19] := copy_field choices phase te s (42099%num) (42100%num) _ _ E42099 H42100 Logic.eq_refl.
 have H42096 : field te s (42096%num) 1 [::o 19] := copy_field choices phase te s (42096%num) (42099%num) _ _ E42096 H42099 Logic.eq_refl.
 have H42098 : field te s (42098%num) 1 [::o 18] := cut_field choices phase te s (42098%num) (42050%num) _ _ 18 18 E42098 H42050.
 have H42097 : field te s (42097%num) 1 [::o 18] := copy_field choices phase te s (42097%num) (42098%num) _ _ E42097 H42098 Logic.eq_refl.
 have H42095 : field te s (42095%num) 1 [::o 18] := copy_field choices phase te s (42095%num) (42097%num) _ _ E42095 H42097 Logic.eq_refl.
 have H42088 : field te s (42088%num) 2 [::o 18;o 19] := glue choices phase te s (42088%num) (42096%num) (42095%num) _ _ _ _ E42088 H42096 H42095 Logic.eq_refl Logic.eq_refl.
 have H42094 : field te s (42094%num) 1 [::o 17] := cut_field choices phase te s (42094%num) (42050%num) _ _ 17 17 E42094 H42050.
 have H42093 : field te s (42093%num) 1 [::o 17] := copy_field choices phase te s (42093%num) (42094%num) _ _ E42093 H42094 Logic.eq_refl.
 have H42090 : field te s (42090%num) 1 [::o 17] := copy_field choices phase te s (42090%num) (42093%num) _ _ E42090 H42093 Logic.eq_refl.
 have H42092 : field te s (42092%num) 2 [::o 15;o 16] := cut_field choices phase te s (42092%num) (42050%num) _ _ 16 15 E42092 H42050.
 have H42091 : field te s (42091%num) 2 [::o 15;o 16] := copy_field choices phase te s (42091%num) (42092%num) _ _ E42091 H42092 Logic.eq_refl.
 have H42089 : field te s (42089%num) 2 [::o 15;o 16] := copy_field choices phase te s (42089%num) (42091%num) _ _ E42089 H42091 Logic.eq_refl.
 have H42087 : field te s (42087%num) 3 [::o 15;o 16;o 17] := glue choices phase te s (42087%num) (42090%num) (42089%num) _ _ _ _ E42087 H42090 H42089 Logic.eq_refl Logic.eq_refl.
 have H42074 : field te s (42074%num) 5 [::o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42074%num) (42088%num) (42087%num) _ _ _ _ E42074 H42088 H42087 Logic.eq_refl Logic.eq_refl.
 have H42086 : field te s (42086%num) 2 [::o 11;o 12] := cut_field choices phase te s (42086%num) (42050%num) _ _ 12 11 E42086 H42050.
 have H42085 : field te s (42085%num) 2 [::o 11;o 12] := copy_field choices phase te s (42085%num) (42086%num) _ _ E42085 H42086 Logic.eq_refl.
 have H42083 : field te s (42083%num) 2 [::o 11;o 12] := copy_field choices phase te s (42083%num) (42085%num) _ _ E42083 H42085 Logic.eq_refl.
 have H42076 : field te s (42076%num) 4 [::o 11;o 12;o 13;o 14] := glue choices phase te s (42076%num) (42084%num) (42083%num) _ _ _ _ E42076 H42084 H42083 Logic.eq_refl Logic.eq_refl.
 have H42082 : field te s (42082%num) 2 [::o 9;o 10] := cut_field choices phase te s (42082%num) (42050%num) _ _ 10 9 E42082 H42050.
 have H42081 : field te s (42081%num) 2 [::o 9;o 10] := copy_field choices phase te s (42081%num) (42082%num) _ _ E42081 H42082 Logic.eq_refl.
 have H42078 : field te s (42078%num) 2 [::o 9;o 10] := copy_field choices phase te s (42078%num) (42081%num) _ _ E42078 H42081 Logic.eq_refl.
 have H42080 : field te s (42080%num) 1 [::o 8] := cut_field choices phase te s (42080%num) (42050%num) _ _ 8 8 E42080 H42050.
 have H42079 : field te s (42079%num) 1 [::o 8] := copy_field choices phase te s (42079%num) (42080%num) _ _ E42079 H42080 Logic.eq_refl.
 have H42077 : field te s (42077%num) 1 [::o 8] := copy_field choices phase te s (42077%num) (42079%num) _ _ E42077 H42079 Logic.eq_refl.
 have H42075 : field te s (42075%num) 3 [::o 8;o 9;o 10] := glue choices phase te s (42075%num) (42078%num) (42077%num) _ _ _ _ E42075 H42078 H42077 Logic.eq_refl Logic.eq_refl.
 have H42073 : field te s (42073%num) 7 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (42073%num) (42076%num) (42075%num) _ _ _ _ E42073 H42076 H42075 Logic.eq_refl Logic.eq_refl.
 have H42041 : field te s (42041%num) 12 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42041%num) (42074%num) (42073%num) _ _ _ _ E42041 H42074 H42073 Logic.eq_refl Logic.eq_refl.
 have H42072 : field te s (42072%num) 1 [::o 7] := cut_field choices phase te s (42072%num) (42050%num) _ _ 7 7 E42072 H42050.
 have H42071 : field te s (42071%num) 1 [::o 7] := copy_field choices phase te s (42071%num) (42072%num) _ _ E42071 H42072 Logic.eq_refl.
 have H42068 : field te s (42068%num) 1 [::o 7] := copy_field choices phase te s (42068%num) (42071%num) _ _ E42068 H42071 Logic.eq_refl.
 have H42070 : field te s (42070%num) 1 [::o 6] := cut_field choices phase te s (42070%num) (42050%num) _ _ 6 6 E42070 H42050.
 have H42069 : field te s (42069%num) 1 [::o 6] := copy_field choices phase te s (42069%num) (42070%num) _ _ E42069 H42070 Logic.eq_refl.
 have H42067 : field te s (42067%num) 1 [::o 6] := copy_field choices phase te s (42067%num) (42069%num) _ _ E42067 H42069 Logic.eq_refl.
 have H42060 : field te s (42060%num) 2 [::o 6;o 7] := glue choices phase te s (42060%num) (42068%num) (42067%num) _ _ _ _ E42060 H42068 H42067 Logic.eq_refl Logic.eq_refl.
 have H42066 : field te s (42066%num) 1 [::o 5] := cut_field choices phase te s (42066%num) (42050%num) _ _ 5 5 E42066 H42050.
 have H42065 : field te s (42065%num) 1 [::o 5] := copy_field choices phase te s (42065%num) (42066%num) _ _ E42065 H42066 Logic.eq_refl.
 have H42062 : field te s (42062%num) 1 [::o 5] := copy_field choices phase te s (42062%num) (42065%num) _ _ E42062 H42065 Logic.eq_refl.
 have H42064 : field te s (42064%num) 1 [::o 4] := cut_field choices phase te s (42064%num) (42050%num) _ _ 4 4 E42064 H42050.
 have H42063 : field te s (42063%num) 1 [::o 4] := copy_field choices phase te s (42063%num) (42064%num) _ _ E42063 H42064 Logic.eq_refl.
 have H42061 : field te s (42061%num) 1 [::o 4] := copy_field choices phase te s (42061%num) (42063%num) _ _ E42061 H42063 Logic.eq_refl.
 have H42059 : field te s (42059%num) 2 [::o 4;o 5] := glue choices phase te s (42059%num) (42062%num) (42061%num) _ _ _ _ E42059 H42062 H42061 Logic.eq_refl Logic.eq_refl.
 have H42043 : field te s (42043%num) 4 [::o 4;o 5;o 6;o 7] := glue choices phase te s (42043%num) (42060%num) (42059%num) _ _ _ _ E42043 H42060 H42059 Logic.eq_refl Logic.eq_refl.
 have H42058 : field te s (42058%num) 1 [::o 3] := cut_field choices phase te s (42058%num) (42050%num) _ _ 3 3 E42058 H42050.
 have H42057 : field te s (42057%num) 1 [::o 3] := copy_field choices phase te s (42057%num) (42058%num) _ _ E42057 H42058 Logic.eq_refl.
 have H42054 : field te s (42054%num) 1 [::o 3] := copy_field choices phase te s (42054%num) (42057%num) _ _ E42054 H42057 Logic.eq_refl.
 have H42056 : field te s (42056%num) 1 [::o 2] := cut_field choices phase te s (42056%num) (42050%num) _ _ 2 2 E42056 H42050.
 have H42055 : field te s (42055%num) 1 [::o 2] := copy_field choices phase te s (42055%num) (42056%num) _ _ E42055 H42056 Logic.eq_refl.
 have H42053 : field te s (42053%num) 1 [::o 2] := copy_field choices phase te s (42053%num) (42055%num) _ _ E42053 H42055 Logic.eq_refl.
 have H42045 : field te s (42045%num) 2 [::o 2;o 3] := glue choices phase te s (42045%num) (42054%num) (42053%num) _ _ _ _ E42045 H42054 H42053 Logic.eq_refl Logic.eq_refl.
 have H42052 : field te s (42052%num) 1 [::o 1] := cut_field choices phase te s (42052%num) (42050%num) _ _ 1 1 E42052 H42050.
 have H42051 : field te s (42051%num) 1 [::o 1] := copy_field choices phase te s (42051%num) (42052%num) _ _ E42051 H42052 Logic.eq_refl.
 have H42047 : field te s (42047%num) 1 [::o 1] := copy_field choices phase te s (42047%num) (42051%num) _ _ E42047 H42051 Logic.eq_refl.
 have H42049 : field te s (42049%num) 1 [::o 0] := cut_field choices phase te s (42049%num) (42050%num) _ _ 0 0 E42049 H42050.
 have H42048 : field te s (42048%num) 1 [::o 0] := copy_field choices phase te s (42048%num) (42049%num) _ _ E42048 H42049 Logic.eq_refl.
 have H42046 : field te s (42046%num) 1 [::o 0] := copy_field choices phase te s (42046%num) (42048%num) _ _ E42046 H42048 Logic.eq_refl.
 have H42044 : field te s (42044%num) 2 [::o 0;o 1] := glue choices phase te s (42044%num) (42047%num) (42046%num) _ _ _ _ E42044 H42047 H42046 Logic.eq_refl Logic.eq_refl.
 have H42042 : field te s (42042%num) 4 [::o 0;o 1;o 2;o 3] := glue choices phase te s (42042%num) (42045%num) (42044%num) _ _ _ _ E42042 H42045 H42044 Logic.eq_refl Logic.eq_refl.
 have H42040 : field te s (42040%num) 8 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7] := glue choices phase te s (42040%num) (42043%num) (42042%num) _ _ _ _ E42040 H42043 H42042 Logic.eq_refl Logic.eq_refl.
 have H42038 : field te s (42038%num) 20 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42038%num) (42041%num) (42040%num) _ _ _ _ E42038 H42041 H42040 Logic.eq_refl Logic.eq_refl.
 have H42037 : field te s (42037%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42037%num) (42039%num) (42038%num) _ _ _ _ E42037 H42039 H42038 Logic.eq_refl Logic.eq_refl.
 have H42035 : field te s (42035%num) 63 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (42035%num) (42037%num) _ _ 62 0 E42035 H42037.
 have H41750 : field te s (41750%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;sd o] := glue choices phase te s (41750%num) (42036%num) (42035%num) _ _ _ _ E41750 H42036 H42035 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H41750).
Qed.
Definition nodes41751 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_62966;
 lo_module_0_stmt_62967;
 lo_module_0_stmt_62968;
 lo_module_0_stmt_62969;
 lo_module_0_stmt_62970;
 lo_module_0_stmt_62971;
 lo_module_0_stmt_62972;
 lo_module_0_stmt_62973;
 lo_module_0_stmt_62974;
 lo_module_0_stmt_62975;
 lo_module_0_stmt_62976;
 lo_module_0_stmt_62977;
 lo_module_0_stmt_62978;
 lo_module_0_stmt_62979;
 lo_module_0_stmt_62980;
 lo_module_0_stmt_62981;
 lo_module_0_stmt_62982;
 lo_module_0_stmt_62983;
 lo_module_0_stmt_62984;
 lo_module_0_stmt_62985;
 lo_module_0_stmt_62986;
 lo_module_0_stmt_62987;
 lo_module_0_stmt_62988;
 lo_module_0_stmt_62989;
 lo_module_0_stmt_62990;
 lo_module_0_stmt_62991;
 lo_module_0_stmt_62992;
 lo_module_0_stmt_62993;
 lo_module_0_stmt_62994;
 lo_module_0_stmt_62995;
 lo_module_0_stmt_62996;
 lo_module_0_stmt_62997;
 lo_module_0_stmt_62998;
 lo_module_0_stmt_62999;
 lo_module_0_stmt_63000;
 lo_module_0_stmt_63001;
 lo_module_0_stmt_63002;
 lo_module_0_stmt_63003;
 lo_module_0_stmt_63004;
 lo_module_0_stmt_63005;
 lo_module_0_stmt_63006;
 lo_module_0_stmt_63007;
 lo_module_0_stmt_63008;
 lo_module_0_stmt_63009;
 lo_module_0_stmt_63010;
 lo_module_0_stmt_63011;
 lo_module_0_stmt_63012;
 lo_module_0_stmt_63013;
 lo_module_0_stmt_63014;
 lo_module_0_stmt_63015;
 lo_module_0_stmt_63016;
 lo_module_0_stmt_63017;
 lo_module_0_stmt_63018;
 lo_module_0_stmt_63019;
 lo_module_0_stmt_63020;
 lo_module_0_stmt_63021;
 lo_module_0_stmt_63022;
 lo_module_0_stmt_63023;
 lo_module_0_stmt_63024;
 lo_module_0_stmt_63025;
 lo_module_0_stmt_63026;
 lo_module_0_stmt_63027;
 lo_module_0_stmt_63028;
 lo_module_0_stmt_63029;
 lo_module_0_stmt_63030;
 lo_module_0_stmt_63031;
 lo_module_0_stmt_63032;
 lo_module_0_stmt_63033;
 lo_module_0_stmt_63034;
 lo_module_0_stmt_63035;
 lo_module_0_stmt_63036;
 lo_module_0_stmt_63037;
 lo_module_0_stmt_63038;
 lo_module_0_stmt_63039;
 lo_module_0_stmt_63040;
 lo_module_0_stmt_63041;
 lo_module_0_stmt_63042;
 lo_module_0_stmt_63043;
 lo_module_0_stmt_63044;
 lo_module_0_stmt_63045;
 lo_module_0_stmt_63046;
 lo_module_0_stmt_63047;
 lo_module_0_stmt_63048;
 lo_module_0_stmt_63049;
 lo_module_0_stmt_63050;
 lo_module_0_stmt_63051;
 lo_module_0_stmt_63052;
 lo_module_0_stmt_63053;
 lo_module_0_stmt_63054;
 lo_module_0_stmt_63055;
 lo_module_0_stmt_63056;
 lo_module_0_stmt_63057;
 lo_module_0_stmt_63058;
 lo_module_0_stmt_63059;
 lo_module_0_stmt_63060;
 lo_module_0_stmt_63061;
 lo_module_0_stmt_63062;
 lo_module_0_stmt_63063;
 lo_module_0_stmt_63064;
 lo_module_0_stmt_63065;
 lo_module_0_stmt_63066;
 lo_module_0_stmt_63067;
 lo_module_0_stmt_63068;
 lo_module_0_stmt_63069;
 lo_module_0_stmt_63070;
 lo_module_0_stmt_63071;
 lo_module_0_stmt_63072;
 lo_module_0_stmt_63073;
 lo_module_0_stmt_63074;
 lo_module_0_stmt_63075;
 lo_module_0_stmt_63076;
 lo_module_0_stmt_63077;
 lo_module_0_stmt_63078;
 lo_module_0_stmt_63079;
 lo_module_0_stmt_63080;
 lo_module_0_stmt_63081;
 lo_module_0_stmt_63082;
 lo_module_0_stmt_63083;
 lo_module_0_stmt_63084;
 lo_module_0_stmt_63085;
 lo_module_0_stmt_63086;
 lo_module_0_stmt_63087;
 lo_module_0_stmt_63088;
 lo_module_0_stmt_63089;
 lo_module_0_stmt_63090;
 lo_module_0_stmt_63091;
 lo_module_0_stmt_63092;
 lo_module_0_stmt_63093;
 lo_module_0_stmt_63094;
 lo_module_0_stmt_63095;
 lo_module_0_stmt_63096;
 lo_module_0_stmt_63097;
 lo_module_0_stmt_63098;
 lo_module_0_stmt_63099;
 lo_module_0_stmt_63100;
 lo_module_0_stmt_63101;
 lo_module_0_stmt_63102;
 lo_module_0_stmt_63103;
 lo_module_0_stmt_63104].
Lemma eval41751 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes41751 ->
 (Store.acc (41751%num) s) = recompute (referenceM (Store.acc (21061%num) s) (Store.acc (30749%num) s)).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E42034 E].
 destruct E as [E42033 E].
 destruct E as [E42032 E].
 destruct E as [E42031 E].
 destruct E as [E41912 E].
 destruct E as [E42030 E].
 destruct E as [E42029 E].
 destruct E as [E41946 E].
 destruct E as [E41898 E].
 destruct E as [E42028 E].
 destruct E as [E42027 E].
 destruct E as [E42024 E].
 destruct E as [E42026 E].
 destruct E as [E42025 E].
 destruct E as [E42023 E].
 destruct E as [E42020 E].
 destruct E as [E42022 E].
 destruct E as [E42021 E].
 destruct E as [E42019 E].
 destruct E as [E42012 E].
 destruct E as [E42018 E].
 destruct E as [E42017 E].
 destruct E as [E42014 E].
 destruct E as [E42016 E].
 destruct E as [E42015 E].
 destruct E as [E42013 E].
 destruct E as [E42011 E].
 destruct E as [E41996 E].
 destruct E as [E42010 E].
 destruct E as [E42009 E].
 destruct E as [E42006 E].
 destruct E as [E42008 E].
 destruct E as [E42007 E].
 destruct E as [E42005 E].
 destruct E as [E41998 E].
 destruct E as [E42004 E].
 destruct E as [E42003 E].
 destruct E as [E42000 E].
 destruct E as [E42002 E].
 destruct E as [E42001 E].
 destruct E as [E41999 E].
 destruct E as [E41997 E].
 destruct E as [E41995 E].
 destruct E as [E41964 E].
 destruct E as [E41994 E].
 destruct E as [E41993 E].
 destruct E as [E41990 E].
 destruct E as [E41992 E].
 destruct E as [E41991 E].
 destruct E as [E41989 E].
 destruct E as [E41982 E].
 destruct E as [E41988 E].
 destruct E as [E41987 E].
 destruct E as [E41984 E].
 destruct E as [E41986 E].
 destruct E as [E41985 E].
 destruct E as [E41983 E].
 destruct E as [E41981 E].
 destruct E as [E41966 E].
 destruct E as [E41980 E].
 destruct E as [E41979 E].
 destruct E as [E41976 E].
 destruct E as [E41978 E].
 destruct E as [E41977 E].
 destruct E as [E41975 E].
 destruct E as [E41968 E].
 destruct E as [E41974 E].
 destruct E as [E41973 E].
 destruct E as [E41970 E].
 destruct E as [E41972 E].
 destruct E as [E41971 E].
 destruct E as [E41969 E].
 destruct E as [E41967 E].
 destruct E as [E41965 E].
 destruct E as [E41963 E].
 destruct E as [E41901 E].
 destruct E as [E41962 E].
 destruct E as [E41961 E].
 destruct E as [E41958 E].
 destruct E as [E41960 E].
 destruct E as [E41959 E].
 destruct E as [E41957 E].
 destruct E as [E41950 E].
 destruct E as [E41956 E].
 destruct E as [E41955 E].
 destruct E as [E41952 E].
 destruct E as [E41954 E].
 destruct E as [E41953 E].
 destruct E as [E41951 E].
 destruct E as [E41949 E].
 destruct E as [E41936 E].
 destruct E as [E41948 E].
 destruct E as [E41947 E].
 destruct E as [E41945 E].
 destruct E as [E41938 E].
 destruct E as [E41944 E].
 destruct E as [E41943 E].
 destruct E as [E41940 E].
 destruct E as [E41942 E].
 destruct E as [E41941 E].
 destruct E as [E41939 E].
 destruct E as [E41937 E].
 destruct E as [E41935 E].
 destruct E as [E41903 E].
 destruct E as [E41934 E].
 destruct E as [E41933 E].
 destruct E as [E41930 E].
 destruct E as [E41932 E].
 destruct E as [E41931 E].
 destruct E as [E41929 E].
 destruct E as [E41922 E].
 destruct E as [E41928 E].
 destruct E as [E41927 E].
 destruct E as [E41924 E].
 destruct E as [E41926 E].
 destruct E as [E41925 E].
 destruct E as [E41923 E].
 destruct E as [E41921 E].
 destruct E as [E41905 E].
 destruct E as [E41920 E].
 destruct E as [E41919 E].
 destruct E as [E41916 E].
 destruct E as [E41918 E].
 destruct E as [E41917 E].
 destruct E as [E41915 E].
 destruct E as [E41907 E].
 destruct E as [E41914 E].
 destruct E as [E41913 E].
 destruct E as [E41909 E].
 destruct E as [E41911 E].
 destruct E as [E41910 E].
 destruct E as [E41908 E].
 destruct E as [E41906 E].
 destruct E as [E41904 E].
 destruct E as [E41902 E].
 destruct E as [E41900 E].
 destruct E as [E41899 E].
 destruct E as [E41897 E].
 destruct E as [E41751 E].
 have [T42034 V42034] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E42034 Logic.eq_refl.
 have A42033 := band_wire choices phase te s (42033%num) (21061%num) (42034%num) 64 _ E42033 T21061 T42034 V42034 Logic.eq_refl.
 have A42032 := band_literal choices phase te s (42032%num) (30749%num) 64 _ E42032 T30749 Logic.eq_refl.
 have A42031 := join choices phase te s (42031%num) (42033%num) (42032%num) _ _ E42031 A42033 A42032.
 pose merged := referenceM (Store.acc (21061%num) s) (Store.acc (30749%num) s).
 have M : field te s (42031%num) 64 merged := A42031.
 have H42031 := expand_field te s (42031%num) 64 merged M (size_union _ _).
 pose o := nth false merged.
 have H41912 : field te s (41912%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (41912%num) (42031%num) _ _ E41912 H42031 Logic.eq_refl.
 have H42030 : field te s (42030%num) 2 [::o 13;o 14] := cut_field choices phase te s (42030%num) (41912%num) _ _ 14 13 E42030 H41912.
 have H42029 : field te s (42029%num) 2 [::o 13;o 14] := copy_field choices phase te s (42029%num) (42030%num) _ _ E42029 H42030 Logic.eq_refl.
 have H41946 : field te s (41946%num) 2 [::o 13;o 14] := copy_field choices phase te s (41946%num) (42029%num) _ _ E41946 H42029 Logic.eq_refl.
 have H41898 : field te s (41898%num) 1 [::sd o].
 { have A := CSRPortDecode.CSRPortDecode.right choices phase te s (41898%num) (41946%num) 2 2 [::true;true] (Bcomp Beq) E41898 (proj1 H41946).
   rewrite (proj2 H41946) in A. split; first exact (proj1 E41898). exact A. }
 have H42028 : field te s (42028%num) 1 [::o 63] := cut_field choices phase te s (42028%num) (41912%num) _ _ 63 63 E42028 H41912.
 have H42027 : field te s (42027%num) 1 [::o 63] := copy_field choices phase te s (42027%num) (42028%num) _ _ E42027 H42028 Logic.eq_refl.
 have H42024 : field te s (42024%num) 1 [::o 63] := copy_field choices phase te s (42024%num) (42027%num) _ _ E42024 H42027 Logic.eq_refl.
 have H42026 : field te s (42026%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (42026%num) (41912%num) _ _ 62 43 E42026 H41912.
 have H42025 : field te s (42025%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (42025%num) (42026%num) _ _ E42025 H42026 Logic.eq_refl.
 have H42023 : field te s (42023%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (42023%num) (42025%num) _ _ E42023 H42025 Logic.eq_refl.
 have H42020 : field te s (42020%num) 21 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42020%num) (42024%num) (42023%num) _ _ _ _ E42020 H42024 H42023 Logic.eq_refl Logic.eq_refl.
 have H42022 : field te s (42022%num) 1 [::o 42] := cut_field choices phase te s (42022%num) (41912%num) _ _ 42 42 E42022 H41912.
 have H42021 : field te s (42021%num) 1 [::o 42] := copy_field choices phase te s (42021%num) (42022%num) _ _ E42021 H42022 Logic.eq_refl.
 have H42019 : field te s (42019%num) 1 [::o 42] := copy_field choices phase te s (42019%num) (42021%num) _ _ E42019 H42021 Logic.eq_refl.
 have H42012 : field te s (42012%num) 22 [::o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42012%num) (42020%num) (42019%num) _ _ _ _ E42012 H42020 H42019 Logic.eq_refl Logic.eq_refl.
 have H42018 : field te s (42018%num) 1 [::o 41] := cut_field choices phase te s (42018%num) (41912%num) _ _ 41 41 E42018 H41912.
 have H42017 : field te s (42017%num) 1 [::o 41] := copy_field choices phase te s (42017%num) (42018%num) _ _ E42017 H42018 Logic.eq_refl.
 have H42014 : field te s (42014%num) 1 [::o 41] := copy_field choices phase te s (42014%num) (42017%num) _ _ E42014 H42017 Logic.eq_refl.
 have H42016 : field te s (42016%num) 1 [::o 40] := cut_field choices phase te s (42016%num) (41912%num) _ _ 40 40 E42016 H41912.
 have H42015 : field te s (42015%num) 1 [::o 40] := copy_field choices phase te s (42015%num) (42016%num) _ _ E42015 H42016 Logic.eq_refl.
 have H42013 : field te s (42013%num) 1 [::o 40] := copy_field choices phase te s (42013%num) (42015%num) _ _ E42013 H42015 Logic.eq_refl.
 have H42011 : field te s (42011%num) 2 [::o 40;o 41] := glue choices phase te s (42011%num) (42014%num) (42013%num) _ _ _ _ E42011 H42014 H42013 Logic.eq_refl Logic.eq_refl.
 have H41996 : field te s (41996%num) 24 [::o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (41996%num) (42012%num) (42011%num) _ _ _ _ E41996 H42012 H42011 Logic.eq_refl Logic.eq_refl.
 have H42010 : field te s (42010%num) 1 [::o 39] := cut_field choices phase te s (42010%num) (41912%num) _ _ 39 39 E42010 H41912.
 have H42009 : field te s (42009%num) 1 [::o 39] := copy_field choices phase te s (42009%num) (42010%num) _ _ E42009 H42010 Logic.eq_refl.
 have H42006 : field te s (42006%num) 1 [::o 39] := copy_field choices phase te s (42006%num) (42009%num) _ _ E42006 H42009 Logic.eq_refl.
 have H42008 : field te s (42008%num) 1 [::o 38] := cut_field choices phase te s (42008%num) (41912%num) _ _ 38 38 E42008 H41912.
 have H42007 : field te s (42007%num) 1 [::o 38] := copy_field choices phase te s (42007%num) (42008%num) _ _ E42007 H42008 Logic.eq_refl.
 have H42005 : field te s (42005%num) 1 [::o 38] := copy_field choices phase te s (42005%num) (42007%num) _ _ E42005 H42007 Logic.eq_refl.
 have H41998 : field te s (41998%num) 2 [::o 38;o 39] := glue choices phase te s (41998%num) (42006%num) (42005%num) _ _ _ _ E41998 H42006 H42005 Logic.eq_refl Logic.eq_refl.
 have H42004 : field te s (42004%num) 1 [::o 37] := cut_field choices phase te s (42004%num) (41912%num) _ _ 37 37 E42004 H41912.
 have H42003 : field te s (42003%num) 1 [::o 37] := copy_field choices phase te s (42003%num) (42004%num) _ _ E42003 H42004 Logic.eq_refl.
 have H42000 : field te s (42000%num) 1 [::o 37] := copy_field choices phase te s (42000%num) (42003%num) _ _ E42000 H42003 Logic.eq_refl.
 have H42002 : field te s (42002%num) 1 [::o 36] := cut_field choices phase te s (42002%num) (41912%num) _ _ 36 36 E42002 H41912.
 have H42001 : field te s (42001%num) 1 [::o 36] := copy_field choices phase te s (42001%num) (42002%num) _ _ E42001 H42002 Logic.eq_refl.
 have H41999 : field te s (41999%num) 1 [::o 36] := copy_field choices phase te s (41999%num) (42001%num) _ _ E41999 H42001 Logic.eq_refl.
 have H41997 : field te s (41997%num) 2 [::o 36;o 37] := glue choices phase te s (41997%num) (42000%num) (41999%num) _ _ _ _ E41997 H42000 H41999 Logic.eq_refl Logic.eq_refl.
 have H41995 : field te s (41995%num) 4 [::o 36;o 37;o 38;o 39] := glue choices phase te s (41995%num) (41998%num) (41997%num) _ _ _ _ E41995 H41998 H41997 Logic.eq_refl Logic.eq_refl.
 have H41964 : field te s (41964%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (41964%num) (41996%num) (41995%num) _ _ _ _ E41964 H41996 H41995 Logic.eq_refl Logic.eq_refl.
 have H41994 : field te s (41994%num) 2 [::o 34;o 35] := cut_field choices phase te s (41994%num) (41912%num) _ _ 35 34 E41994 H41912.
 have H41993 : field te s (41993%num) 2 [::o 34;o 35] := copy_field choices phase te s (41993%num) (41994%num) _ _ E41993 H41994 Logic.eq_refl.
 have H41990 : field te s (41990%num) 2 [::o 34;o 35] := copy_field choices phase te s (41990%num) (41993%num) _ _ E41990 H41993 Logic.eq_refl.
 have H41992 : field te s (41992%num) 2 [::o 32;o 33] := cut_field choices phase te s (41992%num) (41912%num) _ _ 33 32 E41992 H41912.
 have H41991 : field te s (41991%num) 2 [::o 32;o 33] := copy_field choices phase te s (41991%num) (41992%num) _ _ E41991 H41992 Logic.eq_refl.
 have H41989 : field te s (41989%num) 2 [::o 32;o 33] := copy_field choices phase te s (41989%num) (41991%num) _ _ E41989 H41991 Logic.eq_refl.
 have H41982 : field te s (41982%num) 4 [::o 32;o 33;o 34;o 35] := glue choices phase te s (41982%num) (41990%num) (41989%num) _ _ _ _ E41982 H41990 H41989 Logic.eq_refl Logic.eq_refl.
 have H41988 : field te s (41988%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (41988%num) (41912%num) _ _ 31 25 E41988 H41912.
 have H41987 : field te s (41987%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (41987%num) (41988%num) _ _ E41987 H41988 Logic.eq_refl.
 have H41984 : field te s (41984%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (41984%num) (41987%num) _ _ E41984 H41987 Logic.eq_refl.
 have H41986 : field te s (41986%num) 1 [::o 24] := cut_field choices phase te s (41986%num) (41912%num) _ _ 24 24 E41986 H41912.
 have H41985 : field te s (41985%num) 1 [::o 24] := copy_field choices phase te s (41985%num) (41986%num) _ _ E41985 H41986 Logic.eq_refl.
 have H41983 : field te s (41983%num) 1 [::o 24] := copy_field choices phase te s (41983%num) (41985%num) _ _ E41983 H41985 Logic.eq_refl.
 have H41981 : field te s (41981%num) 8 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := glue choices phase te s (41981%num) (41984%num) (41983%num) _ _ _ _ E41981 H41984 H41983 Logic.eq_refl Logic.eq_refl.
 have H41966 : field te s (41966%num) 12 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (41966%num) (41982%num) (41981%num) _ _ _ _ E41966 H41982 H41981 Logic.eq_refl Logic.eq_refl.
 have H41980 : field te s (41980%num) 1 [::o 23] := cut_field choices phase te s (41980%num) (41912%num) _ _ 23 23 E41980 H41912.
 have H41979 : field te s (41979%num) 1 [::o 23] := copy_field choices phase te s (41979%num) (41980%num) _ _ E41979 H41980 Logic.eq_refl.
 have H41976 : field te s (41976%num) 1 [::o 23] := copy_field choices phase te s (41976%num) (41979%num) _ _ E41976 H41979 Logic.eq_refl.
 have H41978 : field te s (41978%num) 1 [::o 22] := cut_field choices phase te s (41978%num) (41912%num) _ _ 22 22 E41978 H41912.
 have H41977 : field te s (41977%num) 1 [::o 22] := copy_field choices phase te s (41977%num) (41978%num) _ _ E41977 H41978 Logic.eq_refl.
 have H41975 : field te s (41975%num) 1 [::o 22] := copy_field choices phase te s (41975%num) (41977%num) _ _ E41975 H41977 Logic.eq_refl.
 have H41968 : field te s (41968%num) 2 [::o 22;o 23] := glue choices phase te s (41968%num) (41976%num) (41975%num) _ _ _ _ E41968 H41976 H41975 Logic.eq_refl Logic.eq_refl.
 have H41974 : field te s (41974%num) 1 [::o 21] := cut_field choices phase te s (41974%num) (41912%num) _ _ 21 21 E41974 H41912.
 have H41973 : field te s (41973%num) 1 [::o 21] := copy_field choices phase te s (41973%num) (41974%num) _ _ E41973 H41974 Logic.eq_refl.
 have H41970 : field te s (41970%num) 1 [::o 21] := copy_field choices phase te s (41970%num) (41973%num) _ _ E41970 H41973 Logic.eq_refl.
 have H41972 : field te s (41972%num) 1 [::o 20] := cut_field choices phase te s (41972%num) (41912%num) _ _ 20 20 E41972 H41912.
 have H41971 : field te s (41971%num) 1 [::o 20] := copy_field choices phase te s (41971%num) (41972%num) _ _ E41971 H41972 Logic.eq_refl.
 have H41969 : field te s (41969%num) 1 [::o 20] := copy_field choices phase te s (41969%num) (41971%num) _ _ E41969 H41971 Logic.eq_refl.
 have H41967 : field te s (41967%num) 2 [::o 20;o 21] := glue choices phase te s (41967%num) (41970%num) (41969%num) _ _ _ _ E41967 H41970 H41969 Logic.eq_refl Logic.eq_refl.
 have H41965 : field te s (41965%num) 4 [::o 20;o 21;o 22;o 23] := glue choices phase te s (41965%num) (41968%num) (41967%num) _ _ _ _ E41965 H41968 H41967 Logic.eq_refl Logic.eq_refl.
 have H41963 : field te s (41963%num) 16 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (41963%num) (41966%num) (41965%num) _ _ _ _ E41963 H41966 H41965 Logic.eq_refl Logic.eq_refl.
 have H41901 : field te s (41901%num) 44 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (41901%num) (41964%num) (41963%num) _ _ _ _ E41901 H41964 H41963 Logic.eq_refl Logic.eq_refl.
 have H41962 : field te s (41962%num) 1 [::o 19] := cut_field choices phase te s (41962%num) (41912%num) _ _ 19 19 E41962 H41912.
 have H41961 : field te s (41961%num) 1 [::o 19] := copy_field choices phase te s (41961%num) (41962%num) _ _ E41961 H41962 Logic.eq_refl.
 have H41958 : field te s (41958%num) 1 [::o 19] := copy_field choices phase te s (41958%num) (41961%num) _ _ E41958 H41961 Logic.eq_refl.
 have H41960 : field te s (41960%num) 1 [::o 18] := cut_field choices phase te s (41960%num) (41912%num) _ _ 18 18 E41960 H41912.
 have H41959 : field te s (41959%num) 1 [::o 18] := copy_field choices phase te s (41959%num) (41960%num) _ _ E41959 H41960 Logic.eq_refl.
 have H41957 : field te s (41957%num) 1 [::o 18] := copy_field choices phase te s (41957%num) (41959%num) _ _ E41957 H41959 Logic.eq_refl.
 have H41950 : field te s (41950%num) 2 [::o 18;o 19] := glue choices phase te s (41950%num) (41958%num) (41957%num) _ _ _ _ E41950 H41958 H41957 Logic.eq_refl Logic.eq_refl.
 have H41956 : field te s (41956%num) 1 [::o 17] := cut_field choices phase te s (41956%num) (41912%num) _ _ 17 17 E41956 H41912.
 have H41955 : field te s (41955%num) 1 [::o 17] := copy_field choices phase te s (41955%num) (41956%num) _ _ E41955 H41956 Logic.eq_refl.
 have H41952 : field te s (41952%num) 1 [::o 17] := copy_field choices phase te s (41952%num) (41955%num) _ _ E41952 H41955 Logic.eq_refl.
 have H41954 : field te s (41954%num) 2 [::o 15;o 16] := cut_field choices phase te s (41954%num) (41912%num) _ _ 16 15 E41954 H41912.
 have H41953 : field te s (41953%num) 2 [::o 15;o 16] := copy_field choices phase te s (41953%num) (41954%num) _ _ E41953 H41954 Logic.eq_refl.
 have H41951 : field te s (41951%num) 2 [::o 15;o 16] := copy_field choices phase te s (41951%num) (41953%num) _ _ E41951 H41953 Logic.eq_refl.
 have H41949 : field te s (41949%num) 3 [::o 15;o 16;o 17] := glue choices phase te s (41949%num) (41952%num) (41951%num) _ _ _ _ E41949 H41952 H41951 Logic.eq_refl Logic.eq_refl.
 have H41936 : field te s (41936%num) 5 [::o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (41936%num) (41950%num) (41949%num) _ _ _ _ E41936 H41950 H41949 Logic.eq_refl Logic.eq_refl.
 have H41948 : field te s (41948%num) 2 [::o 11;o 12] := cut_field choices phase te s (41948%num) (41912%num) _ _ 12 11 E41948 H41912.
 have H41947 : field te s (41947%num) 2 [::o 11;o 12] := copy_field choices phase te s (41947%num) (41948%num) _ _ E41947 H41948 Logic.eq_refl.
 have H41945 : field te s (41945%num) 2 [::o 11;o 12] := copy_field choices phase te s (41945%num) (41947%num) _ _ E41945 H41947 Logic.eq_refl.
 have H41938 : field te s (41938%num) 4 [::o 11;o 12;o 13;o 14] := glue choices phase te s (41938%num) (41946%num) (41945%num) _ _ _ _ E41938 H41946 H41945 Logic.eq_refl Logic.eq_refl.
 have H41944 : field te s (41944%num) 2 [::o 9;o 10] := cut_field choices phase te s (41944%num) (41912%num) _ _ 10 9 E41944 H41912.
 have H41943 : field te s (41943%num) 2 [::o 9;o 10] := copy_field choices phase te s (41943%num) (41944%num) _ _ E41943 H41944 Logic.eq_refl.
 have H41940 : field te s (41940%num) 2 [::o 9;o 10] := copy_field choices phase te s (41940%num) (41943%num) _ _ E41940 H41943 Logic.eq_refl.
 have H41942 : field te s (41942%num) 1 [::o 8] := cut_field choices phase te s (41942%num) (41912%num) _ _ 8 8 E41942 H41912.
 have H41941 : field te s (41941%num) 1 [::o 8] := copy_field choices phase te s (41941%num) (41942%num) _ _ E41941 H41942 Logic.eq_refl.
 have H41939 : field te s (41939%num) 1 [::o 8] := copy_field choices phase te s (41939%num) (41941%num) _ _ E41939 H41941 Logic.eq_refl.
 have H41937 : field te s (41937%num) 3 [::o 8;o 9;o 10] := glue choices phase te s (41937%num) (41940%num) (41939%num) _ _ _ _ E41937 H41940 H41939 Logic.eq_refl Logic.eq_refl.
 have H41935 : field te s (41935%num) 7 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (41935%num) (41938%num) (41937%num) _ _ _ _ E41935 H41938 H41937 Logic.eq_refl Logic.eq_refl.
 have H41903 : field te s (41903%num) 12 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (41903%num) (41936%num) (41935%num) _ _ _ _ E41903 H41936 H41935 Logic.eq_refl Logic.eq_refl.
 have H41934 : field te s (41934%num) 1 [::o 7] := cut_field choices phase te s (41934%num) (41912%num) _ _ 7 7 E41934 H41912.
 have H41933 : field te s (41933%num) 1 [::o 7] := copy_field choices phase te s (41933%num) (41934%num) _ _ E41933 H41934 Logic.eq_refl.
 have H41930 : field te s (41930%num) 1 [::o 7] := copy_field choices phase te s (41930%num) (41933%num) _ _ E41930 H41933 Logic.eq_refl.
 have H41932 : field te s (41932%num) 1 [::o 6] := cut_field choices phase te s (41932%num) (41912%num) _ _ 6 6 E41932 H41912.
 have H41931 : field te s (41931%num) 1 [::o 6] := copy_field choices phase te s (41931%num) (41932%num) _ _ E41931 H41932 Logic.eq_refl.
 have H41929 : field te s (41929%num) 1 [::o 6] := copy_field choices phase te s (41929%num) (41931%num) _ _ E41929 H41931 Logic.eq_refl.
 have H41922 : field te s (41922%num) 2 [::o 6;o 7] := glue choices phase te s (41922%num) (41930%num) (41929%num) _ _ _ _ E41922 H41930 H41929 Logic.eq_refl Logic.eq_refl.
 have H41928 : field te s (41928%num) 1 [::o 5] := cut_field choices phase te s (41928%num) (41912%num) _ _ 5 5 E41928 H41912.
 have H41927 : field te s (41927%num) 1 [::o 5] := copy_field choices phase te s (41927%num) (41928%num) _ _ E41927 H41928 Logic.eq_refl.
 have H41924 : field te s (41924%num) 1 [::o 5] := copy_field choices phase te s (41924%num) (41927%num) _ _ E41924 H41927 Logic.eq_refl.
 have H41926 : field te s (41926%num) 1 [::o 4] := cut_field choices phase te s (41926%num) (41912%num) _ _ 4 4 E41926 H41912.
 have H41925 : field te s (41925%num) 1 [::o 4] := copy_field choices phase te s (41925%num) (41926%num) _ _ E41925 H41926 Logic.eq_refl.
 have H41923 : field te s (41923%num) 1 [::o 4] := copy_field choices phase te s (41923%num) (41925%num) _ _ E41923 H41925 Logic.eq_refl.
 have H41921 : field te s (41921%num) 2 [::o 4;o 5] := glue choices phase te s (41921%num) (41924%num) (41923%num) _ _ _ _ E41921 H41924 H41923 Logic.eq_refl Logic.eq_refl.
 have H41905 : field te s (41905%num) 4 [::o 4;o 5;o 6;o 7] := glue choices phase te s (41905%num) (41922%num) (41921%num) _ _ _ _ E41905 H41922 H41921 Logic.eq_refl Logic.eq_refl.
 have H41920 : field te s (41920%num) 1 [::o 3] := cut_field choices phase te s (41920%num) (41912%num) _ _ 3 3 E41920 H41912.
 have H41919 : field te s (41919%num) 1 [::o 3] := copy_field choices phase te s (41919%num) (41920%num) _ _ E41919 H41920 Logic.eq_refl.
 have H41916 : field te s (41916%num) 1 [::o 3] := copy_field choices phase te s (41916%num) (41919%num) _ _ E41916 H41919 Logic.eq_refl.
 have H41918 : field te s (41918%num) 1 [::o 2] := cut_field choices phase te s (41918%num) (41912%num) _ _ 2 2 E41918 H41912.
 have H41917 : field te s (41917%num) 1 [::o 2] := copy_field choices phase te s (41917%num) (41918%num) _ _ E41917 H41918 Logic.eq_refl.
 have H41915 : field te s (41915%num) 1 [::o 2] := copy_field choices phase te s (41915%num) (41917%num) _ _ E41915 H41917 Logic.eq_refl.
 have H41907 : field te s (41907%num) 2 [::o 2;o 3] := glue choices phase te s (41907%num) (41916%num) (41915%num) _ _ _ _ E41907 H41916 H41915 Logic.eq_refl Logic.eq_refl.
 have H41914 : field te s (41914%num) 1 [::o 1] := cut_field choices phase te s (41914%num) (41912%num) _ _ 1 1 E41914 H41912.
 have H41913 : field te s (41913%num) 1 [::o 1] := copy_field choices phase te s (41913%num) (41914%num) _ _ E41913 H41914 Logic.eq_refl.
 have H41909 : field te s (41909%num) 1 [::o 1] := copy_field choices phase te s (41909%num) (41913%num) _ _ E41909 H41913 Logic.eq_refl.
 have H41911 : field te s (41911%num) 1 [::o 0] := cut_field choices phase te s (41911%num) (41912%num) _ _ 0 0 E41911 H41912.
 have H41910 : field te s (41910%num) 1 [::o 0] := copy_field choices phase te s (41910%num) (41911%num) _ _ E41910 H41911 Logic.eq_refl.
 have H41908 : field te s (41908%num) 1 [::o 0] := copy_field choices phase te s (41908%num) (41910%num) _ _ E41908 H41910 Logic.eq_refl.
 have H41906 : field te s (41906%num) 2 [::o 0;o 1] := glue choices phase te s (41906%num) (41909%num) (41908%num) _ _ _ _ E41906 H41909 H41908 Logic.eq_refl Logic.eq_refl.
 have H41904 : field te s (41904%num) 4 [::o 0;o 1;o 2;o 3] := glue choices phase te s (41904%num) (41907%num) (41906%num) _ _ _ _ E41904 H41907 H41906 Logic.eq_refl Logic.eq_refl.
 have H41902 : field te s (41902%num) 8 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7] := glue choices phase te s (41902%num) (41905%num) (41904%num) _ _ _ _ E41902 H41905 H41904 Logic.eq_refl Logic.eq_refl.
 have H41900 : field te s (41900%num) 20 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (41900%num) (41903%num) (41902%num) _ _ _ _ E41900 H41903 H41902 Logic.eq_refl Logic.eq_refl.
 have H41899 : field te s (41899%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (41899%num) (41901%num) (41900%num) _ _ _ _ E41899 H41901 H41900 Logic.eq_refl Logic.eq_refl.
 have H41897 : field te s (41897%num) 63 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (41897%num) (41899%num) _ _ 62 0 E41897 H41899.
 have H41751 : field te s (41751%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;sd o] := glue choices phase te s (41751%num) (41898%num) (41897%num) _ _ _ _ E41751 H41898 H41897 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H41751).
Qed.
Definition nodes41757 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_63106;
 lo_module_0_stmt_63107;
 lo_module_0_stmt_63108;
 lo_module_0_stmt_63109;
 lo_module_0_stmt_63110;
 lo_module_0_stmt_63111;
 lo_module_0_stmt_63112;
 lo_module_0_stmt_63113;
 lo_module_0_stmt_63114;
 lo_module_0_stmt_63115;
 lo_module_0_stmt_63116;
 lo_module_0_stmt_63117;
 lo_module_0_stmt_63118;
 lo_module_0_stmt_63119;
 lo_module_0_stmt_63120;
 lo_module_0_stmt_63121;
 lo_module_0_stmt_63122;
 lo_module_0_stmt_63123;
 lo_module_0_stmt_63124;
 lo_module_0_stmt_63125;
 lo_module_0_stmt_63126;
 lo_module_0_stmt_63127;
 lo_module_0_stmt_63128;
 lo_module_0_stmt_63129;
 lo_module_0_stmt_63130;
 lo_module_0_stmt_63131;
 lo_module_0_stmt_63132;
 lo_module_0_stmt_63133;
 lo_module_0_stmt_63134;
 lo_module_0_stmt_63135;
 lo_module_0_stmt_63136;
 lo_module_0_stmt_63137;
 lo_module_0_stmt_63138;
 lo_module_0_stmt_63139;
 lo_module_0_stmt_63140;
 lo_module_0_stmt_63141;
 lo_module_0_stmt_63142;
 lo_module_0_stmt_63143;
 lo_module_0_stmt_63144;
 lo_module_0_stmt_63145;
 lo_module_0_stmt_63146;
 lo_module_0_stmt_63147;
 lo_module_0_stmt_63148;
 lo_module_0_stmt_63149;
 lo_module_0_stmt_63150;
 lo_module_0_stmt_63151;
 lo_module_0_stmt_63152;
 lo_module_0_stmt_63153;
 lo_module_0_stmt_63154;
 lo_module_0_stmt_63155;
 lo_module_0_stmt_63156;
 lo_module_0_stmt_63157;
 lo_module_0_stmt_63158;
 lo_module_0_stmt_63159;
 lo_module_0_stmt_63160;
 lo_module_0_stmt_63161;
 lo_module_0_stmt_63162;
 lo_module_0_stmt_63163;
 lo_module_0_stmt_63164;
 lo_module_0_stmt_63165;
 lo_module_0_stmt_63166;
 lo_module_0_stmt_63167;
 lo_module_0_stmt_63168;
 lo_module_0_stmt_63169;
 lo_module_0_stmt_63170;
 lo_module_0_stmt_63171;
 lo_module_0_stmt_63172;
 lo_module_0_stmt_63173;
 lo_module_0_stmt_63174;
 lo_module_0_stmt_63175;
 lo_module_0_stmt_63176;
 lo_module_0_stmt_63177;
 lo_module_0_stmt_63178;
 lo_module_0_stmt_63179;
 lo_module_0_stmt_63180;
 lo_module_0_stmt_63181;
 lo_module_0_stmt_63182;
 lo_module_0_stmt_63183;
 lo_module_0_stmt_63184;
 lo_module_0_stmt_63185;
 lo_module_0_stmt_63186;
 lo_module_0_stmt_63187;
 lo_module_0_stmt_63188;
 lo_module_0_stmt_63189;
 lo_module_0_stmt_63190;
 lo_module_0_stmt_63191;
 lo_module_0_stmt_63192;
 lo_module_0_stmt_63193;
 lo_module_0_stmt_63194;
 lo_module_0_stmt_63195;
 lo_module_0_stmt_63196;
 lo_module_0_stmt_63197;
 lo_module_0_stmt_63198;
 lo_module_0_stmt_63199;
 lo_module_0_stmt_63200;
 lo_module_0_stmt_63201;
 lo_module_0_stmt_63202;
 lo_module_0_stmt_63203;
 lo_module_0_stmt_63204;
 lo_module_0_stmt_63205;
 lo_module_0_stmt_63206;
 lo_module_0_stmt_63207;
 lo_module_0_stmt_63208;
 lo_module_0_stmt_63209;
 lo_module_0_stmt_63210;
 lo_module_0_stmt_63211;
 lo_module_0_stmt_63212;
 lo_module_0_stmt_63213;
 lo_module_0_stmt_63214;
 lo_module_0_stmt_63215;
 lo_module_0_stmt_63216;
 lo_module_0_stmt_63217;
 lo_module_0_stmt_63218;
 lo_module_0_stmt_63219;
 lo_module_0_stmt_63220;
 lo_module_0_stmt_63221;
 lo_module_0_stmt_63222;
 lo_module_0_stmt_63223;
 lo_module_0_stmt_63224;
 lo_module_0_stmt_63225;
 lo_module_0_stmt_63226;
 lo_module_0_stmt_63227;
 lo_module_0_stmt_63228;
 lo_module_0_stmt_63229;
 lo_module_0_stmt_63230;
 lo_module_0_stmt_63231;
 lo_module_0_stmt_63232;
 lo_module_0_stmt_63233;
 lo_module_0_stmt_63234;
 lo_module_0_stmt_63235;
 lo_module_0_stmt_63236;
 lo_module_0_stmt_63237;
 lo_module_0_stmt_63238;
 lo_module_0_stmt_63239;
 lo_module_0_stmt_63240;
 lo_module_0_stmt_63241;
 lo_module_0_stmt_63242;
 lo_module_0_stmt_63243;
 lo_module_0_stmt_63244;
 lo_module_0_stmt_63245].
Lemma eval41757 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes41757 ->
 (Store.acc (41757%num) s) = recompute (referenceS (Store.acc (21061%num) s) (Store.acc (30773%num) s)).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E41896 E].
 destruct E as [E41894 E].
 destruct E as [E41895 E].
 destruct E as [E41893 E].
 destruct E as [E41892 E].
 destruct E as [E41773 E].
 destruct E as [E41891 E].
 destruct E as [E41890 E].
 destruct E as [E41807 E].
 destruct E as [E41759 E].
 destruct E as [E41889 E].
 destruct E as [E41888 E].
 destruct E as [E41885 E].
 destruct E as [E41887 E].
 destruct E as [E41886 E].
 destruct E as [E41884 E].
 destruct E as [E41881 E].
 destruct E as [E41883 E].
 destruct E as [E41882 E].
 destruct E as [E41880 E].
 destruct E as [E41873 E].
 destruct E as [E41879 E].
 destruct E as [E41878 E].
 destruct E as [E41875 E].
 destruct E as [E41877 E].
 destruct E as [E41876 E].
 destruct E as [E41874 E].
 destruct E as [E41872 E].
 destruct E as [E41857 E].
 destruct E as [E41871 E].
 destruct E as [E41870 E].
 destruct E as [E41867 E].
 destruct E as [E41869 E].
 destruct E as [E41868 E].
 destruct E as [E41866 E].
 destruct E as [E41859 E].
 destruct E as [E41865 E].
 destruct E as [E41864 E].
 destruct E as [E41861 E].
 destruct E as [E41863 E].
 destruct E as [E41862 E].
 destruct E as [E41860 E].
 destruct E as [E41858 E].
 destruct E as [E41856 E].
 destruct E as [E41825 E].
 destruct E as [E41855 E].
 destruct E as [E41854 E].
 destruct E as [E41851 E].
 destruct E as [E41853 E].
 destruct E as [E41852 E].
 destruct E as [E41850 E].
 destruct E as [E41843 E].
 destruct E as [E41849 E].
 destruct E as [E41848 E].
 destruct E as [E41845 E].
 destruct E as [E41847 E].
 destruct E as [E41846 E].
 destruct E as [E41844 E].
 destruct E as [E41842 E].
 destruct E as [E41827 E].
 destruct E as [E41841 E].
 destruct E as [E41840 E].
 destruct E as [E41837 E].
 destruct E as [E41839 E].
 destruct E as [E41838 E].
 destruct E as [E41836 E].
 destruct E as [E41829 E].
 destruct E as [E41835 E].
 destruct E as [E41834 E].
 destruct E as [E41831 E].
 destruct E as [E41833 E].
 destruct E as [E41832 E].
 destruct E as [E41830 E].
 destruct E as [E41828 E].
 destruct E as [E41826 E].
 destruct E as [E41824 E].
 destruct E as [E41762 E].
 destruct E as [E41823 E].
 destruct E as [E41822 E].
 destruct E as [E41819 E].
 destruct E as [E41821 E].
 destruct E as [E41820 E].
 destruct E as [E41818 E].
 destruct E as [E41811 E].
 destruct E as [E41817 E].
 destruct E as [E41816 E].
 destruct E as [E41813 E].
 destruct E as [E41815 E].
 destruct E as [E41814 E].
 destruct E as [E41812 E].
 destruct E as [E41810 E].
 destruct E as [E41797 E].
 destruct E as [E41809 E].
 destruct E as [E41808 E].
 destruct E as [E41806 E].
 destruct E as [E41799 E].
 destruct E as [E41805 E].
 destruct E as [E41804 E].
 destruct E as [E41801 E].
 destruct E as [E41803 E].
 destruct E as [E41802 E].
 destruct E as [E41800 E].
 destruct E as [E41798 E].
 destruct E as [E41796 E].
 destruct E as [E41764 E].
 destruct E as [E41795 E].
 destruct E as [E41794 E].
 destruct E as [E41791 E].
 destruct E as [E41793 E].
 destruct E as [E41792 E].
 destruct E as [E41790 E].
 destruct E as [E41783 E].
 destruct E as [E41789 E].
 destruct E as [E41788 E].
 destruct E as [E41785 E].
 destruct E as [E41787 E].
 destruct E as [E41786 E].
 destruct E as [E41784 E].
 destruct E as [E41782 E].
 destruct E as [E41766 E].
 destruct E as [E41781 E].
 destruct E as [E41780 E].
 destruct E as [E41777 E].
 destruct E as [E41779 E].
 destruct E as [E41778 E].
 destruct E as [E41776 E].
 destruct E as [E41768 E].
 destruct E as [E41775 E].
 destruct E as [E41774 E].
 destruct E as [E41770 E].
 destruct E as [E41772 E].
 destruct E as [E41771 E].
 destruct E as [E41769 E].
 destruct E as [E41767 E].
 destruct E as [E41765 E].
 destruct E as [E41763 E].
 destruct E as [E41761 E].
 destruct E as [E41760 E].
 destruct E as [E41758 E].
 destruct E as [E41757 E].
 have Alias := copy_field choices phase te s (41895%num) (30773%num) 64 (Store.acc (30773%num) s) E41895 (conj T30773 Logic.eq_refl) W30773.
 have T41895 := proj1 Alias.
 have [T41896 V41896] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E41896 Logic.eq_refl.
 have A41894 := band_wire choices phase te s (41894%num) (21061%num) (41896%num) 64 _ E41894 T21061 T41896 V41896 Logic.eq_refl.
 have A41893 := band_literal choices phase te s (41893%num) (41895%num) 64 _ E41893 T41895 Logic.eq_refl.
 have A41892 := join choices phase te s (41892%num) (41894%num) (41893%num) _ _ E41892 A41894 A41893.
 rewrite (proj2 Alias) in A41892.
 pose merged := referenceS (Store.acc (21061%num) s) (Store.acc (30773%num) s).
 have M : field te s (41892%num) 64 merged := A41892.
 have H41892 := expand_field te s (41892%num) 64 merged M (size_union _ _).
 pose o := nth false merged.
 have H41773 : field te s (41773%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (41773%num) (41892%num) _ _ E41773 H41892 Logic.eq_refl.
 have H41891 : field te s (41891%num) 2 [::o 13;o 14] := cut_field choices phase te s (41891%num) (41773%num) _ _ 14 13 E41891 H41773.
 have H41890 : field te s (41890%num) 2 [::o 13;o 14] := copy_field choices phase te s (41890%num) (41891%num) _ _ E41890 H41891 Logic.eq_refl.
 have H41807 : field te s (41807%num) 2 [::o 13;o 14] := copy_field choices phase te s (41807%num) (41890%num) _ _ E41807 H41890 Logic.eq_refl.
 have H41759 : field te s (41759%num) 1 [::sd o].
 { have A := CSRPortDecode.CSRPortDecode.right choices phase te s (41759%num) (41807%num) 2 2 [::true;true] (Bcomp Beq) E41759 (proj1 H41807).
   rewrite (proj2 H41807) in A. split; first exact (proj1 E41759). exact A. }
 have H41889 : field te s (41889%num) 1 [::o 63] := cut_field choices phase te s (41889%num) (41773%num) _ _ 63 63 E41889 H41773.
 have H41888 : field te s (41888%num) 1 [::o 63] := copy_field choices phase te s (41888%num) (41889%num) _ _ E41888 H41889 Logic.eq_refl.
 have H41885 : field te s (41885%num) 1 [::o 63] := copy_field choices phase te s (41885%num) (41888%num) _ _ E41885 H41888 Logic.eq_refl.
 have H41887 : field te s (41887%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (41887%num) (41773%num) _ _ 62 43 E41887 H41773.
 have H41886 : field te s (41886%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (41886%num) (41887%num) _ _ E41886 H41887 Logic.eq_refl.
 have H41884 : field te s (41884%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (41884%num) (41886%num) _ _ E41884 H41886 Logic.eq_refl.
 have H41881 : field te s (41881%num) 21 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (41881%num) (41885%num) (41884%num) _ _ _ _ E41881 H41885 H41884 Logic.eq_refl Logic.eq_refl.
 have H41883 : field te s (41883%num) 1 [::o 42] := cut_field choices phase te s (41883%num) (41773%num) _ _ 42 42 E41883 H41773.
 have H41882 : field te s (41882%num) 1 [::o 42] := copy_field choices phase te s (41882%num) (41883%num) _ _ E41882 H41883 Logic.eq_refl.
 have H41880 : field te s (41880%num) 1 [::o 42] := copy_field choices phase te s (41880%num) (41882%num) _ _ E41880 H41882 Logic.eq_refl.
 have H41873 : field te s (41873%num) 22 [::o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (41873%num) (41881%num) (41880%num) _ _ _ _ E41873 H41881 H41880 Logic.eq_refl Logic.eq_refl.
 have H41879 : field te s (41879%num) 1 [::o 41] := cut_field choices phase te s (41879%num) (41773%num) _ _ 41 41 E41879 H41773.
 have H41878 : field te s (41878%num) 1 [::o 41] := copy_field choices phase te s (41878%num) (41879%num) _ _ E41878 H41879 Logic.eq_refl.
 have H41875 : field te s (41875%num) 1 [::o 41] := copy_field choices phase te s (41875%num) (41878%num) _ _ E41875 H41878 Logic.eq_refl.
 have H41877 : field te s (41877%num) 1 [::o 40] := cut_field choices phase te s (41877%num) (41773%num) _ _ 40 40 E41877 H41773.
 have H41876 : field te s (41876%num) 1 [::o 40] := copy_field choices phase te s (41876%num) (41877%num) _ _ E41876 H41877 Logic.eq_refl.
 have H41874 : field te s (41874%num) 1 [::o 40] := copy_field choices phase te s (41874%num) (41876%num) _ _ E41874 H41876 Logic.eq_refl.
 have H41872 : field te s (41872%num) 2 [::o 40;o 41] := glue choices phase te s (41872%num) (41875%num) (41874%num) _ _ _ _ E41872 H41875 H41874 Logic.eq_refl Logic.eq_refl.
 have H41857 : field te s (41857%num) 24 [::o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (41857%num) (41873%num) (41872%num) _ _ _ _ E41857 H41873 H41872 Logic.eq_refl Logic.eq_refl.
 have H41871 : field te s (41871%num) 1 [::o 39] := cut_field choices phase te s (41871%num) (41773%num) _ _ 39 39 E41871 H41773.
 have H41870 : field te s (41870%num) 1 [::o 39] := copy_field choices phase te s (41870%num) (41871%num) _ _ E41870 H41871 Logic.eq_refl.
 have H41867 : field te s (41867%num) 1 [::o 39] := copy_field choices phase te s (41867%num) (41870%num) _ _ E41867 H41870 Logic.eq_refl.
 have H41869 : field te s (41869%num) 1 [::o 38] := cut_field choices phase te s (41869%num) (41773%num) _ _ 38 38 E41869 H41773.
 have H41868 : field te s (41868%num) 1 [::o 38] := copy_field choices phase te s (41868%num) (41869%num) _ _ E41868 H41869 Logic.eq_refl.
 have H41866 : field te s (41866%num) 1 [::o 38] := copy_field choices phase te s (41866%num) (41868%num) _ _ E41866 H41868 Logic.eq_refl.
 have H41859 : field te s (41859%num) 2 [::o 38;o 39] := glue choices phase te s (41859%num) (41867%num) (41866%num) _ _ _ _ E41859 H41867 H41866 Logic.eq_refl Logic.eq_refl.
 have H41865 : field te s (41865%num) 1 [::o 37] := cut_field choices phase te s (41865%num) (41773%num) _ _ 37 37 E41865 H41773.
 have H41864 : field te s (41864%num) 1 [::o 37] := copy_field choices phase te s (41864%num) (41865%num) _ _ E41864 H41865 Logic.eq_refl.
 have H41861 : field te s (41861%num) 1 [::o 37] := copy_field choices phase te s (41861%num) (41864%num) _ _ E41861 H41864 Logic.eq_refl.
 have H41863 : field te s (41863%num) 1 [::o 36] := cut_field choices phase te s (41863%num) (41773%num) _ _ 36 36 E41863 H41773.
 have H41862 : field te s (41862%num) 1 [::o 36] := copy_field choices phase te s (41862%num) (41863%num) _ _ E41862 H41863 Logic.eq_refl.
 have H41860 : field te s (41860%num) 1 [::o 36] := copy_field choices phase te s (41860%num) (41862%num) _ _ E41860 H41862 Logic.eq_refl.
 have H41858 : field te s (41858%num) 2 [::o 36;o 37] := glue choices phase te s (41858%num) (41861%num) (41860%num) _ _ _ _ E41858 H41861 H41860 Logic.eq_refl Logic.eq_refl.
 have H41856 : field te s (41856%num) 4 [::o 36;o 37;o 38;o 39] := glue choices phase te s (41856%num) (41859%num) (41858%num) _ _ _ _ E41856 H41859 H41858 Logic.eq_refl Logic.eq_refl.
 have H41825 : field te s (41825%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (41825%num) (41857%num) (41856%num) _ _ _ _ E41825 H41857 H41856 Logic.eq_refl Logic.eq_refl.
 have H41855 : field te s (41855%num) 2 [::o 34;o 35] := cut_field choices phase te s (41855%num) (41773%num) _ _ 35 34 E41855 H41773.
 have H41854 : field te s (41854%num) 2 [::o 34;o 35] := copy_field choices phase te s (41854%num) (41855%num) _ _ E41854 H41855 Logic.eq_refl.
 have H41851 : field te s (41851%num) 2 [::o 34;o 35] := copy_field choices phase te s (41851%num) (41854%num) _ _ E41851 H41854 Logic.eq_refl.
 have H41853 : field te s (41853%num) 2 [::o 32;o 33] := cut_field choices phase te s (41853%num) (41773%num) _ _ 33 32 E41853 H41773.
 have H41852 : field te s (41852%num) 2 [::o 32;o 33] := copy_field choices phase te s (41852%num) (41853%num) _ _ E41852 H41853 Logic.eq_refl.
 have H41850 : field te s (41850%num) 2 [::o 32;o 33] := copy_field choices phase te s (41850%num) (41852%num) _ _ E41850 H41852 Logic.eq_refl.
 have H41843 : field te s (41843%num) 4 [::o 32;o 33;o 34;o 35] := glue choices phase te s (41843%num) (41851%num) (41850%num) _ _ _ _ E41843 H41851 H41850 Logic.eq_refl Logic.eq_refl.
 have H41849 : field te s (41849%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (41849%num) (41773%num) _ _ 31 25 E41849 H41773.
 have H41848 : field te s (41848%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (41848%num) (41849%num) _ _ E41848 H41849 Logic.eq_refl.
 have H41845 : field te s (41845%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (41845%num) (41848%num) _ _ E41845 H41848 Logic.eq_refl.
 have H41847 : field te s (41847%num) 1 [::o 24] := cut_field choices phase te s (41847%num) (41773%num) _ _ 24 24 E41847 H41773.
 have H41846 : field te s (41846%num) 1 [::o 24] := copy_field choices phase te s (41846%num) (41847%num) _ _ E41846 H41847 Logic.eq_refl.
 have H41844 : field te s (41844%num) 1 [::o 24] := copy_field choices phase te s (41844%num) (41846%num) _ _ E41844 H41846 Logic.eq_refl.
 have H41842 : field te s (41842%num) 8 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := glue choices phase te s (41842%num) (41845%num) (41844%num) _ _ _ _ E41842 H41845 H41844 Logic.eq_refl Logic.eq_refl.
 have H41827 : field te s (41827%num) 12 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (41827%num) (41843%num) (41842%num) _ _ _ _ E41827 H41843 H41842 Logic.eq_refl Logic.eq_refl.
 have H41841 : field te s (41841%num) 1 [::o 23] := cut_field choices phase te s (41841%num) (41773%num) _ _ 23 23 E41841 H41773.
 have H41840 : field te s (41840%num) 1 [::o 23] := copy_field choices phase te s (41840%num) (41841%num) _ _ E41840 H41841 Logic.eq_refl.
 have H41837 : field te s (41837%num) 1 [::o 23] := copy_field choices phase te s (41837%num) (41840%num) _ _ E41837 H41840 Logic.eq_refl.
 have H41839 : field te s (41839%num) 1 [::o 22] := cut_field choices phase te s (41839%num) (41773%num) _ _ 22 22 E41839 H41773.
 have H41838 : field te s (41838%num) 1 [::o 22] := copy_field choices phase te s (41838%num) (41839%num) _ _ E41838 H41839 Logic.eq_refl.
 have H41836 : field te s (41836%num) 1 [::o 22] := copy_field choices phase te s (41836%num) (41838%num) _ _ E41836 H41838 Logic.eq_refl.
 have H41829 : field te s (41829%num) 2 [::o 22;o 23] := glue choices phase te s (41829%num) (41837%num) (41836%num) _ _ _ _ E41829 H41837 H41836 Logic.eq_refl Logic.eq_refl.
 have H41835 : field te s (41835%num) 1 [::o 21] := cut_field choices phase te s (41835%num) (41773%num) _ _ 21 21 E41835 H41773.
 have H41834 : field te s (41834%num) 1 [::o 21] := copy_field choices phase te s (41834%num) (41835%num) _ _ E41834 H41835 Logic.eq_refl.
 have H41831 : field te s (41831%num) 1 [::o 21] := copy_field choices phase te s (41831%num) (41834%num) _ _ E41831 H41834 Logic.eq_refl.
 have H41833 : field te s (41833%num) 1 [::o 20] := cut_field choices phase te s (41833%num) (41773%num) _ _ 20 20 E41833 H41773.
 have H41832 : field te s (41832%num) 1 [::o 20] := copy_field choices phase te s (41832%num) (41833%num) _ _ E41832 H41833 Logic.eq_refl.
 have H41830 : field te s (41830%num) 1 [::o 20] := copy_field choices phase te s (41830%num) (41832%num) _ _ E41830 H41832 Logic.eq_refl.
 have H41828 : field te s (41828%num) 2 [::o 20;o 21] := glue choices phase te s (41828%num) (41831%num) (41830%num) _ _ _ _ E41828 H41831 H41830 Logic.eq_refl Logic.eq_refl.
 have H41826 : field te s (41826%num) 4 [::o 20;o 21;o 22;o 23] := glue choices phase te s (41826%num) (41829%num) (41828%num) _ _ _ _ E41826 H41829 H41828 Logic.eq_refl Logic.eq_refl.
 have H41824 : field te s (41824%num) 16 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (41824%num) (41827%num) (41826%num) _ _ _ _ E41824 H41827 H41826 Logic.eq_refl Logic.eq_refl.
 have H41762 : field te s (41762%num) 44 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (41762%num) (41825%num) (41824%num) _ _ _ _ E41762 H41825 H41824 Logic.eq_refl Logic.eq_refl.
 have H41823 : field te s (41823%num) 1 [::o 19] := cut_field choices phase te s (41823%num) (41773%num) _ _ 19 19 E41823 H41773.
 have H41822 : field te s (41822%num) 1 [::o 19] := copy_field choices phase te s (41822%num) (41823%num) _ _ E41822 H41823 Logic.eq_refl.
 have H41819 : field te s (41819%num) 1 [::o 19] := copy_field choices phase te s (41819%num) (41822%num) _ _ E41819 H41822 Logic.eq_refl.
 have H41821 : field te s (41821%num) 1 [::o 18] := cut_field choices phase te s (41821%num) (41773%num) _ _ 18 18 E41821 H41773.
 have H41820 : field te s (41820%num) 1 [::o 18] := copy_field choices phase te s (41820%num) (41821%num) _ _ E41820 H41821 Logic.eq_refl.
 have H41818 : field te s (41818%num) 1 [::o 18] := copy_field choices phase te s (41818%num) (41820%num) _ _ E41818 H41820 Logic.eq_refl.
 have H41811 : field te s (41811%num) 2 [::o 18;o 19] := glue choices phase te s (41811%num) (41819%num) (41818%num) _ _ _ _ E41811 H41819 H41818 Logic.eq_refl Logic.eq_refl.
 have H41817 : field te s (41817%num) 1 [::o 17] := cut_field choices phase te s (41817%num) (41773%num) _ _ 17 17 E41817 H41773.
 have H41816 : field te s (41816%num) 1 [::o 17] := copy_field choices phase te s (41816%num) (41817%num) _ _ E41816 H41817 Logic.eq_refl.
 have H41813 : field te s (41813%num) 1 [::o 17] := copy_field choices phase te s (41813%num) (41816%num) _ _ E41813 H41816 Logic.eq_refl.
 have H41815 : field te s (41815%num) 2 [::o 15;o 16] := cut_field choices phase te s (41815%num) (41773%num) _ _ 16 15 E41815 H41773.
 have H41814 : field te s (41814%num) 2 [::o 15;o 16] := copy_field choices phase te s (41814%num) (41815%num) _ _ E41814 H41815 Logic.eq_refl.
 have H41812 : field te s (41812%num) 2 [::o 15;o 16] := copy_field choices phase te s (41812%num) (41814%num) _ _ E41812 H41814 Logic.eq_refl.
 have H41810 : field te s (41810%num) 3 [::o 15;o 16;o 17] := glue choices phase te s (41810%num) (41813%num) (41812%num) _ _ _ _ E41810 H41813 H41812 Logic.eq_refl Logic.eq_refl.
 have H41797 : field te s (41797%num) 5 [::o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (41797%num) (41811%num) (41810%num) _ _ _ _ E41797 H41811 H41810 Logic.eq_refl Logic.eq_refl.
 have H41809 : field te s (41809%num) 2 [::o 11;o 12] := cut_field choices phase te s (41809%num) (41773%num) _ _ 12 11 E41809 H41773.
 have H41808 : field te s (41808%num) 2 [::o 11;o 12] := copy_field choices phase te s (41808%num) (41809%num) _ _ E41808 H41809 Logic.eq_refl.
 have H41806 : field te s (41806%num) 2 [::o 11;o 12] := copy_field choices phase te s (41806%num) (41808%num) _ _ E41806 H41808 Logic.eq_refl.
 have H41799 : field te s (41799%num) 4 [::o 11;o 12;o 13;o 14] := glue choices phase te s (41799%num) (41807%num) (41806%num) _ _ _ _ E41799 H41807 H41806 Logic.eq_refl Logic.eq_refl.
 have H41805 : field te s (41805%num) 2 [::o 9;o 10] := cut_field choices phase te s (41805%num) (41773%num) _ _ 10 9 E41805 H41773.
 have H41804 : field te s (41804%num) 2 [::o 9;o 10] := copy_field choices phase te s (41804%num) (41805%num) _ _ E41804 H41805 Logic.eq_refl.
 have H41801 : field te s (41801%num) 2 [::o 9;o 10] := copy_field choices phase te s (41801%num) (41804%num) _ _ E41801 H41804 Logic.eq_refl.
 have H41803 : field te s (41803%num) 1 [::o 8] := cut_field choices phase te s (41803%num) (41773%num) _ _ 8 8 E41803 H41773.
 have H41802 : field te s (41802%num) 1 [::o 8] := copy_field choices phase te s (41802%num) (41803%num) _ _ E41802 H41803 Logic.eq_refl.
 have H41800 : field te s (41800%num) 1 [::o 8] := copy_field choices phase te s (41800%num) (41802%num) _ _ E41800 H41802 Logic.eq_refl.
 have H41798 : field te s (41798%num) 3 [::o 8;o 9;o 10] := glue choices phase te s (41798%num) (41801%num) (41800%num) _ _ _ _ E41798 H41801 H41800 Logic.eq_refl Logic.eq_refl.
 have H41796 : field te s (41796%num) 7 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (41796%num) (41799%num) (41798%num) _ _ _ _ E41796 H41799 H41798 Logic.eq_refl Logic.eq_refl.
 have H41764 : field te s (41764%num) 12 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (41764%num) (41797%num) (41796%num) _ _ _ _ E41764 H41797 H41796 Logic.eq_refl Logic.eq_refl.
 have H41795 : field te s (41795%num) 1 [::o 7] := cut_field choices phase te s (41795%num) (41773%num) _ _ 7 7 E41795 H41773.
 have H41794 : field te s (41794%num) 1 [::o 7] := copy_field choices phase te s (41794%num) (41795%num) _ _ E41794 H41795 Logic.eq_refl.
 have H41791 : field te s (41791%num) 1 [::o 7] := copy_field choices phase te s (41791%num) (41794%num) _ _ E41791 H41794 Logic.eq_refl.
 have H41793 : field te s (41793%num) 1 [::o 6] := cut_field choices phase te s (41793%num) (41773%num) _ _ 6 6 E41793 H41773.
 have H41792 : field te s (41792%num) 1 [::o 6] := copy_field choices phase te s (41792%num) (41793%num) _ _ E41792 H41793 Logic.eq_refl.
 have H41790 : field te s (41790%num) 1 [::o 6] := copy_field choices phase te s (41790%num) (41792%num) _ _ E41790 H41792 Logic.eq_refl.
 have H41783 : field te s (41783%num) 2 [::o 6;o 7] := glue choices phase te s (41783%num) (41791%num) (41790%num) _ _ _ _ E41783 H41791 H41790 Logic.eq_refl Logic.eq_refl.
 have H41789 : field te s (41789%num) 1 [::o 5] := cut_field choices phase te s (41789%num) (41773%num) _ _ 5 5 E41789 H41773.
 have H41788 : field te s (41788%num) 1 [::o 5] := copy_field choices phase te s (41788%num) (41789%num) _ _ E41788 H41789 Logic.eq_refl.
 have H41785 : field te s (41785%num) 1 [::o 5] := copy_field choices phase te s (41785%num) (41788%num) _ _ E41785 H41788 Logic.eq_refl.
 have H41787 : field te s (41787%num) 1 [::o 4] := cut_field choices phase te s (41787%num) (41773%num) _ _ 4 4 E41787 H41773.
 have H41786 : field te s (41786%num) 1 [::o 4] := copy_field choices phase te s (41786%num) (41787%num) _ _ E41786 H41787 Logic.eq_refl.
 have H41784 : field te s (41784%num) 1 [::o 4] := copy_field choices phase te s (41784%num) (41786%num) _ _ E41784 H41786 Logic.eq_refl.
 have H41782 : field te s (41782%num) 2 [::o 4;o 5] := glue choices phase te s (41782%num) (41785%num) (41784%num) _ _ _ _ E41782 H41785 H41784 Logic.eq_refl Logic.eq_refl.
 have H41766 : field te s (41766%num) 4 [::o 4;o 5;o 6;o 7] := glue choices phase te s (41766%num) (41783%num) (41782%num) _ _ _ _ E41766 H41783 H41782 Logic.eq_refl Logic.eq_refl.
 have H41781 : field te s (41781%num) 1 [::o 3] := cut_field choices phase te s (41781%num) (41773%num) _ _ 3 3 E41781 H41773.
 have H41780 : field te s (41780%num) 1 [::o 3] := copy_field choices phase te s (41780%num) (41781%num) _ _ E41780 H41781 Logic.eq_refl.
 have H41777 : field te s (41777%num) 1 [::o 3] := copy_field choices phase te s (41777%num) (41780%num) _ _ E41777 H41780 Logic.eq_refl.
 have H41779 : field te s (41779%num) 1 [::o 2] := cut_field choices phase te s (41779%num) (41773%num) _ _ 2 2 E41779 H41773.
 have H41778 : field te s (41778%num) 1 [::o 2] := copy_field choices phase te s (41778%num) (41779%num) _ _ E41778 H41779 Logic.eq_refl.
 have H41776 : field te s (41776%num) 1 [::o 2] := copy_field choices phase te s (41776%num) (41778%num) _ _ E41776 H41778 Logic.eq_refl.
 have H41768 : field te s (41768%num) 2 [::o 2;o 3] := glue choices phase te s (41768%num) (41777%num) (41776%num) _ _ _ _ E41768 H41777 H41776 Logic.eq_refl Logic.eq_refl.
 have H41775 : field te s (41775%num) 1 [::o 1] := cut_field choices phase te s (41775%num) (41773%num) _ _ 1 1 E41775 H41773.
 have H41774 : field te s (41774%num) 1 [::o 1] := copy_field choices phase te s (41774%num) (41775%num) _ _ E41774 H41775 Logic.eq_refl.
 have H41770 : field te s (41770%num) 1 [::o 1] := copy_field choices phase te s (41770%num) (41774%num) _ _ E41770 H41774 Logic.eq_refl.
 have H41772 : field te s (41772%num) 1 [::o 0] := cut_field choices phase te s (41772%num) (41773%num) _ _ 0 0 E41772 H41773.
 have H41771 : field te s (41771%num) 1 [::o 0] := copy_field choices phase te s (41771%num) (41772%num) _ _ E41771 H41772 Logic.eq_refl.
 have H41769 : field te s (41769%num) 1 [::o 0] := copy_field choices phase te s (41769%num) (41771%num) _ _ E41769 H41771 Logic.eq_refl.
 have H41767 : field te s (41767%num) 2 [::o 0;o 1] := glue choices phase te s (41767%num) (41770%num) (41769%num) _ _ _ _ E41767 H41770 H41769 Logic.eq_refl Logic.eq_refl.
 have H41765 : field te s (41765%num) 4 [::o 0;o 1;o 2;o 3] := glue choices phase te s (41765%num) (41768%num) (41767%num) _ _ _ _ E41765 H41768 H41767 Logic.eq_refl Logic.eq_refl.
 have H41763 : field te s (41763%num) 8 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7] := glue choices phase te s (41763%num) (41766%num) (41765%num) _ _ _ _ E41763 H41766 H41765 Logic.eq_refl Logic.eq_refl.
 have H41761 : field te s (41761%num) 20 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (41761%num) (41764%num) (41763%num) _ _ _ _ E41761 H41764 H41763 Logic.eq_refl Logic.eq_refl.
 have H41760 : field te s (41760%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (41760%num) (41762%num) (41761%num) _ _ _ _ E41760 H41762 H41761 Logic.eq_refl Logic.eq_refl.
 have H41758 : field te s (41758%num) 63 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (41758%num) (41760%num) _ _ 62 0 E41758 H41760.
 have H41757 : field te s (41757%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;sd o] := glue choices phase te s (41757%num) (41759%num) (41758%num) _ _ _ _ E41757 H41759 H41758 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H41757).
Qed.
Definition nodes43401 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_61405;
 lo_module_0_stmt_61406;
 lo_module_0_stmt_61407;
 lo_module_0_stmt_61408;
 lo_module_0_stmt_61409;
 lo_module_0_stmt_61410;
 lo_module_0_stmt_61422;
 lo_module_0_stmt_61444;
 lo_module_0_stmt_61445;
 lo_module_0_stmt_61446;
 lo_module_0_stmt_61443;
 lo_module_0_stmt_61531;
 lo_module_0_stmt_61532;
 lo_module_0_stmt_61442;
 lo_module_0_stmt_61533;
 lo_module_0_stmt_61534;
 lo_module_0_stmt_61535;
 lo_module_0_stmt_61441;
 lo_module_0_stmt_61536;
 lo_module_0_stmt_61537;
 lo_module_0_stmt_61538;
 lo_module_0_stmt_61440;
 lo_module_0_stmt_61526;
 lo_module_0_stmt_61527;
 lo_module_0_stmt_61439;
 lo_module_0_stmt_61528;
 lo_module_0_stmt_61529;
 lo_module_0_stmt_61530;
 lo_module_0_stmt_61539;
 lo_module_0_stmt_61438;
 lo_module_0_stmt_61520;
 lo_module_0_stmt_61521;
 lo_module_0_stmt_61437;
 lo_module_0_stmt_61522;
 lo_module_0_stmt_61523;
 lo_module_0_stmt_61524;
 lo_module_0_stmt_61436;
 lo_module_0_stmt_61515;
 lo_module_0_stmt_61516;
 lo_module_0_stmt_61435;
 lo_module_0_stmt_61517;
 lo_module_0_stmt_61518;
 lo_module_0_stmt_61519;
 lo_module_0_stmt_61525;
 lo_module_0_stmt_61540;
 lo_module_0_stmt_61434;
 lo_module_0_stmt_61508;
 lo_module_0_stmt_61509;
 lo_module_0_stmt_61433;
 lo_module_0_stmt_61510;
 lo_module_0_stmt_61511;
 lo_module_0_stmt_61512;
 lo_module_0_stmt_61432;
 lo_module_0_stmt_61503;
 lo_module_0_stmt_61504;
 lo_module_0_stmt_61431;
 lo_module_0_stmt_61505;
 lo_module_0_stmt_61506;
 lo_module_0_stmt_61507;
 lo_module_0_stmt_61513;
 lo_module_0_stmt_61430;
 lo_module_0_stmt_61497;
 lo_module_0_stmt_61498;
 lo_module_0_stmt_61429;
 lo_module_0_stmt_61499;
 lo_module_0_stmt_61500;
 lo_module_0_stmt_61501;
 lo_module_0_stmt_61428;
 lo_module_0_stmt_61492;
 lo_module_0_stmt_61493;
 lo_module_0_stmt_61427;
 lo_module_0_stmt_61494;
 lo_module_0_stmt_61495;
 lo_module_0_stmt_61496;
 lo_module_0_stmt_61502;
 lo_module_0_stmt_61514;
 lo_module_0_stmt_61541;
 lo_module_0_stmt_61426;
 lo_module_0_stmt_61484;
 lo_module_0_stmt_61485;
 lo_module_0_stmt_61425;
 lo_module_0_stmt_61486;
 lo_module_0_stmt_61487;
 lo_module_0_stmt_61488;
 lo_module_0_stmt_61424;
 lo_module_0_stmt_61479;
 lo_module_0_stmt_61480;
 lo_module_0_stmt_61423;
 lo_module_0_stmt_61481;
 lo_module_0_stmt_61482;
 lo_module_0_stmt_61483;
 lo_module_0_stmt_61489;
 lo_module_0_stmt_61421;
 lo_module_0_stmt_61475;
 lo_module_0_stmt_61476;
 lo_module_0_stmt_61477;
 lo_module_0_stmt_61420;
 lo_module_0_stmt_61470;
 lo_module_0_stmt_61471;
 lo_module_0_stmt_61419;
 lo_module_0_stmt_61472;
 lo_module_0_stmt_61473;
 lo_module_0_stmt_61474;
 lo_module_0_stmt_61478;
 lo_module_0_stmt_61490;
 lo_module_0_stmt_61418;
 lo_module_0_stmt_61463;
 lo_module_0_stmt_61464;
 lo_module_0_stmt_61417;
 lo_module_0_stmt_61465;
 lo_module_0_stmt_61466;
 lo_module_0_stmt_61467;
 lo_module_0_stmt_61416;
 lo_module_0_stmt_61458;
 lo_module_0_stmt_61459;
 lo_module_0_stmt_61415;
 lo_module_0_stmt_61460;
 lo_module_0_stmt_61461;
 lo_module_0_stmt_61462;
 lo_module_0_stmt_61468;
 lo_module_0_stmt_61414;
 lo_module_0_stmt_61452;
 lo_module_0_stmt_61453;
 lo_module_0_stmt_61413;
 lo_module_0_stmt_61454;
 lo_module_0_stmt_61455;
 lo_module_0_stmt_61456;
 lo_module_0_stmt_61412;
 lo_module_0_stmt_61447;
 lo_module_0_stmt_61448;
 lo_module_0_stmt_61411;
 lo_module_0_stmt_61449;
 lo_module_0_stmt_61450;
 lo_module_0_stmt_61451;
 lo_module_0_stmt_61457;
 lo_module_0_stmt_61469;
 lo_module_0_stmt_61491;
 lo_module_0_stmt_61542;
 lo_module_0_stmt_61543;
 lo_module_0_stmt_61544].
Lemma eval43401 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes43401 ->
 (Store.acc (43401%num) s) = recompute (referenceM (Store.acc (21061%num) s) (Store.acc (30773%num) s)).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E43540 E].
 destruct E as [E43538 E].
 destruct E as [E43539 E].
 destruct E as [E43537 E].
 destruct E as [E43536 E].
 destruct E as [E43535 E].
 destruct E as [E43534 E].
 destruct E as [E43533 E].
 destruct E as [E43494 E].
 destruct E as [E43403 E].
 destruct E as [E43422 E].
 destruct E as [E43421 E].
 destruct E as [E43418 E].
 destruct E as [E43420 E].
 destruct E as [E43419 E].
 destruct E as [E43417 E].
 destruct E as [E43414 E].
 destruct E as [E43416 E].
 destruct E as [E43415 E].
 destruct E as [E43413 E].
 destruct E as [E43412 E].
 destruct E as [E43428 E].
 destruct E as [E43427 E].
 destruct E as [E43424 E].
 destruct E as [E43426 E].
 destruct E as [E43425 E].
 destruct E as [E43423 E].
 destruct E as [E43411 E].
 destruct E as [E43410 E].
 destruct E as [E43436 E].
 destruct E as [E43435 E].
 destruct E as [E43432 E].
 destruct E as [E43434 E].
 destruct E as [E43433 E].
 destruct E as [E43431 E].
 destruct E as [E43430 E].
 destruct E as [E43442 E].
 destruct E as [E43441 E].
 destruct E as [E43438 E].
 destruct E as [E43440 E].
 destruct E as [E43439 E].
 destruct E as [E43437 E].
 destruct E as [E43429 E].
 destruct E as [E43409 E].
 destruct E as [E43408 E].
 destruct E as [E43452 E].
 destruct E as [E43451 E].
 destruct E as [E43448 E].
 destruct E as [E43450 E].
 destruct E as [E43449 E].
 destruct E as [E43447 E].
 destruct E as [E43446 E].
 destruct E as [E43458 E].
 destruct E as [E43457 E].
 destruct E as [E43454 E].
 destruct E as [E43456 E].
 destruct E as [E43455 E].
 destruct E as [E43453 E].
 destruct E as [E43445 E].
 destruct E as [E43444 E].
 destruct E as [E43466 E].
 destruct E as [E43465 E].
 destruct E as [E43462 E].
 destruct E as [E43464 E].
 destruct E as [E43463 E].
 destruct E as [E43461 E].
 destruct E as [E43460 E].
 destruct E as [E43472 E].
 destruct E as [E43471 E].
 destruct E as [E43468 E].
 destruct E as [E43470 E].
 destruct E as [E43469 E].
 destruct E as [E43467 E].
 destruct E as [E43459 E].
 destruct E as [E43443 E].
 destruct E as [E43407 E].
 destruct E as [E43406 E].
 destruct E as [E43484 E].
 destruct E as [E43483 E].
 destruct E as [E43480 E].
 destruct E as [E43482 E].
 destruct E as [E43481 E].
 destruct E as [E43479 E].
 destruct E as [E43478 E].
 destruct E as [E43490 E].
 destruct E as [E43489 E].
 destruct E as [E43486 E].
 destruct E as [E43488 E].
 destruct E as [E43487 E].
 destruct E as [E43485 E].
 destruct E as [E43477 E].
 destruct E as [E43476 E].
 destruct E as [E43496 E].
 destruct E as [E43495 E].
 destruct E as [E43493 E].
 destruct E as [E43492 E].
 destruct E as [E43502 E].
 destruct E as [E43501 E].
 destruct E as [E43498 E].
 destruct E as [E43500 E].
 destruct E as [E43499 E].
 destruct E as [E43497 E].
 destruct E as [E43491 E].
 destruct E as [E43475 E].
 destruct E as [E43474 E].
 destruct E as [E43512 E].
 destruct E as [E43511 E].
 destruct E as [E43508 E].
 destruct E as [E43510 E].
 destruct E as [E43509 E].
 destruct E as [E43507 E].
 destruct E as [E43506 E].
 destruct E as [E43518 E].
 destruct E as [E43517 E].
 destruct E as [E43514 E].
 destruct E as [E43516 E].
 destruct E as [E43515 E].
 destruct E as [E43513 E].
 destruct E as [E43505 E].
 destruct E as [E43504 E].
 destruct E as [E43526 E].
 destruct E as [E43525 E].
 destruct E as [E43522 E].
 destruct E as [E43524 E].
 destruct E as [E43523 E].
 destruct E as [E43521 E].
 destruct E as [E43520 E].
 destruct E as [E43532 E].
 destruct E as [E43531 E].
 destruct E as [E43528 E].
 destruct E as [E43530 E].
 destruct E as [E43529 E].
 destruct E as [E43527 E].
 destruct E as [E43519 E].
 destruct E as [E43503 E].
 destruct E as [E43473 E].
 destruct E as [E43405 E].
 destruct E as [E43404 E].
 destruct E as [E43402 E].
 destruct E as [E43401 E].
 have Alias := copy_field choices phase te s (43539%num) (30773%num) 64 (Store.acc (30773%num) s) E43539 (conj T30773 Logic.eq_refl) W30773.
 have T43539 := proj1 Alias.
 have [T43540 V43540] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43540 Logic.eq_refl.
 have A43538 := band_wire choices phase te s (43538%num) (21061%num) (43540%num) 64 _ E43538 T21061 T43540 V43540 Logic.eq_refl.
 have A43537 := band_literal choices phase te s (43537%num) (43539%num) 64 _ E43537 T43539 Logic.eq_refl.
 have A43536 := join choices phase te s (43536%num) (43538%num) (43537%num) _ _ E43536 A43538 A43537.
 rewrite (proj2 Alias) in A43536.
 pose merged := referenceM (Store.acc (21061%num) s) (Store.acc (30773%num) s).
 have M : field te s (43536%num) 64 merged := A43536.
 have H43536 := expand_field te s (43536%num) 64 merged M (size_union _ _).
 pose o := nth false merged.
 have H43535 : field te s (43535%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (43535%num) (43536%num) _ _ E43535 H43536 Logic.eq_refl.
 have H43534 : field te s (43534%num) 2 [::o 13;o 14] := cut_field choices phase te s (43534%num) (43535%num) _ _ 14 13 E43534 H43535.
 have H43533 : field te s (43533%num) 2 [::o 13;o 14] := copy_field choices phase te s (43533%num) (43534%num) _ _ E43533 H43534 Logic.eq_refl.
 have H43494 : field te s (43494%num) 2 [::o 13;o 14] := copy_field choices phase te s (43494%num) (43533%num) _ _ E43494 H43533 Logic.eq_refl.
 have H43403 : field te s (43403%num) 1 [::sd o].
 { have A := CSRPortDecode.CSRPortDecode.right choices phase te s (43403%num) (43494%num) 2 2 [::true;true] (Bcomp Beq) E43403 (proj1 H43494).
   rewrite (proj2 H43494) in A. split; first exact (proj1 E43403). exact A. }
 have H43422 : field te s (43422%num) 1 [::o 63] := cut_field choices phase te s (43422%num) (43535%num) _ _ 63 63 E43422 H43535.
 have H43421 : field te s (43421%num) 1 [::o 63] := copy_field choices phase te s (43421%num) (43422%num) _ _ E43421 H43422 Logic.eq_refl.
 have H43418 : field te s (43418%num) 1 [::o 63] := copy_field choices phase te s (43418%num) (43421%num) _ _ E43418 H43421 Logic.eq_refl.
 have H43420 : field te s (43420%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (43420%num) (43535%num) _ _ 62 43 E43420 H43535.
 have H43419 : field te s (43419%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (43419%num) (43420%num) _ _ E43419 H43420 Logic.eq_refl.
 have H43417 : field te s (43417%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (43417%num) (43419%num) _ _ E43417 H43419 Logic.eq_refl.
 have H43414 : field te s (43414%num) 21 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43414%num) (43418%num) (43417%num) _ _ _ _ E43414 H43418 H43417 Logic.eq_refl Logic.eq_refl.
 have H43416 : field te s (43416%num) 1 [::o 42] := cut_field choices phase te s (43416%num) (43535%num) _ _ 42 42 E43416 H43535.
 have H43415 : field te s (43415%num) 1 [::o 42] := copy_field choices phase te s (43415%num) (43416%num) _ _ E43415 H43416 Logic.eq_refl.
 have H43413 : field te s (43413%num) 1 [::o 42] := copy_field choices phase te s (43413%num) (43415%num) _ _ E43413 H43415 Logic.eq_refl.
 have H43412 : field te s (43412%num) 22 [::o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43412%num) (43414%num) (43413%num) _ _ _ _ E43412 H43414 H43413 Logic.eq_refl Logic.eq_refl.
 have H43428 : field te s (43428%num) 1 [::o 41] := cut_field choices phase te s (43428%num) (43535%num) _ _ 41 41 E43428 H43535.
 have H43427 : field te s (43427%num) 1 [::o 41] := copy_field choices phase te s (43427%num) (43428%num) _ _ E43427 H43428 Logic.eq_refl.
 have H43424 : field te s (43424%num) 1 [::o 41] := copy_field choices phase te s (43424%num) (43427%num) _ _ E43424 H43427 Logic.eq_refl.
 have H43426 : field te s (43426%num) 1 [::o 40] := cut_field choices phase te s (43426%num) (43535%num) _ _ 40 40 E43426 H43535.
 have H43425 : field te s (43425%num) 1 [::o 40] := copy_field choices phase te s (43425%num) (43426%num) _ _ E43425 H43426 Logic.eq_refl.
 have H43423 : field te s (43423%num) 1 [::o 40] := copy_field choices phase te s (43423%num) (43425%num) _ _ E43423 H43425 Logic.eq_refl.
 have H43411 : field te s (43411%num) 2 [::o 40;o 41] := glue choices phase te s (43411%num) (43424%num) (43423%num) _ _ _ _ E43411 H43424 H43423 Logic.eq_refl Logic.eq_refl.
 have H43410 : field te s (43410%num) 24 [::o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43410%num) (43412%num) (43411%num) _ _ _ _ E43410 H43412 H43411 Logic.eq_refl Logic.eq_refl.
 have H43436 : field te s (43436%num) 1 [::o 39] := cut_field choices phase te s (43436%num) (43535%num) _ _ 39 39 E43436 H43535.
 have H43435 : field te s (43435%num) 1 [::o 39] := copy_field choices phase te s (43435%num) (43436%num) _ _ E43435 H43436 Logic.eq_refl.
 have H43432 : field te s (43432%num) 1 [::o 39] := copy_field choices phase te s (43432%num) (43435%num) _ _ E43432 H43435 Logic.eq_refl.
 have H43434 : field te s (43434%num) 1 [::o 38] := cut_field choices phase te s (43434%num) (43535%num) _ _ 38 38 E43434 H43535.
 have H43433 : field te s (43433%num) 1 [::o 38] := copy_field choices phase te s (43433%num) (43434%num) _ _ E43433 H43434 Logic.eq_refl.
 have H43431 : field te s (43431%num) 1 [::o 38] := copy_field choices phase te s (43431%num) (43433%num) _ _ E43431 H43433 Logic.eq_refl.
 have H43430 : field te s (43430%num) 2 [::o 38;o 39] := glue choices phase te s (43430%num) (43432%num) (43431%num) _ _ _ _ E43430 H43432 H43431 Logic.eq_refl Logic.eq_refl.
 have H43442 : field te s (43442%num) 1 [::o 37] := cut_field choices phase te s (43442%num) (43535%num) _ _ 37 37 E43442 H43535.
 have H43441 : field te s (43441%num) 1 [::o 37] := copy_field choices phase te s (43441%num) (43442%num) _ _ E43441 H43442 Logic.eq_refl.
 have H43438 : field te s (43438%num) 1 [::o 37] := copy_field choices phase te s (43438%num) (43441%num) _ _ E43438 H43441 Logic.eq_refl.
 have H43440 : field te s (43440%num) 1 [::o 36] := cut_field choices phase te s (43440%num) (43535%num) _ _ 36 36 E43440 H43535.
 have H43439 : field te s (43439%num) 1 [::o 36] := copy_field choices phase te s (43439%num) (43440%num) _ _ E43439 H43440 Logic.eq_refl.
 have H43437 : field te s (43437%num) 1 [::o 36] := copy_field choices phase te s (43437%num) (43439%num) _ _ E43437 H43439 Logic.eq_refl.
 have H43429 : field te s (43429%num) 2 [::o 36;o 37] := glue choices phase te s (43429%num) (43438%num) (43437%num) _ _ _ _ E43429 H43438 H43437 Logic.eq_refl Logic.eq_refl.
 have H43409 : field te s (43409%num) 4 [::o 36;o 37;o 38;o 39] := glue choices phase te s (43409%num) (43430%num) (43429%num) _ _ _ _ E43409 H43430 H43429 Logic.eq_refl Logic.eq_refl.
 have H43408 : field te s (43408%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43408%num) (43410%num) (43409%num) _ _ _ _ E43408 H43410 H43409 Logic.eq_refl Logic.eq_refl.
 have H43452 : field te s (43452%num) 2 [::o 34;o 35] := cut_field choices phase te s (43452%num) (43535%num) _ _ 35 34 E43452 H43535.
 have H43451 : field te s (43451%num) 2 [::o 34;o 35] := copy_field choices phase te s (43451%num) (43452%num) _ _ E43451 H43452 Logic.eq_refl.
 have H43448 : field te s (43448%num) 2 [::o 34;o 35] := copy_field choices phase te s (43448%num) (43451%num) _ _ E43448 H43451 Logic.eq_refl.
 have H43450 : field te s (43450%num) 2 [::o 32;o 33] := cut_field choices phase te s (43450%num) (43535%num) _ _ 33 32 E43450 H43535.
 have H43449 : field te s (43449%num) 2 [::o 32;o 33] := copy_field choices phase te s (43449%num) (43450%num) _ _ E43449 H43450 Logic.eq_refl.
 have H43447 : field te s (43447%num) 2 [::o 32;o 33] := copy_field choices phase te s (43447%num) (43449%num) _ _ E43447 H43449 Logic.eq_refl.
 have H43446 : field te s (43446%num) 4 [::o 32;o 33;o 34;o 35] := glue choices phase te s (43446%num) (43448%num) (43447%num) _ _ _ _ E43446 H43448 H43447 Logic.eq_refl Logic.eq_refl.
 have H43458 : field te s (43458%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (43458%num) (43535%num) _ _ 31 25 E43458 H43535.
 have H43457 : field te s (43457%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (43457%num) (43458%num) _ _ E43457 H43458 Logic.eq_refl.
 have H43454 : field te s (43454%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (43454%num) (43457%num) _ _ E43454 H43457 Logic.eq_refl.
 have H43456 : field te s (43456%num) 1 [::o 24] := cut_field choices phase te s (43456%num) (43535%num) _ _ 24 24 E43456 H43535.
 have H43455 : field te s (43455%num) 1 [::o 24] := copy_field choices phase te s (43455%num) (43456%num) _ _ E43455 H43456 Logic.eq_refl.
 have H43453 : field te s (43453%num) 1 [::o 24] := copy_field choices phase te s (43453%num) (43455%num) _ _ E43453 H43455 Logic.eq_refl.
 have H43445 : field te s (43445%num) 8 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := glue choices phase te s (43445%num) (43454%num) (43453%num) _ _ _ _ E43445 H43454 H43453 Logic.eq_refl Logic.eq_refl.
 have H43444 : field te s (43444%num) 12 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (43444%num) (43446%num) (43445%num) _ _ _ _ E43444 H43446 H43445 Logic.eq_refl Logic.eq_refl.
 have H43466 : field te s (43466%num) 1 [::o 23] := cut_field choices phase te s (43466%num) (43535%num) _ _ 23 23 E43466 H43535.
 have H43465 : field te s (43465%num) 1 [::o 23] := copy_field choices phase te s (43465%num) (43466%num) _ _ E43465 H43466 Logic.eq_refl.
 have H43462 : field te s (43462%num) 1 [::o 23] := copy_field choices phase te s (43462%num) (43465%num) _ _ E43462 H43465 Logic.eq_refl.
 have H43464 : field te s (43464%num) 1 [::o 22] := cut_field choices phase te s (43464%num) (43535%num) _ _ 22 22 E43464 H43535.
 have H43463 : field te s (43463%num) 1 [::o 22] := copy_field choices phase te s (43463%num) (43464%num) _ _ E43463 H43464 Logic.eq_refl.
 have H43461 : field te s (43461%num) 1 [::o 22] := copy_field choices phase te s (43461%num) (43463%num) _ _ E43461 H43463 Logic.eq_refl.
 have H43460 : field te s (43460%num) 2 [::o 22;o 23] := glue choices phase te s (43460%num) (43462%num) (43461%num) _ _ _ _ E43460 H43462 H43461 Logic.eq_refl Logic.eq_refl.
 have H43472 : field te s (43472%num) 1 [::o 21] := cut_field choices phase te s (43472%num) (43535%num) _ _ 21 21 E43472 H43535.
 have H43471 : field te s (43471%num) 1 [::o 21] := copy_field choices phase te s (43471%num) (43472%num) _ _ E43471 H43472 Logic.eq_refl.
 have H43468 : field te s (43468%num) 1 [::o 21] := copy_field choices phase te s (43468%num) (43471%num) _ _ E43468 H43471 Logic.eq_refl.
 have H43470 : field te s (43470%num) 1 [::o 20] := cut_field choices phase te s (43470%num) (43535%num) _ _ 20 20 E43470 H43535.
 have H43469 : field te s (43469%num) 1 [::o 20] := copy_field choices phase te s (43469%num) (43470%num) _ _ E43469 H43470 Logic.eq_refl.
 have H43467 : field te s (43467%num) 1 [::o 20] := copy_field choices phase te s (43467%num) (43469%num) _ _ E43467 H43469 Logic.eq_refl.
 have H43459 : field te s (43459%num) 2 [::o 20;o 21] := glue choices phase te s (43459%num) (43468%num) (43467%num) _ _ _ _ E43459 H43468 H43467 Logic.eq_refl Logic.eq_refl.
 have H43443 : field te s (43443%num) 4 [::o 20;o 21;o 22;o 23] := glue choices phase te s (43443%num) (43460%num) (43459%num) _ _ _ _ E43443 H43460 H43459 Logic.eq_refl Logic.eq_refl.
 have H43407 : field te s (43407%num) 16 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (43407%num) (43444%num) (43443%num) _ _ _ _ E43407 H43444 H43443 Logic.eq_refl Logic.eq_refl.
 have H43406 : field te s (43406%num) 44 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43406%num) (43408%num) (43407%num) _ _ _ _ E43406 H43408 H43407 Logic.eq_refl Logic.eq_refl.
 have H43484 : field te s (43484%num) 1 [::o 19] := cut_field choices phase te s (43484%num) (43535%num) _ _ 19 19 E43484 H43535.
 have H43483 : field te s (43483%num) 1 [::o 19] := copy_field choices phase te s (43483%num) (43484%num) _ _ E43483 H43484 Logic.eq_refl.
 have H43480 : field te s (43480%num) 1 [::o 19] := copy_field choices phase te s (43480%num) (43483%num) _ _ E43480 H43483 Logic.eq_refl.
 have H43482 : field te s (43482%num) 1 [::o 18] := cut_field choices phase te s (43482%num) (43535%num) _ _ 18 18 E43482 H43535.
 have H43481 : field te s (43481%num) 1 [::o 18] := copy_field choices phase te s (43481%num) (43482%num) _ _ E43481 H43482 Logic.eq_refl.
 have H43479 : field te s (43479%num) 1 [::o 18] := copy_field choices phase te s (43479%num) (43481%num) _ _ E43479 H43481 Logic.eq_refl.
 have H43478 : field te s (43478%num) 2 [::o 18;o 19] := glue choices phase te s (43478%num) (43480%num) (43479%num) _ _ _ _ E43478 H43480 H43479 Logic.eq_refl Logic.eq_refl.
 have H43490 : field te s (43490%num) 1 [::o 17] := cut_field choices phase te s (43490%num) (43535%num) _ _ 17 17 E43490 H43535.
 have H43489 : field te s (43489%num) 1 [::o 17] := copy_field choices phase te s (43489%num) (43490%num) _ _ E43489 H43490 Logic.eq_refl.
 have H43486 : field te s (43486%num) 1 [::o 17] := copy_field choices phase te s (43486%num) (43489%num) _ _ E43486 H43489 Logic.eq_refl.
 have H43488 : field te s (43488%num) 2 [::o 15;o 16] := cut_field choices phase te s (43488%num) (43535%num) _ _ 16 15 E43488 H43535.
 have H43487 : field te s (43487%num) 2 [::o 15;o 16] := copy_field choices phase te s (43487%num) (43488%num) _ _ E43487 H43488 Logic.eq_refl.
 have H43485 : field te s (43485%num) 2 [::o 15;o 16] := copy_field choices phase te s (43485%num) (43487%num) _ _ E43485 H43487 Logic.eq_refl.
 have H43477 : field te s (43477%num) 3 [::o 15;o 16;o 17] := glue choices phase te s (43477%num) (43486%num) (43485%num) _ _ _ _ E43477 H43486 H43485 Logic.eq_refl Logic.eq_refl.
 have H43476 : field te s (43476%num) 5 [::o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (43476%num) (43478%num) (43477%num) _ _ _ _ E43476 H43478 H43477 Logic.eq_refl Logic.eq_refl.
 have H43496 : field te s (43496%num) 2 [::o 11;o 12] := cut_field choices phase te s (43496%num) (43535%num) _ _ 12 11 E43496 H43535.
 have H43495 : field te s (43495%num) 2 [::o 11;o 12] := copy_field choices phase te s (43495%num) (43496%num) _ _ E43495 H43496 Logic.eq_refl.
 have H43493 : field te s (43493%num) 2 [::o 11;o 12] := copy_field choices phase te s (43493%num) (43495%num) _ _ E43493 H43495 Logic.eq_refl.
 have H43492 : field te s (43492%num) 4 [::o 11;o 12;o 13;o 14] := glue choices phase te s (43492%num) (43494%num) (43493%num) _ _ _ _ E43492 H43494 H43493 Logic.eq_refl Logic.eq_refl.
 have H43502 : field te s (43502%num) 2 [::o 9;o 10] := cut_field choices phase te s (43502%num) (43535%num) _ _ 10 9 E43502 H43535.
 have H43501 : field te s (43501%num) 2 [::o 9;o 10] := copy_field choices phase te s (43501%num) (43502%num) _ _ E43501 H43502 Logic.eq_refl.
 have H43498 : field te s (43498%num) 2 [::o 9;o 10] := copy_field choices phase te s (43498%num) (43501%num) _ _ E43498 H43501 Logic.eq_refl.
 have H43500 : field te s (43500%num) 1 [::o 8] := cut_field choices phase te s (43500%num) (43535%num) _ _ 8 8 E43500 H43535.
 have H43499 : field te s (43499%num) 1 [::o 8] := copy_field choices phase te s (43499%num) (43500%num) _ _ E43499 H43500 Logic.eq_refl.
 have H43497 : field te s (43497%num) 1 [::o 8] := copy_field choices phase te s (43497%num) (43499%num) _ _ E43497 H43499 Logic.eq_refl.
 have H43491 : field te s (43491%num) 3 [::o 8;o 9;o 10] := glue choices phase te s (43491%num) (43498%num) (43497%num) _ _ _ _ E43491 H43498 H43497 Logic.eq_refl Logic.eq_refl.
 have H43475 : field te s (43475%num) 7 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (43475%num) (43492%num) (43491%num) _ _ _ _ E43475 H43492 H43491 Logic.eq_refl Logic.eq_refl.
 have H43474 : field te s (43474%num) 12 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (43474%num) (43476%num) (43475%num) _ _ _ _ E43474 H43476 H43475 Logic.eq_refl Logic.eq_refl.
 have H43512 : field te s (43512%num) 1 [::o 7] := cut_field choices phase te s (43512%num) (43535%num) _ _ 7 7 E43512 H43535.
 have H43511 : field te s (43511%num) 1 [::o 7] := copy_field choices phase te s (43511%num) (43512%num) _ _ E43511 H43512 Logic.eq_refl.
 have H43508 : field te s (43508%num) 1 [::o 7] := copy_field choices phase te s (43508%num) (43511%num) _ _ E43508 H43511 Logic.eq_refl.
 have H43510 : field te s (43510%num) 1 [::o 6] := cut_field choices phase te s (43510%num) (43535%num) _ _ 6 6 E43510 H43535.
 have H43509 : field te s (43509%num) 1 [::o 6] := copy_field choices phase te s (43509%num) (43510%num) _ _ E43509 H43510 Logic.eq_refl.
 have H43507 : field te s (43507%num) 1 [::o 6] := copy_field choices phase te s (43507%num) (43509%num) _ _ E43507 H43509 Logic.eq_refl.
 have H43506 : field te s (43506%num) 2 [::o 6;o 7] := glue choices phase te s (43506%num) (43508%num) (43507%num) _ _ _ _ E43506 H43508 H43507 Logic.eq_refl Logic.eq_refl.
 have H43518 : field te s (43518%num) 1 [::o 5] := cut_field choices phase te s (43518%num) (43535%num) _ _ 5 5 E43518 H43535.
 have H43517 : field te s (43517%num) 1 [::o 5] := copy_field choices phase te s (43517%num) (43518%num) _ _ E43517 H43518 Logic.eq_refl.
 have H43514 : field te s (43514%num) 1 [::o 5] := copy_field choices phase te s (43514%num) (43517%num) _ _ E43514 H43517 Logic.eq_refl.
 have H43516 : field te s (43516%num) 1 [::o 4] := cut_field choices phase te s (43516%num) (43535%num) _ _ 4 4 E43516 H43535.
 have H43515 : field te s (43515%num) 1 [::o 4] := copy_field choices phase te s (43515%num) (43516%num) _ _ E43515 H43516 Logic.eq_refl.
 have H43513 : field te s (43513%num) 1 [::o 4] := copy_field choices phase te s (43513%num) (43515%num) _ _ E43513 H43515 Logic.eq_refl.
 have H43505 : field te s (43505%num) 2 [::o 4;o 5] := glue choices phase te s (43505%num) (43514%num) (43513%num) _ _ _ _ E43505 H43514 H43513 Logic.eq_refl Logic.eq_refl.
 have H43504 : field te s (43504%num) 4 [::o 4;o 5;o 6;o 7] := glue choices phase te s (43504%num) (43506%num) (43505%num) _ _ _ _ E43504 H43506 H43505 Logic.eq_refl Logic.eq_refl.
 have H43526 : field te s (43526%num) 1 [::o 3] := cut_field choices phase te s (43526%num) (43535%num) _ _ 3 3 E43526 H43535.
 have H43525 : field te s (43525%num) 1 [::o 3] := copy_field choices phase te s (43525%num) (43526%num) _ _ E43525 H43526 Logic.eq_refl.
 have H43522 : field te s (43522%num) 1 [::o 3] := copy_field choices phase te s (43522%num) (43525%num) _ _ E43522 H43525 Logic.eq_refl.
 have H43524 : field te s (43524%num) 1 [::o 2] := cut_field choices phase te s (43524%num) (43535%num) _ _ 2 2 E43524 H43535.
 have H43523 : field te s (43523%num) 1 [::o 2] := copy_field choices phase te s (43523%num) (43524%num) _ _ E43523 H43524 Logic.eq_refl.
 have H43521 : field te s (43521%num) 1 [::o 2] := copy_field choices phase te s (43521%num) (43523%num) _ _ E43521 H43523 Logic.eq_refl.
 have H43520 : field te s (43520%num) 2 [::o 2;o 3] := glue choices phase te s (43520%num) (43522%num) (43521%num) _ _ _ _ E43520 H43522 H43521 Logic.eq_refl Logic.eq_refl.
 have H43532 : field te s (43532%num) 1 [::o 1] := cut_field choices phase te s (43532%num) (43535%num) _ _ 1 1 E43532 H43535.
 have H43531 : field te s (43531%num) 1 [::o 1] := copy_field choices phase te s (43531%num) (43532%num) _ _ E43531 H43532 Logic.eq_refl.
 have H43528 : field te s (43528%num) 1 [::o 1] := copy_field choices phase te s (43528%num) (43531%num) _ _ E43528 H43531 Logic.eq_refl.
 have H43530 : field te s (43530%num) 1 [::o 0] := cut_field choices phase te s (43530%num) (43535%num) _ _ 0 0 E43530 H43535.
 have H43529 : field te s (43529%num) 1 [::o 0] := copy_field choices phase te s (43529%num) (43530%num) _ _ E43529 H43530 Logic.eq_refl.
 have H43527 : field te s (43527%num) 1 [::o 0] := copy_field choices phase te s (43527%num) (43529%num) _ _ E43527 H43529 Logic.eq_refl.
 have H43519 : field te s (43519%num) 2 [::o 0;o 1] := glue choices phase te s (43519%num) (43528%num) (43527%num) _ _ _ _ E43519 H43528 H43527 Logic.eq_refl Logic.eq_refl.
 have H43503 : field te s (43503%num) 4 [::o 0;o 1;o 2;o 3] := glue choices phase te s (43503%num) (43520%num) (43519%num) _ _ _ _ E43503 H43520 H43519 Logic.eq_refl Logic.eq_refl.
 have H43473 : field te s (43473%num) 8 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7] := glue choices phase te s (43473%num) (43504%num) (43503%num) _ _ _ _ E43473 H43504 H43503 Logic.eq_refl Logic.eq_refl.
 have H43405 : field te s (43405%num) 20 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (43405%num) (43474%num) (43473%num) _ _ _ _ E43405 H43474 H43473 Logic.eq_refl Logic.eq_refl.
 have H43404 : field te s (43404%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43404%num) (43406%num) (43405%num) _ _ _ _ E43404 H43406 H43405 Logic.eq_refl Logic.eq_refl.
 have H43402 : field te s (43402%num) 63 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (43402%num) (43404%num) _ _ 62 0 E43402 H43404.
 have H43401 : field te s (43401%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;sd o] := glue choices phase te s (43401%num) (43403%num) (43402%num) _ _ _ _ E43401 H43403 H43402 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H43401).
Qed.
Print Assumptions eval43401.
End CSRPortStatusImmediate.
