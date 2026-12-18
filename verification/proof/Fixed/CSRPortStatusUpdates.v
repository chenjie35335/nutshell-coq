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
Module CSRPortStatusUpdates.
Definition nodes79092 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_20135;
 lo_module_0_stmt_20136;
 lo_module_0_stmt_20137;
 lo_module_0_stmt_20138;
 lo_module_0_stmt_20139;
 lo_module_0_stmt_20151;
 lo_module_0_stmt_20164;
 lo_module_0_stmt_20165;
 lo_module_0_stmt_20166;
 lo_module_0_stmt_20167;
 lo_module_0_stmt_20168].
Lemma eval79092 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes79092 ->
 (Store.acc (79104%num) s) = recompute (writeM (Store.acc (76599%num) s) (Store.acc (78921%num) s)).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E79102 E].
 destruct E as [E79103 E].
 destruct E as [E79101 E].
 destruct E as [E79096 E].
 destruct E as [E79100 E].
 destruct E as [E79099 E].
 destruct E as [E79098 E].
 destruct E as [E79097 E].
 destruct E as [E79095 E].
 destruct E as [E79094 E].
 destruct E as [E79092 E].
 have [T79103 V79103] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E79103 Logic.eq_refl.
 have A79101 := band_wire choices phase te s (79113%num) (76599%num) (79115%num) 64 _ E79101 T76587 T79103 V79103 Logic.eq_refl.
 have A79102 := band_literal choices phase te s (79114%num) (78921%num) 64 _ E79102 T78909 Logic.eq_refl.
 have A79096 := join choices phase te s (79108%num) (79114%num) (79113%num) _ _ E79096 A79102 A79101.
 pose merged := writeM (Store.acc (76599%num) s) (Store.acc (78921%num) s).
 have M : field te s (79108%num) 64 merged := A79096.
 have H79096 := expand_field te s (79108%num) 64 merged M (size_union _ _).
 pose o := nth false merged.
 have H79100 : field te s (79112%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (79112%num) (79108%num) _ _ E79100 H79096 Logic.eq_refl.
 have H79099 : field te s (79111%num) 2 [::o 13;o 14] := cut_field choices phase te s (79111%num) (79112%num) _ _ 14 13 E79099 H79100.
 have H79098 : field te s (79110%num) 2 [::o 13;o 14] := copy_field choices phase te s (79110%num) (79111%num) _ _ E79098 H79099 Logic.eq_refl.
 have H79097 : field te s (79109%num) 2 [::o 13;o 14] := copy_field choices phase te s (79109%num) (79110%num) _ _ E79097 H79098 Logic.eq_refl.
 have H79095 : field te s (79107%num) 1 [::sd o].
 { have A := CSRPortDecode.CSRPortDecode.right choices phase te s (79107%num) (79109%num) 2 2 [::true;true] (Bcomp Beq) E79095 (proj1 H79097).
   rewrite (proj2 H79097) in A. split; first exact (proj1 E79095). exact A. }
 have H79094 : field te s (79106%num) 63 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (79106%num) (79108%num) _ _ 62 0 E79094 H79096.
 have H79092 : field te s (79104%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;sd o] := glue choices phase te s (79104%num) (79107%num) (79106%num) _ _ _ _ E79092 H79095 H79094 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H79092).
Qed.
Definition nodes41719 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_61706;
 lo_module_0_stmt_61707;
 lo_module_0_stmt_61708;
 lo_module_0_stmt_61709;
 lo_module_0_stmt_61710;
 lo_module_0_stmt_61711;
 lo_module_0_stmt_61712;
 lo_module_0_stmt_61713;
 lo_module_0_stmt_61714;
 lo_module_0_stmt_61715;
 lo_module_0_stmt_61716;
 lo_module_0_stmt_61717;
 lo_module_0_stmt_61718;
 lo_module_0_stmt_61719;
 lo_module_0_stmt_61720;
 lo_module_0_stmt_61721;
 lo_module_0_stmt_61722;
 lo_module_0_stmt_61723;
 lo_module_0_stmt_61724;
 lo_module_0_stmt_61725;
 lo_module_0_stmt_61726;
 lo_module_0_stmt_61727;
 lo_module_0_stmt_61728;
 lo_module_0_stmt_61729;
 lo_module_0_stmt_61730;
 lo_module_0_stmt_61731;
 lo_module_0_stmt_61732;
 lo_module_0_stmt_61733;
 lo_module_0_stmt_61734;
 lo_module_0_stmt_61735;
 lo_module_0_stmt_61736;
 lo_module_0_stmt_61737;
 lo_module_0_stmt_61738;
 lo_module_0_stmt_61739;
 lo_module_0_stmt_61740;
 lo_module_0_stmt_61741;
 lo_module_0_stmt_61742;
 lo_module_0_stmt_61743;
 lo_module_0_stmt_61744;
 lo_module_0_stmt_61745;
 lo_module_0_stmt_61746;
 lo_module_0_stmt_61747;
 lo_module_0_stmt_61748;
 lo_module_0_stmt_61749;
 lo_module_0_stmt_61750;
 lo_module_0_stmt_61751;
 lo_module_0_stmt_61752;
 lo_module_0_stmt_61753;
 lo_module_0_stmt_61754;
 lo_module_0_stmt_61755;
 lo_module_0_stmt_61756;
 lo_module_0_stmt_61757;
 lo_module_0_stmt_61758;
 lo_module_0_stmt_61759;
 lo_module_0_stmt_61760;
 lo_module_0_stmt_61761;
 lo_module_0_stmt_61762;
 lo_module_0_stmt_61763;
 lo_module_0_stmt_61764;
 lo_module_0_stmt_61765;
 lo_module_0_stmt_61766;
 lo_module_0_stmt_61767;
 lo_module_0_stmt_61768;
 lo_module_0_stmt_61769;
 lo_module_0_stmt_61770;
 lo_module_0_stmt_61771;
 lo_module_0_stmt_61772;
 lo_module_0_stmt_61773;
 lo_module_0_stmt_61774;
 lo_module_0_stmt_61775;
 lo_module_0_stmt_61776;
 lo_module_0_stmt_61777;
 lo_module_0_stmt_61778;
 lo_module_0_stmt_61779;
 lo_module_0_stmt_61780;
 lo_module_0_stmt_61781;
 lo_module_0_stmt_61782;
 lo_module_0_stmt_61783;
 lo_module_0_stmt_61784;
 lo_module_0_stmt_61785;
 lo_module_0_stmt_61786;
 lo_module_0_stmt_61787;
 lo_module_0_stmt_61788;
 lo_module_0_stmt_61789;
 lo_module_0_stmt_61790;
 lo_module_0_stmt_61791;
 lo_module_0_stmt_61792;
 lo_module_0_stmt_61793;
 lo_module_0_stmt_61794;
 lo_module_0_stmt_61795;
 lo_module_0_stmt_61796;
 lo_module_0_stmt_61797;
 lo_module_0_stmt_61798;
 lo_module_0_stmt_61799;
 lo_module_0_stmt_61800;
 lo_module_0_stmt_61801;
 lo_module_0_stmt_61802;
 lo_module_0_stmt_61803;
 lo_module_0_stmt_61804;
 lo_module_0_stmt_61805;
 lo_module_0_stmt_61806;
 lo_module_0_stmt_61807;
 lo_module_0_stmt_61808;
 lo_module_0_stmt_61809;
 lo_module_0_stmt_61810;
 lo_module_0_stmt_61811;
 lo_module_0_stmt_61812;
 lo_module_0_stmt_61813;
 lo_module_0_stmt_61814;
 lo_module_0_stmt_61815;
 lo_module_0_stmt_61816;
 lo_module_0_stmt_61817;
 lo_module_0_stmt_61818;
 lo_module_0_stmt_61819;
 lo_module_0_stmt_61820;
 lo_module_0_stmt_61821;
 lo_module_0_stmt_61822;
 lo_module_0_stmt_61823;
 lo_module_0_stmt_61824;
 lo_module_0_stmt_61825;
 lo_module_0_stmt_61826;
 lo_module_0_stmt_61827;
 lo_module_0_stmt_61828;
 lo_module_0_stmt_61829;
 lo_module_0_stmt_61830;
 lo_module_0_stmt_61831;
 lo_module_0_stmt_61832;
 lo_module_0_stmt_61833;
 lo_module_0_stmt_61834;
 lo_module_0_stmt_61835;
 lo_module_0_stmt_61836;
 lo_module_0_stmt_61837;
 lo_module_0_stmt_61838;
 lo_module_0_stmt_61839;
 lo_module_0_stmt_61840;
 lo_module_0_stmt_61841;
 lo_module_0_stmt_61842;
 lo_module_0_stmt_61843;
 lo_module_0_stmt_61844].
Lemma eval41719 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes41719 ->
 (Store.acc (41719%num) s) = recompute (referenceS (Store.acc (21061%num) s) (Store.acc (30765%num) s)).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E43276 E].
 destruct E as [E43275 E].
 destruct E as [E43274 E].
 destruct E as [E43273 E].
 destruct E as [E43154 E].
 destruct E as [E43272 E].
 destruct E as [E43271 E].
 destruct E as [E43188 E].
 destruct E as [E43140 E].
 destruct E as [E43270 E].
 destruct E as [E43269 E].
 destruct E as [E43266 E].
 destruct E as [E43268 E].
 destruct E as [E43267 E].
 destruct E as [E43265 E].
 destruct E as [E43262 E].
 destruct E as [E43264 E].
 destruct E as [E43263 E].
 destruct E as [E43261 E].
 destruct E as [E43254 E].
 destruct E as [E43260 E].
 destruct E as [E43259 E].
 destruct E as [E43256 E].
 destruct E as [E43258 E].
 destruct E as [E43257 E].
 destruct E as [E43255 E].
 destruct E as [E43253 E].
 destruct E as [E43238 E].
 destruct E as [E43252 E].
 destruct E as [E43251 E].
 destruct E as [E43248 E].
 destruct E as [E43250 E].
 destruct E as [E43249 E].
 destruct E as [E43247 E].
 destruct E as [E43240 E].
 destruct E as [E43246 E].
 destruct E as [E43245 E].
 destruct E as [E43242 E].
 destruct E as [E43244 E].
 destruct E as [E43243 E].
 destruct E as [E43241 E].
 destruct E as [E43239 E].
 destruct E as [E43237 E].
 destruct E as [E43206 E].
 destruct E as [E43236 E].
 destruct E as [E43235 E].
 destruct E as [E43232 E].
 destruct E as [E43234 E].
 destruct E as [E43233 E].
 destruct E as [E43231 E].
 destruct E as [E43224 E].
 destruct E as [E43230 E].
 destruct E as [E43229 E].
 destruct E as [E43226 E].
 destruct E as [E43228 E].
 destruct E as [E43227 E].
 destruct E as [E43225 E].
 destruct E as [E43223 E].
 destruct E as [E43208 E].
 destruct E as [E43222 E].
 destruct E as [E43221 E].
 destruct E as [E43218 E].
 destruct E as [E43220 E].
 destruct E as [E43219 E].
 destruct E as [E43217 E].
 destruct E as [E43210 E].
 destruct E as [E43216 E].
 destruct E as [E43215 E].
 destruct E as [E43212 E].
 destruct E as [E43214 E].
 destruct E as [E43213 E].
 destruct E as [E43211 E].
 destruct E as [E43209 E].
 destruct E as [E43207 E].
 destruct E as [E43205 E].
 destruct E as [E43143 E].
 destruct E as [E43204 E].
 destruct E as [E43203 E].
 destruct E as [E43200 E].
 destruct E as [E43202 E].
 destruct E as [E43201 E].
 destruct E as [E43199 E].
 destruct E as [E43192 E].
 destruct E as [E43198 E].
 destruct E as [E43197 E].
 destruct E as [E43194 E].
 destruct E as [E43196 E].
 destruct E as [E43195 E].
 destruct E as [E43193 E].
 destruct E as [E43191 E].
 destruct E as [E43178 E].
 destruct E as [E43190 E].
 destruct E as [E43189 E].
 destruct E as [E43187 E].
 destruct E as [E43180 E].
 destruct E as [E43186 E].
 destruct E as [E43185 E].
 destruct E as [E43182 E].
 destruct E as [E43184 E].
 destruct E as [E43183 E].
 destruct E as [E43181 E].
 destruct E as [E43179 E].
 destruct E as [E43177 E].
 destruct E as [E43145 E].
 destruct E as [E43176 E].
 destruct E as [E43175 E].
 destruct E as [E43172 E].
 destruct E as [E43174 E].
 destruct E as [E43173 E].
 destruct E as [E43171 E].
 destruct E as [E43164 E].
 destruct E as [E43170 E].
 destruct E as [E43169 E].
 destruct E as [E43166 E].
 destruct E as [E43168 E].
 destruct E as [E43167 E].
 destruct E as [E43165 E].
 destruct E as [E43163 E].
 destruct E as [E43147 E].
 destruct E as [E43162 E].
 destruct E as [E43161 E].
 destruct E as [E43158 E].
 destruct E as [E43160 E].
 destruct E as [E43159 E].
 destruct E as [E43157 E].
 destruct E as [E43149 E].
 destruct E as [E43156 E].
 destruct E as [E43155 E].
 destruct E as [E43151 E].
 destruct E as [E43153 E].
 destruct E as [E43152 E].
 destruct E as [E43150 E].
 destruct E as [E43148 E].
 destruct E as [E43146 E].
 destruct E as [E43144 E].
 destruct E as [E43142 E].
 destruct E as [E43141 E].
 destruct E as [E43139 E].
 destruct E as [E41719 E].
 have [T43276 V43276] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43276 Logic.eq_refl.
 have A43275 := band_wire choices phase te s (43275%num) (21061%num) (43276%num) 64 _ E43275 T21061 T43276 V43276 Logic.eq_refl.
 have A43274 := band_literal choices phase te s (43274%num) (30765%num) 64 _ E43274 T30765 Logic.eq_refl.
 have A43273 := join choices phase te s (43273%num) (43275%num) (43274%num) _ _ E43273 A43275 A43274.
 pose merged := referenceS (Store.acc (21061%num) s) (Store.acc (30765%num) s).
 have M : field te s (43273%num) 64 merged := A43273.
 have H43273 := expand_field te s (43273%num) 64 merged M (size_union _ _).
 pose o := nth false merged.
 have H43154 : field te s (43154%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (43154%num) (43273%num) _ _ E43154 H43273 Logic.eq_refl.
 have H43272 : field te s (43272%num) 2 [::o 13;o 14] := cut_field choices phase te s (43272%num) (43154%num) _ _ 14 13 E43272 H43154.
 have H43271 : field te s (43271%num) 2 [::o 13;o 14] := copy_field choices phase te s (43271%num) (43272%num) _ _ E43271 H43272 Logic.eq_refl.
 have H43188 : field te s (43188%num) 2 [::o 13;o 14] := copy_field choices phase te s (43188%num) (43271%num) _ _ E43188 H43271 Logic.eq_refl.
 have H43140 : field te s (43140%num) 1 [::sd o].
 { have A := CSRPortDecode.CSRPortDecode.right choices phase te s (43140%num) (43188%num) 2 2 [::true;true] (Bcomp Beq) E43140 (proj1 H43188).
   rewrite (proj2 H43188) in A. split; first exact (proj1 E43140). exact A. }
 have H43270 : field te s (43270%num) 1 [::o 63] := cut_field choices phase te s (43270%num) (43154%num) _ _ 63 63 E43270 H43154.
 have H43269 : field te s (43269%num) 1 [::o 63] := copy_field choices phase te s (43269%num) (43270%num) _ _ E43269 H43270 Logic.eq_refl.
 have H43266 : field te s (43266%num) 1 [::o 63] := copy_field choices phase te s (43266%num) (43269%num) _ _ E43266 H43269 Logic.eq_refl.
 have H43268 : field te s (43268%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (43268%num) (43154%num) _ _ 62 43 E43268 H43154.
 have H43267 : field te s (43267%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (43267%num) (43268%num) _ _ E43267 H43268 Logic.eq_refl.
 have H43265 : field te s (43265%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (43265%num) (43267%num) _ _ E43265 H43267 Logic.eq_refl.
 have H43262 : field te s (43262%num) 21 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43262%num) (43266%num) (43265%num) _ _ _ _ E43262 H43266 H43265 Logic.eq_refl Logic.eq_refl.
 have H43264 : field te s (43264%num) 1 [::o 42] := cut_field choices phase te s (43264%num) (43154%num) _ _ 42 42 E43264 H43154.
 have H43263 : field te s (43263%num) 1 [::o 42] := copy_field choices phase te s (43263%num) (43264%num) _ _ E43263 H43264 Logic.eq_refl.
 have H43261 : field te s (43261%num) 1 [::o 42] := copy_field choices phase te s (43261%num) (43263%num) _ _ E43261 H43263 Logic.eq_refl.
 have H43254 : field te s (43254%num) 22 [::o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43254%num) (43262%num) (43261%num) _ _ _ _ E43254 H43262 H43261 Logic.eq_refl Logic.eq_refl.
 have H43260 : field te s (43260%num) 1 [::o 41] := cut_field choices phase te s (43260%num) (43154%num) _ _ 41 41 E43260 H43154.
 have H43259 : field te s (43259%num) 1 [::o 41] := copy_field choices phase te s (43259%num) (43260%num) _ _ E43259 H43260 Logic.eq_refl.
 have H43256 : field te s (43256%num) 1 [::o 41] := copy_field choices phase te s (43256%num) (43259%num) _ _ E43256 H43259 Logic.eq_refl.
 have H43258 : field te s (43258%num) 1 [::o 40] := cut_field choices phase te s (43258%num) (43154%num) _ _ 40 40 E43258 H43154.
 have H43257 : field te s (43257%num) 1 [::o 40] := copy_field choices phase te s (43257%num) (43258%num) _ _ E43257 H43258 Logic.eq_refl.
 have H43255 : field te s (43255%num) 1 [::o 40] := copy_field choices phase te s (43255%num) (43257%num) _ _ E43255 H43257 Logic.eq_refl.
 have H43253 : field te s (43253%num) 2 [::o 40;o 41] := glue choices phase te s (43253%num) (43256%num) (43255%num) _ _ _ _ E43253 H43256 H43255 Logic.eq_refl Logic.eq_refl.
 have H43238 : field te s (43238%num) 24 [::o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43238%num) (43254%num) (43253%num) _ _ _ _ E43238 H43254 H43253 Logic.eq_refl Logic.eq_refl.
 have H43252 : field te s (43252%num) 1 [::o 39] := cut_field choices phase te s (43252%num) (43154%num) _ _ 39 39 E43252 H43154.
 have H43251 : field te s (43251%num) 1 [::o 39] := copy_field choices phase te s (43251%num) (43252%num) _ _ E43251 H43252 Logic.eq_refl.
 have H43248 : field te s (43248%num) 1 [::o 39] := copy_field choices phase te s (43248%num) (43251%num) _ _ E43248 H43251 Logic.eq_refl.
 have H43250 : field te s (43250%num) 1 [::o 38] := cut_field choices phase te s (43250%num) (43154%num) _ _ 38 38 E43250 H43154.
 have H43249 : field te s (43249%num) 1 [::o 38] := copy_field choices phase te s (43249%num) (43250%num) _ _ E43249 H43250 Logic.eq_refl.
 have H43247 : field te s (43247%num) 1 [::o 38] := copy_field choices phase te s (43247%num) (43249%num) _ _ E43247 H43249 Logic.eq_refl.
 have H43240 : field te s (43240%num) 2 [::o 38;o 39] := glue choices phase te s (43240%num) (43248%num) (43247%num) _ _ _ _ E43240 H43248 H43247 Logic.eq_refl Logic.eq_refl.
 have H43246 : field te s (43246%num) 1 [::o 37] := cut_field choices phase te s (43246%num) (43154%num) _ _ 37 37 E43246 H43154.
 have H43245 : field te s (43245%num) 1 [::o 37] := copy_field choices phase te s (43245%num) (43246%num) _ _ E43245 H43246 Logic.eq_refl.
 have H43242 : field te s (43242%num) 1 [::o 37] := copy_field choices phase te s (43242%num) (43245%num) _ _ E43242 H43245 Logic.eq_refl.
 have H43244 : field te s (43244%num) 1 [::o 36] := cut_field choices phase te s (43244%num) (43154%num) _ _ 36 36 E43244 H43154.
 have H43243 : field te s (43243%num) 1 [::o 36] := copy_field choices phase te s (43243%num) (43244%num) _ _ E43243 H43244 Logic.eq_refl.
 have H43241 : field te s (43241%num) 1 [::o 36] := copy_field choices phase te s (43241%num) (43243%num) _ _ E43241 H43243 Logic.eq_refl.
 have H43239 : field te s (43239%num) 2 [::o 36;o 37] := glue choices phase te s (43239%num) (43242%num) (43241%num) _ _ _ _ E43239 H43242 H43241 Logic.eq_refl Logic.eq_refl.
 have H43237 : field te s (43237%num) 4 [::o 36;o 37;o 38;o 39] := glue choices phase te s (43237%num) (43240%num) (43239%num) _ _ _ _ E43237 H43240 H43239 Logic.eq_refl Logic.eq_refl.
 have H43206 : field te s (43206%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43206%num) (43238%num) (43237%num) _ _ _ _ E43206 H43238 H43237 Logic.eq_refl Logic.eq_refl.
 have H43236 : field te s (43236%num) 2 [::o 34;o 35] := cut_field choices phase te s (43236%num) (43154%num) _ _ 35 34 E43236 H43154.
 have H43235 : field te s (43235%num) 2 [::o 34;o 35] := copy_field choices phase te s (43235%num) (43236%num) _ _ E43235 H43236 Logic.eq_refl.
 have H43232 : field te s (43232%num) 2 [::o 34;o 35] := copy_field choices phase te s (43232%num) (43235%num) _ _ E43232 H43235 Logic.eq_refl.
 have H43234 : field te s (43234%num) 2 [::o 32;o 33] := cut_field choices phase te s (43234%num) (43154%num) _ _ 33 32 E43234 H43154.
 have H43233 : field te s (43233%num) 2 [::o 32;o 33] := copy_field choices phase te s (43233%num) (43234%num) _ _ E43233 H43234 Logic.eq_refl.
 have H43231 : field te s (43231%num) 2 [::o 32;o 33] := copy_field choices phase te s (43231%num) (43233%num) _ _ E43231 H43233 Logic.eq_refl.
 have H43224 : field te s (43224%num) 4 [::o 32;o 33;o 34;o 35] := glue choices phase te s (43224%num) (43232%num) (43231%num) _ _ _ _ E43224 H43232 H43231 Logic.eq_refl Logic.eq_refl.
 have H43230 : field te s (43230%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (43230%num) (43154%num) _ _ 31 25 E43230 H43154.
 have H43229 : field te s (43229%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (43229%num) (43230%num) _ _ E43229 H43230 Logic.eq_refl.
 have H43226 : field te s (43226%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (43226%num) (43229%num) _ _ E43226 H43229 Logic.eq_refl.
 have H43228 : field te s (43228%num) 1 [::o 24] := cut_field choices phase te s (43228%num) (43154%num) _ _ 24 24 E43228 H43154.
 have H43227 : field te s (43227%num) 1 [::o 24] := copy_field choices phase te s (43227%num) (43228%num) _ _ E43227 H43228 Logic.eq_refl.
 have H43225 : field te s (43225%num) 1 [::o 24] := copy_field choices phase te s (43225%num) (43227%num) _ _ E43225 H43227 Logic.eq_refl.
 have H43223 : field te s (43223%num) 8 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := glue choices phase te s (43223%num) (43226%num) (43225%num) _ _ _ _ E43223 H43226 H43225 Logic.eq_refl Logic.eq_refl.
 have H43208 : field te s (43208%num) 12 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (43208%num) (43224%num) (43223%num) _ _ _ _ E43208 H43224 H43223 Logic.eq_refl Logic.eq_refl.
 have H43222 : field te s (43222%num) 1 [::o 23] := cut_field choices phase te s (43222%num) (43154%num) _ _ 23 23 E43222 H43154.
 have H43221 : field te s (43221%num) 1 [::o 23] := copy_field choices phase te s (43221%num) (43222%num) _ _ E43221 H43222 Logic.eq_refl.
 have H43218 : field te s (43218%num) 1 [::o 23] := copy_field choices phase te s (43218%num) (43221%num) _ _ E43218 H43221 Logic.eq_refl.
 have H43220 : field te s (43220%num) 1 [::o 22] := cut_field choices phase te s (43220%num) (43154%num) _ _ 22 22 E43220 H43154.
 have H43219 : field te s (43219%num) 1 [::o 22] := copy_field choices phase te s (43219%num) (43220%num) _ _ E43219 H43220 Logic.eq_refl.
 have H43217 : field te s (43217%num) 1 [::o 22] := copy_field choices phase te s (43217%num) (43219%num) _ _ E43217 H43219 Logic.eq_refl.
 have H43210 : field te s (43210%num) 2 [::o 22;o 23] := glue choices phase te s (43210%num) (43218%num) (43217%num) _ _ _ _ E43210 H43218 H43217 Logic.eq_refl Logic.eq_refl.
 have H43216 : field te s (43216%num) 1 [::o 21] := cut_field choices phase te s (43216%num) (43154%num) _ _ 21 21 E43216 H43154.
 have H43215 : field te s (43215%num) 1 [::o 21] := copy_field choices phase te s (43215%num) (43216%num) _ _ E43215 H43216 Logic.eq_refl.
 have H43212 : field te s (43212%num) 1 [::o 21] := copy_field choices phase te s (43212%num) (43215%num) _ _ E43212 H43215 Logic.eq_refl.
 have H43214 : field te s (43214%num) 1 [::o 20] := cut_field choices phase te s (43214%num) (43154%num) _ _ 20 20 E43214 H43154.
 have H43213 : field te s (43213%num) 1 [::o 20] := copy_field choices phase te s (43213%num) (43214%num) _ _ E43213 H43214 Logic.eq_refl.
 have H43211 : field te s (43211%num) 1 [::o 20] := copy_field choices phase te s (43211%num) (43213%num) _ _ E43211 H43213 Logic.eq_refl.
 have H43209 : field te s (43209%num) 2 [::o 20;o 21] := glue choices phase te s (43209%num) (43212%num) (43211%num) _ _ _ _ E43209 H43212 H43211 Logic.eq_refl Logic.eq_refl.
 have H43207 : field te s (43207%num) 4 [::o 20;o 21;o 22;o 23] := glue choices phase te s (43207%num) (43210%num) (43209%num) _ _ _ _ E43207 H43210 H43209 Logic.eq_refl Logic.eq_refl.
 have H43205 : field te s (43205%num) 16 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (43205%num) (43208%num) (43207%num) _ _ _ _ E43205 H43208 H43207 Logic.eq_refl Logic.eq_refl.
 have H43143 : field te s (43143%num) 44 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43143%num) (43206%num) (43205%num) _ _ _ _ E43143 H43206 H43205 Logic.eq_refl Logic.eq_refl.
 have H43204 : field te s (43204%num) 1 [::o 19] := cut_field choices phase te s (43204%num) (43154%num) _ _ 19 19 E43204 H43154.
 have H43203 : field te s (43203%num) 1 [::o 19] := copy_field choices phase te s (43203%num) (43204%num) _ _ E43203 H43204 Logic.eq_refl.
 have H43200 : field te s (43200%num) 1 [::o 19] := copy_field choices phase te s (43200%num) (43203%num) _ _ E43200 H43203 Logic.eq_refl.
 have H43202 : field te s (43202%num) 1 [::o 18] := cut_field choices phase te s (43202%num) (43154%num) _ _ 18 18 E43202 H43154.
 have H43201 : field te s (43201%num) 1 [::o 18] := copy_field choices phase te s (43201%num) (43202%num) _ _ E43201 H43202 Logic.eq_refl.
 have H43199 : field te s (43199%num) 1 [::o 18] := copy_field choices phase te s (43199%num) (43201%num) _ _ E43199 H43201 Logic.eq_refl.
 have H43192 : field te s (43192%num) 2 [::o 18;o 19] := glue choices phase te s (43192%num) (43200%num) (43199%num) _ _ _ _ E43192 H43200 H43199 Logic.eq_refl Logic.eq_refl.
 have H43198 : field te s (43198%num) 1 [::o 17] := cut_field choices phase te s (43198%num) (43154%num) _ _ 17 17 E43198 H43154.
 have H43197 : field te s (43197%num) 1 [::o 17] := copy_field choices phase te s (43197%num) (43198%num) _ _ E43197 H43198 Logic.eq_refl.
 have H43194 : field te s (43194%num) 1 [::o 17] := copy_field choices phase te s (43194%num) (43197%num) _ _ E43194 H43197 Logic.eq_refl.
 have H43196 : field te s (43196%num) 2 [::o 15;o 16] := cut_field choices phase te s (43196%num) (43154%num) _ _ 16 15 E43196 H43154.
 have H43195 : field te s (43195%num) 2 [::o 15;o 16] := copy_field choices phase te s (43195%num) (43196%num) _ _ E43195 H43196 Logic.eq_refl.
 have H43193 : field te s (43193%num) 2 [::o 15;o 16] := copy_field choices phase te s (43193%num) (43195%num) _ _ E43193 H43195 Logic.eq_refl.
 have H43191 : field te s (43191%num) 3 [::o 15;o 16;o 17] := glue choices phase te s (43191%num) (43194%num) (43193%num) _ _ _ _ E43191 H43194 H43193 Logic.eq_refl Logic.eq_refl.
 have H43178 : field te s (43178%num) 5 [::o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (43178%num) (43192%num) (43191%num) _ _ _ _ E43178 H43192 H43191 Logic.eq_refl Logic.eq_refl.
 have H43190 : field te s (43190%num) 2 [::o 11;o 12] := cut_field choices phase te s (43190%num) (43154%num) _ _ 12 11 E43190 H43154.
 have H43189 : field te s (43189%num) 2 [::o 11;o 12] := copy_field choices phase te s (43189%num) (43190%num) _ _ E43189 H43190 Logic.eq_refl.
 have H43187 : field te s (43187%num) 2 [::o 11;o 12] := copy_field choices phase te s (43187%num) (43189%num) _ _ E43187 H43189 Logic.eq_refl.
 have H43180 : field te s (43180%num) 4 [::o 11;o 12;o 13;o 14] := glue choices phase te s (43180%num) (43188%num) (43187%num) _ _ _ _ E43180 H43188 H43187 Logic.eq_refl Logic.eq_refl.
 have H43186 : field te s (43186%num) 2 [::o 9;o 10] := cut_field choices phase te s (43186%num) (43154%num) _ _ 10 9 E43186 H43154.
 have H43185 : field te s (43185%num) 2 [::o 9;o 10] := copy_field choices phase te s (43185%num) (43186%num) _ _ E43185 H43186 Logic.eq_refl.
 have H43182 : field te s (43182%num) 2 [::o 9;o 10] := copy_field choices phase te s (43182%num) (43185%num) _ _ E43182 H43185 Logic.eq_refl.
 have H43184 : field te s (43184%num) 1 [::o 8] := cut_field choices phase te s (43184%num) (43154%num) _ _ 8 8 E43184 H43154.
 have H43183 : field te s (43183%num) 1 [::o 8] := copy_field choices phase te s (43183%num) (43184%num) _ _ E43183 H43184 Logic.eq_refl.
 have H43181 : field te s (43181%num) 1 [::o 8] := copy_field choices phase te s (43181%num) (43183%num) _ _ E43181 H43183 Logic.eq_refl.
 have H43179 : field te s (43179%num) 3 [::o 8;o 9;o 10] := glue choices phase te s (43179%num) (43182%num) (43181%num) _ _ _ _ E43179 H43182 H43181 Logic.eq_refl Logic.eq_refl.
 have H43177 : field te s (43177%num) 7 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (43177%num) (43180%num) (43179%num) _ _ _ _ E43177 H43180 H43179 Logic.eq_refl Logic.eq_refl.
 have H43145 : field te s (43145%num) 12 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (43145%num) (43178%num) (43177%num) _ _ _ _ E43145 H43178 H43177 Logic.eq_refl Logic.eq_refl.
 have H43176 : field te s (43176%num) 1 [::o 7] := cut_field choices phase te s (43176%num) (43154%num) _ _ 7 7 E43176 H43154.
 have H43175 : field te s (43175%num) 1 [::o 7] := copy_field choices phase te s (43175%num) (43176%num) _ _ E43175 H43176 Logic.eq_refl.
 have H43172 : field te s (43172%num) 1 [::o 7] := copy_field choices phase te s (43172%num) (43175%num) _ _ E43172 H43175 Logic.eq_refl.
 have H43174 : field te s (43174%num) 1 [::o 6] := cut_field choices phase te s (43174%num) (43154%num) _ _ 6 6 E43174 H43154.
 have H43173 : field te s (43173%num) 1 [::o 6] := copy_field choices phase te s (43173%num) (43174%num) _ _ E43173 H43174 Logic.eq_refl.
 have H43171 : field te s (43171%num) 1 [::o 6] := copy_field choices phase te s (43171%num) (43173%num) _ _ E43171 H43173 Logic.eq_refl.
 have H43164 : field te s (43164%num) 2 [::o 6;o 7] := glue choices phase te s (43164%num) (43172%num) (43171%num) _ _ _ _ E43164 H43172 H43171 Logic.eq_refl Logic.eq_refl.
 have H43170 : field te s (43170%num) 1 [::o 5] := cut_field choices phase te s (43170%num) (43154%num) _ _ 5 5 E43170 H43154.
 have H43169 : field te s (43169%num) 1 [::o 5] := copy_field choices phase te s (43169%num) (43170%num) _ _ E43169 H43170 Logic.eq_refl.
 have H43166 : field te s (43166%num) 1 [::o 5] := copy_field choices phase te s (43166%num) (43169%num) _ _ E43166 H43169 Logic.eq_refl.
 have H43168 : field te s (43168%num) 1 [::o 4] := cut_field choices phase te s (43168%num) (43154%num) _ _ 4 4 E43168 H43154.
 have H43167 : field te s (43167%num) 1 [::o 4] := copy_field choices phase te s (43167%num) (43168%num) _ _ E43167 H43168 Logic.eq_refl.
 have H43165 : field te s (43165%num) 1 [::o 4] := copy_field choices phase te s (43165%num) (43167%num) _ _ E43165 H43167 Logic.eq_refl.
 have H43163 : field te s (43163%num) 2 [::o 4;o 5] := glue choices phase te s (43163%num) (43166%num) (43165%num) _ _ _ _ E43163 H43166 H43165 Logic.eq_refl Logic.eq_refl.
 have H43147 : field te s (43147%num) 4 [::o 4;o 5;o 6;o 7] := glue choices phase te s (43147%num) (43164%num) (43163%num) _ _ _ _ E43147 H43164 H43163 Logic.eq_refl Logic.eq_refl.
 have H43162 : field te s (43162%num) 1 [::o 3] := cut_field choices phase te s (43162%num) (43154%num) _ _ 3 3 E43162 H43154.
 have H43161 : field te s (43161%num) 1 [::o 3] := copy_field choices phase te s (43161%num) (43162%num) _ _ E43161 H43162 Logic.eq_refl.
 have H43158 : field te s (43158%num) 1 [::o 3] := copy_field choices phase te s (43158%num) (43161%num) _ _ E43158 H43161 Logic.eq_refl.
 have H43160 : field te s (43160%num) 1 [::o 2] := cut_field choices phase te s (43160%num) (43154%num) _ _ 2 2 E43160 H43154.
 have H43159 : field te s (43159%num) 1 [::o 2] := copy_field choices phase te s (43159%num) (43160%num) _ _ E43159 H43160 Logic.eq_refl.
 have H43157 : field te s (43157%num) 1 [::o 2] := copy_field choices phase te s (43157%num) (43159%num) _ _ E43157 H43159 Logic.eq_refl.
 have H43149 : field te s (43149%num) 2 [::o 2;o 3] := glue choices phase te s (43149%num) (43158%num) (43157%num) _ _ _ _ E43149 H43158 H43157 Logic.eq_refl Logic.eq_refl.
 have H43156 : field te s (43156%num) 1 [::o 1] := cut_field choices phase te s (43156%num) (43154%num) _ _ 1 1 E43156 H43154.
 have H43155 : field te s (43155%num) 1 [::o 1] := copy_field choices phase te s (43155%num) (43156%num) _ _ E43155 H43156 Logic.eq_refl.
 have H43151 : field te s (43151%num) 1 [::o 1] := copy_field choices phase te s (43151%num) (43155%num) _ _ E43151 H43155 Logic.eq_refl.
 have H43153 : field te s (43153%num) 1 [::o 0] := cut_field choices phase te s (43153%num) (43154%num) _ _ 0 0 E43153 H43154.
 have H43152 : field te s (43152%num) 1 [::o 0] := copy_field choices phase te s (43152%num) (43153%num) _ _ E43152 H43153 Logic.eq_refl.
 have H43150 : field te s (43150%num) 1 [::o 0] := copy_field choices phase te s (43150%num) (43152%num) _ _ E43150 H43152 Logic.eq_refl.
 have H43148 : field te s (43148%num) 2 [::o 0;o 1] := glue choices phase te s (43148%num) (43151%num) (43150%num) _ _ _ _ E43148 H43151 H43150 Logic.eq_refl Logic.eq_refl.
 have H43146 : field te s (43146%num) 4 [::o 0;o 1;o 2;o 3] := glue choices phase te s (43146%num) (43149%num) (43148%num) _ _ _ _ E43146 H43149 H43148 Logic.eq_refl Logic.eq_refl.
 have H43144 : field te s (43144%num) 8 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7] := glue choices phase te s (43144%num) (43147%num) (43146%num) _ _ _ _ E43144 H43147 H43146 Logic.eq_refl Logic.eq_refl.
 have H43142 : field te s (43142%num) 20 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (43142%num) (43145%num) (43144%num) _ _ _ _ E43142 H43145 H43144 Logic.eq_refl Logic.eq_refl.
 have H43141 : field te s (43141%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43141%num) (43143%num) (43142%num) _ _ _ _ E43141 H43143 H43142 Logic.eq_refl Logic.eq_refl.
 have H43139 : field te s (43139%num) 63 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (43139%num) (43141%num) _ _ 62 0 E43139 H43141.
 have H41719 : field te s (41719%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;sd o] := glue choices phase te s (41719%num) (43140%num) (43139%num) _ _ _ _ E41719 H43140 H43139 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H41719).
Qed.
Definition nodes41712 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_61548;
 lo_module_0_stmt_61549;
 lo_module_0_stmt_61550;
 lo_module_0_stmt_61551;
 lo_module_0_stmt_61552;
 lo_module_0_stmt_61553;
 lo_module_0_stmt_61554;
 lo_module_0_stmt_61555;
 lo_module_0_stmt_61556;
 lo_module_0_stmt_61557;
 lo_module_0_stmt_61558;
 lo_module_0_stmt_61559;
 lo_module_0_stmt_61560;
 lo_module_0_stmt_61561;
 lo_module_0_stmt_61562;
 lo_module_0_stmt_61563;
 lo_module_0_stmt_61564;
 lo_module_0_stmt_61565;
 lo_module_0_stmt_61566;
 lo_module_0_stmt_61567;
 lo_module_0_stmt_61568;
 lo_module_0_stmt_61569;
 lo_module_0_stmt_61570;
 lo_module_0_stmt_61571;
 lo_module_0_stmt_61572;
 lo_module_0_stmt_61573;
 lo_module_0_stmt_61574;
 lo_module_0_stmt_61575;
 lo_module_0_stmt_61576;
 lo_module_0_stmt_61577;
 lo_module_0_stmt_61578;
 lo_module_0_stmt_61579;
 lo_module_0_stmt_61580;
 lo_module_0_stmt_61581;
 lo_module_0_stmt_61582;
 lo_module_0_stmt_61583;
 lo_module_0_stmt_61584;
 lo_module_0_stmt_61585;
 lo_module_0_stmt_61586;
 lo_module_0_stmt_61587;
 lo_module_0_stmt_61588;
 lo_module_0_stmt_61589;
 lo_module_0_stmt_61590;
 lo_module_0_stmt_61591;
 lo_module_0_stmt_61592;
 lo_module_0_stmt_61593;
 lo_module_0_stmt_61594;
 lo_module_0_stmt_61595;
 lo_module_0_stmt_61596;
 lo_module_0_stmt_61597;
 lo_module_0_stmt_61598;
 lo_module_0_stmt_61599;
 lo_module_0_stmt_61600;
 lo_module_0_stmt_61601;
 lo_module_0_stmt_61602;
 lo_module_0_stmt_61603;
 lo_module_0_stmt_61604;
 lo_module_0_stmt_61605;
 lo_module_0_stmt_61606;
 lo_module_0_stmt_61607;
 lo_module_0_stmt_61608;
 lo_module_0_stmt_61609;
 lo_module_0_stmt_61610;
 lo_module_0_stmt_61611;
 lo_module_0_stmt_61612;
 lo_module_0_stmt_61613;
 lo_module_0_stmt_61614;
 lo_module_0_stmt_61615;
 lo_module_0_stmt_61616;
 lo_module_0_stmt_61617;
 lo_module_0_stmt_61618;
 lo_module_0_stmt_61619;
 lo_module_0_stmt_61620;
 lo_module_0_stmt_61621;
 lo_module_0_stmt_61622;
 lo_module_0_stmt_61623;
 lo_module_0_stmt_61624;
 lo_module_0_stmt_61625;
 lo_module_0_stmt_61626;
 lo_module_0_stmt_61627;
 lo_module_0_stmt_61628;
 lo_module_0_stmt_61629;
 lo_module_0_stmt_61630;
 lo_module_0_stmt_61631;
 lo_module_0_stmt_61632;
 lo_module_0_stmt_61633;
 lo_module_0_stmt_61634;
 lo_module_0_stmt_61635;
 lo_module_0_stmt_61636;
 lo_module_0_stmt_61637;
 lo_module_0_stmt_61638;
 lo_module_0_stmt_61639;
 lo_module_0_stmt_61640;
 lo_module_0_stmt_61641;
 lo_module_0_stmt_61642;
 lo_module_0_stmt_61643;
 lo_module_0_stmt_61644;
 lo_module_0_stmt_61645;
 lo_module_0_stmt_61646;
 lo_module_0_stmt_61647;
 lo_module_0_stmt_61648;
 lo_module_0_stmt_61649;
 lo_module_0_stmt_61650;
 lo_module_0_stmt_61651;
 lo_module_0_stmt_61652;
 lo_module_0_stmt_61653;
 lo_module_0_stmt_61654;
 lo_module_0_stmt_61655;
 lo_module_0_stmt_61656;
 lo_module_0_stmt_61657;
 lo_module_0_stmt_61658;
 lo_module_0_stmt_61659;
 lo_module_0_stmt_61660;
 lo_module_0_stmt_61661;
 lo_module_0_stmt_61662;
 lo_module_0_stmt_61663;
 lo_module_0_stmt_61664;
 lo_module_0_stmt_61665;
 lo_module_0_stmt_61666;
 lo_module_0_stmt_61667;
 lo_module_0_stmt_61668;
 lo_module_0_stmt_61669;
 lo_module_0_stmt_61670;
 lo_module_0_stmt_61671;
 lo_module_0_stmt_61672;
 lo_module_0_stmt_61673;
 lo_module_0_stmt_61674;
 lo_module_0_stmt_61675;
 lo_module_0_stmt_61676;
 lo_module_0_stmt_61677;
 lo_module_0_stmt_61678;
 lo_module_0_stmt_61679;
 lo_module_0_stmt_61680;
 lo_module_0_stmt_61681;
 lo_module_0_stmt_61682;
 lo_module_0_stmt_61683;
 lo_module_0_stmt_61684;
 lo_module_0_stmt_61685;
 lo_module_0_stmt_61686;
 lo_module_0_stmt_61687;
 lo_module_0_stmt_61688;
 lo_module_0_stmt_61689;
 lo_module_0_stmt_61690;
 lo_module_0_stmt_61691;
 lo_module_0_stmt_61692;
 lo_module_0_stmt_61693;
 lo_module_0_stmt_61694;
 lo_module_0_stmt_61695;
 lo_module_0_stmt_61696;
 lo_module_0_stmt_61697;
 lo_module_0_stmt_61698;
 lo_module_0_stmt_61699;
 lo_module_0_stmt_61700;
 lo_module_0_stmt_61701;
 lo_module_0_stmt_61702;
 lo_module_0_stmt_61703;
 lo_module_0_stmt_61704].
Lemma eval41712 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes41712 ->
 (Store.acc (41712%num) s) = incoming (active s (19320%num)) (Store.acc (19164%num) s) (Store.acc (21061%num) s).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E43287 E].
 destruct E as [E43398 E].
 destruct E as [E43397 E].
 destruct E as [E19357 E].
 destruct E as [E43396 E].
 destruct E as [E43395 E].
 destruct E as [E19356 E].
 destruct E as [E43392 E].
 destruct E as [E43394 E].
 destruct E as [E43393 E].
 destruct E as [E19354 E].
 destruct E as [E43387 E].
 destruct E as [E43391 E].
 destruct E as [E43390 E].
 destruct E as [E19359 E].
 destruct E as [E43389 E].
 destruct E as [E43388 E].
 destruct E as [E19358 E].
 destruct E as [E43386 E].
 destruct E as [E43375 E].
 destruct E as [E43385 E].
 destruct E as [E43384 E].
 destruct E as [E19363 E].
 destruct E as [E43383 E].
 destruct E as [E43382 E].
 destruct E as [E19362 E].
 destruct E as [E43377 E].
 destruct E as [E43381 E].
 destruct E as [E43380 E].
 destruct E as [E19365 E].
 destruct E as [E43379 E].
 destruct E as [E43378 E].
 destruct E as [E19364 E].
 destruct E as [E43376 E].
 destruct E as [E43374 E].
 destruct E as [E43351 E].
 destruct E as [E43373 E].
 destruct E as [E43372 E].
 destruct E as [E19371 E].
 destruct E as [E43371 E].
 destruct E as [E43370 E].
 destruct E as [E19370 E].
 destruct E as [E43365 E].
 destruct E as [E43369 E].
 destruct E as [E43368 E].
 destruct E as [E19373 E].
 destruct E as [E43367 E].
 destruct E as [E43366 E].
 destruct E as [E19372 E].
 destruct E as [E43364 E].
 destruct E as [E43353 E].
 destruct E as [E43363 E].
 destruct E as [E43362 E].
 destruct E as [E19377 E].
 destruct E as [E43361 E].
 destruct E as [E43360 E].
 destruct E as [E19376 E].
 destruct E as [E43355 E].
 destruct E as [E43359 E].
 destruct E as [E43358 E].
 destruct E as [E19379 E].
 destruct E as [E43357 E].
 destruct E as [E43356 E].
 destruct E as [E19378 E].
 destruct E as [E43354 E].
 destruct E as [E43352 E].
 destruct E as [E43350 E].
 destruct E as [E43278 E].
 destruct E as [E43349 E].
 destruct E as [E43348 E].
 destruct E as [E19387 E].
 destruct E as [E43347 E].
 destruct E as [E43346 E].
 destruct E as [E19386 E].
 destruct E as [E43341 E].
 destruct E as [E43345 E].
 destruct E as [E43344 E].
 destruct E as [E19389 E].
 destruct E as [E43343 E].
 destruct E as [E43342 E].
 destruct E as [E19388 E].
 destruct E as [E43340 E].
 destruct E as [E43323 E].
 destruct E as [E43339 E].
 destruct E as [E43338 E].
 destruct E as [E19393 E].
 destruct E as [E43337 E].
 destruct E as [E43335 E].
 destruct E as [E43336 E].
 destruct E as [E43334 E].
 destruct E as [E43333 E].
 destruct E as [E19392 E].
 destruct E as [E43325 E].
 destruct E as [E43332 E].
 destruct E as [E43331 E].
 destruct E as [E19395 E].
 destruct E as [E43330 E].
 destruct E as [E43328 E].
 destruct E as [E43329 E].
 destruct E as [E43327 E].
 destruct E as [E43326 E].
 destruct E as [E19394 E].
 destruct E as [E43324 E].
 destruct E as [E43322 E].
 destruct E as [E43280 E].
 destruct E as [E43321 E].
 destruct E as [E43316 E].
 destruct E as [E19527 E].
 destruct E as [E43320 E].
 destruct E as [E43319 E].
 destruct E as [E43318 E].
 destruct E as [E43317 E].
 destruct E as [E43315 E].
 destruct E as [E43314 E].
 destruct E as [E19401 E].
 destruct E as [E43313 E].
 destruct E as [E43312 E].
 destruct E as [E19400 E].
 destruct E as [E43301 E].
 destruct E as [E43311 E].
 destruct E as [E43310 E].
 destruct E as [E43309 E].
 destruct E as [E43308 E].
 destruct E as [E43306 E].
 destruct E as [E43307 E].
 destruct E as [E43305 E].
 destruct E as [E43304 E].
 destruct E as [E19403 E].
 destruct E as [E43303 E].
 destruct E as [E43302 E].
 destruct E as [E19402 E].
 destruct E as [E43300 E].
 destruct E as [E43282 E].
 destruct E as [E43299 E].
 destruct E as [E43297 E].
 destruct E as [E43298 E].
 destruct E as [E43296 E].
 destruct E as [E43295 E].
 destruct E as [E19407 E].
 destruct E as [E43294 E].
 destruct E as [E43293 E].
 destruct E as [E19406 E].
 destruct E as [E43284 E].
 destruct E as [E43292 E].
 destruct E as [E43290 E].
 destruct E as [E43291 E].
 destruct E as [E43289 E].
 destruct E as [E43288 E].
 destruct E as [E19409 E].
 destruct E as [E43286 E].
 destruct E as [E43285 E].
 destruct E as [E19408 E].
 destruct E as [E43283 E].
 destruct E as [E43281 E].
 destruct E as [E43279 E].
 destruct E as [E43277 E].
 destruct E as [E41712 E].
 have H21061 := input te s (21061%num) 64 T21061 W21061.
 pose o := nth false (Store.acc (21061%num) s).
 have H19164 := input te s (19164%num) 2 T19164 W19164.
 pose p := nth false (Store.acc (19164%num) s).
 have H43287 : field te s (43287%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (43287%num) (21061%num) _ _ E43287 H21061 Logic.eq_refl.
 have H43398 : field te s (43398%num) 1 [::o 63] := cut_field choices phase te s (43398%num) (43287%num) _ _ 63 63 E43398 H43287.
 have H43397 : field te s (43397%num) 1 [::o 63] := copy_field choices phase te s (43397%num) (43398%num) _ _ E43397 H43398 Logic.eq_refl.
 have H19357 : field te s (19357%num) 1 [::o 63] := copy_field choices phase te s (19357%num) (43397%num) _ _ E19357 H43397 Logic.eq_refl.
 have H43396 : field te s (43396%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (43396%num) (43287%num) _ _ 62 43 E43396 H43287.
 have H43395 : field te s (43395%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (43395%num) (43396%num) _ _ E43395 H43396 Logic.eq_refl.
 have H19356 : field te s (19356%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (19356%num) (43395%num) _ _ E19356 H43395 Logic.eq_refl.
 have H43392 : field te s (43392%num) 21 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43392%num) (19357%num) (19356%num) _ _ _ _ E43392 H19357 H19356 Logic.eq_refl Logic.eq_refl.
 have H43394 : field te s (43394%num) 1 [::o 42] := cut_field choices phase te s (43394%num) (43287%num) _ _ 42 42 E43394 H43287.
 have H43393 : field te s (43393%num) 1 [::o 42] := copy_field choices phase te s (43393%num) (43394%num) _ _ E43393 H43394 Logic.eq_refl.
 have H19354 : field te s (19354%num) 1 [::o 42] := copy_field choices phase te s (19354%num) (43393%num) _ _ E19354 H43393 Logic.eq_refl.
 have H43387 : field te s (43387%num) 22 [::o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43387%num) (43392%num) (19354%num) _ _ _ _ E43387 H43392 H19354 Logic.eq_refl Logic.eq_refl.
 have H43391 : field te s (43391%num) 1 [::o 41] := cut_field choices phase te s (43391%num) (43287%num) _ _ 41 41 E43391 H43287.
 have H43390 : field te s (43390%num) 1 [::o 41] := copy_field choices phase te s (43390%num) (43391%num) _ _ E43390 H43391 Logic.eq_refl.
 have H19359 : field te s (19359%num) 1 [::o 41] := copy_field choices phase te s (19359%num) (43390%num) _ _ E19359 H43390 Logic.eq_refl.
 have H43389 : field te s (43389%num) 1 [::o 40] := cut_field choices phase te s (43389%num) (43287%num) _ _ 40 40 E43389 H43287.
 have H43388 : field te s (43388%num) 1 [::o 40] := copy_field choices phase te s (43388%num) (43389%num) _ _ E43388 H43389 Logic.eq_refl.
 have H19358 : field te s (19358%num) 1 [::o 40] := copy_field choices phase te s (19358%num) (43388%num) _ _ E19358 H43388 Logic.eq_refl.
 have H43386 : field te s (43386%num) 2 [::o 40;o 41] := glue choices phase te s (43386%num) (19359%num) (19358%num) _ _ _ _ E43386 H19359 H19358 Logic.eq_refl Logic.eq_refl.
 have H43375 : field te s (43375%num) 24 [::o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43375%num) (43387%num) (43386%num) _ _ _ _ E43375 H43387 H43386 Logic.eq_refl Logic.eq_refl.
 have H43385 : field te s (43385%num) 1 [::o 39] := cut_field choices phase te s (43385%num) (43287%num) _ _ 39 39 E43385 H43287.
 have H43384 : field te s (43384%num) 1 [::o 39] := copy_field choices phase te s (43384%num) (43385%num) _ _ E43384 H43385 Logic.eq_refl.
 have H19363 : field te s (19363%num) 1 [::o 39] := copy_field choices phase te s (19363%num) (43384%num) _ _ E19363 H43384 Logic.eq_refl.
 have H43383 : field te s (43383%num) 1 [::o 38] := cut_field choices phase te s (43383%num) (43287%num) _ _ 38 38 E43383 H43287.
 have H43382 : field te s (43382%num) 1 [::o 38] := copy_field choices phase te s (43382%num) (43383%num) _ _ E43382 H43383 Logic.eq_refl.
 have H19362 : field te s (19362%num) 1 [::o 38] := copy_field choices phase te s (19362%num) (43382%num) _ _ E19362 H43382 Logic.eq_refl.
 have H43377 : field te s (43377%num) 2 [::o 38;o 39] := glue choices phase te s (43377%num) (19363%num) (19362%num) _ _ _ _ E43377 H19363 H19362 Logic.eq_refl Logic.eq_refl.
 have H43381 : field te s (43381%num) 1 [::o 37] := cut_field choices phase te s (43381%num) (43287%num) _ _ 37 37 E43381 H43287.
 have H43380 : field te s (43380%num) 1 [::o 37] := copy_field choices phase te s (43380%num) (43381%num) _ _ E43380 H43381 Logic.eq_refl.
 have H19365 : field te s (19365%num) 1 [::o 37] := copy_field choices phase te s (19365%num) (43380%num) _ _ E19365 H43380 Logic.eq_refl.
 have H43379 : field te s (43379%num) 1 [::o 36] := cut_field choices phase te s (43379%num) (43287%num) _ _ 36 36 E43379 H43287.
 have H43378 : field te s (43378%num) 1 [::o 36] := copy_field choices phase te s (43378%num) (43379%num) _ _ E43378 H43379 Logic.eq_refl.
 have H19364 : field te s (19364%num) 1 [::o 36] := copy_field choices phase te s (19364%num) (43378%num) _ _ E19364 H43378 Logic.eq_refl.
 have H43376 : field te s (43376%num) 2 [::o 36;o 37] := glue choices phase te s (43376%num) (19365%num) (19364%num) _ _ _ _ E43376 H19365 H19364 Logic.eq_refl Logic.eq_refl.
 have H43374 : field te s (43374%num) 4 [::o 36;o 37;o 38;o 39] := glue choices phase te s (43374%num) (43377%num) (43376%num) _ _ _ _ E43374 H43377 H43376 Logic.eq_refl Logic.eq_refl.
 have H43351 : field te s (43351%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43351%num) (43375%num) (43374%num) _ _ _ _ E43351 H43375 H43374 Logic.eq_refl Logic.eq_refl.
 have H43373 : field te s (43373%num) 2 [::o 34;o 35] := cut_field choices phase te s (43373%num) (43287%num) _ _ 35 34 E43373 H43287.
 have H43372 : field te s (43372%num) 2 [::o 34;o 35] := copy_field choices phase te s (43372%num) (43373%num) _ _ E43372 H43373 Logic.eq_refl.
 have H19371 : field te s (19371%num) 2 [::o 34;o 35] := copy_field choices phase te s (19371%num) (43372%num) _ _ E19371 H43372 Logic.eq_refl.
 have H43371 : field te s (43371%num) 2 [::o 32;o 33] := cut_field choices phase te s (43371%num) (43287%num) _ _ 33 32 E43371 H43287.
 have H43370 : field te s (43370%num) 2 [::o 32;o 33] := copy_field choices phase te s (43370%num) (43371%num) _ _ E43370 H43371 Logic.eq_refl.
 have H19370 : field te s (19370%num) 2 [::o 32;o 33] := copy_field choices phase te s (19370%num) (43370%num) _ _ E19370 H43370 Logic.eq_refl.
 have H43365 : field te s (43365%num) 4 [::o 32;o 33;o 34;o 35] := glue choices phase te s (43365%num) (19371%num) (19370%num) _ _ _ _ E43365 H19371 H19370 Logic.eq_refl Logic.eq_refl.
 have H43369 : field te s (43369%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (43369%num) (43287%num) _ _ 31 25 E43369 H43287.
 have H43368 : field te s (43368%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (43368%num) (43369%num) _ _ E43368 H43369 Logic.eq_refl.
 have H19373 : field te s (19373%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (19373%num) (43368%num) _ _ E19373 H43368 Logic.eq_refl.
 have H43367 : field te s (43367%num) 1 [::o 24] := cut_field choices phase te s (43367%num) (43287%num) _ _ 24 24 E43367 H43287.
 have H43366 : field te s (43366%num) 1 [::o 24] := copy_field choices phase te s (43366%num) (43367%num) _ _ E43366 H43367 Logic.eq_refl.
 have H19372 : field te s (19372%num) 1 [::o 24] := copy_field choices phase te s (19372%num) (43366%num) _ _ E19372 H43366 Logic.eq_refl.
 have H43364 : field te s (43364%num) 8 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := glue choices phase te s (43364%num) (19373%num) (19372%num) _ _ _ _ E43364 H19373 H19372 Logic.eq_refl Logic.eq_refl.
 have H43353 : field te s (43353%num) 12 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (43353%num) (43365%num) (43364%num) _ _ _ _ E43353 H43365 H43364 Logic.eq_refl Logic.eq_refl.
 have H43363 : field te s (43363%num) 1 [::o 23] := cut_field choices phase te s (43363%num) (43287%num) _ _ 23 23 E43363 H43287.
 have H43362 : field te s (43362%num) 1 [::o 23] := copy_field choices phase te s (43362%num) (43363%num) _ _ E43362 H43363 Logic.eq_refl.
 have H19377 : field te s (19377%num) 1 [::o 23] := copy_field choices phase te s (19377%num) (43362%num) _ _ E19377 H43362 Logic.eq_refl.
 have H43361 : field te s (43361%num) 1 [::o 22] := cut_field choices phase te s (43361%num) (43287%num) _ _ 22 22 E43361 H43287.
 have H43360 : field te s (43360%num) 1 [::o 22] := copy_field choices phase te s (43360%num) (43361%num) _ _ E43360 H43361 Logic.eq_refl.
 have H19376 : field te s (19376%num) 1 [::o 22] := copy_field choices phase te s (19376%num) (43360%num) _ _ E19376 H43360 Logic.eq_refl.
 have H43355 : field te s (43355%num) 2 [::o 22;o 23] := glue choices phase te s (43355%num) (19377%num) (19376%num) _ _ _ _ E43355 H19377 H19376 Logic.eq_refl Logic.eq_refl.
 have H43359 : field te s (43359%num) 1 [::o 21] := cut_field choices phase te s (43359%num) (43287%num) _ _ 21 21 E43359 H43287.
 have H43358 : field te s (43358%num) 1 [::o 21] := copy_field choices phase te s (43358%num) (43359%num) _ _ E43358 H43359 Logic.eq_refl.
 have H19379 : field te s (19379%num) 1 [::o 21] := copy_field choices phase te s (19379%num) (43358%num) _ _ E19379 H43358 Logic.eq_refl.
 have H43357 : field te s (43357%num) 1 [::o 20] := cut_field choices phase te s (43357%num) (43287%num) _ _ 20 20 E43357 H43287.
 have H43356 : field te s (43356%num) 1 [::o 20] := copy_field choices phase te s (43356%num) (43357%num) _ _ E43356 H43357 Logic.eq_refl.
 have H19378 : field te s (19378%num) 1 [::o 20] := copy_field choices phase te s (19378%num) (43356%num) _ _ E19378 H43356 Logic.eq_refl.
 have H43354 : field te s (43354%num) 2 [::o 20;o 21] := glue choices phase te s (43354%num) (19379%num) (19378%num) _ _ _ _ E43354 H19379 H19378 Logic.eq_refl Logic.eq_refl.
 have H43352 : field te s (43352%num) 4 [::o 20;o 21;o 22;o 23] := glue choices phase te s (43352%num) (43355%num) (43354%num) _ _ _ _ E43352 H43355 H43354 Logic.eq_refl Logic.eq_refl.
 have H43350 : field te s (43350%num) 16 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (43350%num) (43353%num) (43352%num) _ _ _ _ E43350 H43353 H43352 Logic.eq_refl Logic.eq_refl.
 have H43278 : field te s (43278%num) 44 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43278%num) (43351%num) (43350%num) _ _ _ _ E43278 H43351 H43350 Logic.eq_refl Logic.eq_refl.
 have H43349 : field te s (43349%num) 1 [::o 19] := cut_field choices phase te s (43349%num) (43287%num) _ _ 19 19 E43349 H43287.
 have H43348 : field te s (43348%num) 1 [::o 19] := copy_field choices phase te s (43348%num) (43349%num) _ _ E43348 H43349 Logic.eq_refl.
 have H19387 : field te s (19387%num) 1 [::o 19] := copy_field choices phase te s (19387%num) (43348%num) _ _ E19387 H43348 Logic.eq_refl.
 have H43347 : field te s (43347%num) 1 [::o 18] := cut_field choices phase te s (43347%num) (43287%num) _ _ 18 18 E43347 H43287.
 have H43346 : field te s (43346%num) 1 [::o 18] := copy_field choices phase te s (43346%num) (43347%num) _ _ E43346 H43347 Logic.eq_refl.
 have H19386 : field te s (19386%num) 1 [::o 18] := copy_field choices phase te s (19386%num) (43346%num) _ _ E19386 H43346 Logic.eq_refl.
 have H43341 : field te s (43341%num) 2 [::o 18;o 19] := glue choices phase te s (43341%num) (19387%num) (19386%num) _ _ _ _ E43341 H19387 H19386 Logic.eq_refl Logic.eq_refl.
 have H43345 : field te s (43345%num) 1 [::o 17] := cut_field choices phase te s (43345%num) (43287%num) _ _ 17 17 E43345 H43287.
 have H43344 : field te s (43344%num) 1 [::o 17] := copy_field choices phase te s (43344%num) (43345%num) _ _ E43344 H43345 Logic.eq_refl.
 have H19389 : field te s (19389%num) 1 [::o 17] := copy_field choices phase te s (19389%num) (43344%num) _ _ E19389 H43344 Logic.eq_refl.
 have H43343 : field te s (43343%num) 2 [::o 15;o 16] := cut_field choices phase te s (43343%num) (43287%num) _ _ 16 15 E43343 H43287.
 have H43342 : field te s (43342%num) 2 [::o 15;o 16] := copy_field choices phase te s (43342%num) (43343%num) _ _ E43342 H43343 Logic.eq_refl.
 have H19388 : field te s (19388%num) 2 [::o 15;o 16] := copy_field choices phase te s (19388%num) (43342%num) _ _ E19388 H43342 Logic.eq_refl.
 have H43340 : field te s (43340%num) 3 [::o 15;o 16;o 17] := glue choices phase te s (43340%num) (19389%num) (19388%num) _ _ _ _ E43340 H19389 H19388 Logic.eq_refl Logic.eq_refl.
 have H43323 : field te s (43323%num) 5 [::o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (43323%num) (43341%num) (43340%num) _ _ _ _ E43323 H43341 H43340 Logic.eq_refl Logic.eq_refl.
 have H43339 : field te s (43339%num) 2 [::o 13;o 14] := cut_field choices phase te s (43339%num) (43287%num) _ _ 14 13 E43339 H43287.
 have H43338 : field te s (43338%num) 2 [::o 13;o 14] := copy_field choices phase te s (43338%num) (43339%num) _ _ E43338 H43339 Logic.eq_refl.
 have H19393 : field te s (19393%num) 2 [::o 13;o 14] := copy_field choices phase te s (19393%num) (43338%num) _ _ E19393 H43338 Logic.eq_refl.
 have H43337 : field te s (43337%num) 2 [::o 11;o 12] := cut_field choices phase te s (43337%num) (43287%num) _ _ 12 11 E43337 H43287.
 have H43335 : field te s (43335%num) 2 [::o 11;o 12] := copy_field choices phase te s (43335%num) (43337%num) _ _ E43335 H43337 Logic.eq_refl.
 have H43336 : field te s (43336%num) 2 [::p 0;p 1].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43336 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H19164) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H19164) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19334%num) s)); rewrite B in V; exact V. }
 have H43334 : field te s (43334%num) 2 [::p 0;p 1].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43334 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H19164) (proj1 H43336) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H19164) (proj2 H43336) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19328%num) s)); rewrite B in V; exact V. }
 have H43333 : field te s (43333%num) 2 [::(choose s (19320%num) (o 11) (p 0));(choose s (19320%num) (o 12) (p 1))].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43333 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H43335) (proj1 H43334) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H43335) (proj2 H43334) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19320%num) s)); rewrite B in V; exact V. }
 have H19392 : field te s (19392%num) 2 [::(choose s (19320%num) (o 11) (p 0));(choose s (19320%num) (o 12) (p 1))] := copy_field choices phase te s (19392%num) (43333%num) _ _ E19392 H43333 Logic.eq_refl.
 have H43325 : field te s (43325%num) 4 [::(choose s (19320%num) (o 11) (p 0));(choose s (19320%num) (o 12) (p 1));o 13;o 14] := glue choices phase te s (43325%num) (19393%num) (19392%num) _ _ _ _ E43325 H19393 H19392 Logic.eq_refl Logic.eq_refl.
 have H43332 : field te s (43332%num) 2 [::o 9;o 10] := cut_field choices phase te s (43332%num) (43287%num) _ _ 10 9 E43332 H43287.
 have H43331 : field te s (43331%num) 2 [::o 9;o 10] := copy_field choices phase te s (43331%num) (43332%num) _ _ E43331 H43332 Logic.eq_refl.
 have H19395 : field te s (19395%num) 2 [::o 9;o 10] := copy_field choices phase te s (19395%num) (43331%num) _ _ E19395 H43331 Logic.eq_refl.
 have H43330 : field te s (43330%num) 2 [::p 0;p 1].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43330 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H19164) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H19164) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19455%num) s)); rewrite B in V; exact V. }
 have H43328 : field te s (43328%num) 2 [::p 0;p 1].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43328 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H19164) (proj1 H43330) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H19164) (proj2 H43330) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19449%num) s)); rewrite B in V; exact V. }
 have H43329 : field te s (43329%num) 1 [::o 8] := cut_field choices phase te s (43329%num) (43287%num) _ _ 8 8 E43329 H43287.
 have H43327 : field te s (43327%num) 1 [::o 8] := copy_field choices phase te s (43327%num) (43329%num) _ _ E43327 H43329 Logic.eq_refl.
 have H43326 : field te s (43326%num) 2 [::(choose s (19320%num) (p 0) (o 8));(choose s (19320%num) (p 1) false)].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43326 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H43328) (proj1 H43327) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H43328) (proj2 H43327) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19320%num) s)); rewrite B in V; exact V. }
 have H19394 : field te s (19394%num) 1 [::(choose s (19320%num) (p 0) (o 8))] := cut_field choices phase te s (19394%num) (43326%num) _ _ 0 0 E19394 H43326.
 have H43324 : field te s (43324%num) 3 [::(choose s (19320%num) (p 0) (o 8));o 9;o 10] := glue choices phase te s (43324%num) (19395%num) (19394%num) _ _ _ _ E43324 H19395 H19394 Logic.eq_refl Logic.eq_refl.
 have H43322 : field te s (43322%num) 7 [::(choose s (19320%num) (p 0) (o 8));o 9;o 10;(choose s (19320%num) (o 11) (p 0));(choose s (19320%num) (o 12) (p 1));o 13;o 14] := glue choices phase te s (43322%num) (43325%num) (43324%num) _ _ _ _ E43322 H43325 H43324 Logic.eq_refl Logic.eq_refl.
 have H43280 : field te s (43280%num) 12 [::(choose s (19320%num) (p 0) (o 8));o 9;o 10;(choose s (19320%num) (o 11) (p 0));(choose s (19320%num) (o 12) (p 1));o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (43280%num) (43323%num) (43322%num) _ _ _ _ E43280 H43323 H43322 Logic.eq_refl Logic.eq_refl.
 have H43321 : field te s (43321%num) 1 [::o 7] := cut_field choices phase te s (43321%num) (43287%num) _ _ 7 7 E43321 H43287.
 have H43316 : field te s (43316%num) 1 [::o 7] := copy_field choices phase te s (43316%num) (43321%num) _ _ E43316 H43321 Logic.eq_refl.
 have H19527 : field te s (19527%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (19527%num) (21061%num) _ _ E19527 H21061 Logic.eq_refl.
 have H43320 : field te s (43320%num) 1 [::o 3] := cut_field choices phase te s (43320%num) (19527%num) _ _ 3 3 E43320 H19527.
 have H43319 : field te s (43319%num) 1 [::o 3] := copy_field choices phase te s (43319%num) (43320%num) _ _ E43319 H43320 Logic.eq_refl.
 have H43318 : field te s (43318%num) 1 [::o 3] := copy_field choices phase te s (43318%num) (43319%num) _ _ E43318 H43319 Logic.eq_refl.
 have H43317 : field te s (43317%num) 1 [::o 3].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43317 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H43318) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H43318) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19334%num) s)); rewrite B in V; exact V. }
 have H43315 : field te s (43315%num) 1 [::o 3].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43315 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H43318) (proj1 H43317) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H43318) (proj2 H43317) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19328%num) s)); rewrite B in V; exact V. }
 have H43314 : field te s (43314%num) 1 [::(choose s (19320%num) (o 7) (o 3))].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43314 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H43316) (proj1 H43315) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H43316) (proj2 H43315) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19320%num) s)); rewrite B in V; exact V. }
 have H19401 : field te s (19401%num) 1 [::(choose s (19320%num) (o 7) (o 3))] := copy_field choices phase te s (19401%num) (43314%num) _ _ E19401 H43314 Logic.eq_refl.
 have H43313 : field te s (43313%num) 1 [::o 6] := cut_field choices phase te s (43313%num) (43287%num) _ _ 6 6 E43313 H43287.
 have H43312 : field te s (43312%num) 1 [::o 6] := copy_field choices phase te s (43312%num) (43313%num) _ _ E43312 H43313 Logic.eq_refl.
 have H19400 : field te s (19400%num) 1 [::o 6] := copy_field choices phase te s (19400%num) (43312%num) _ _ E19400 H43312 Logic.eq_refl.
 have H43301 : field te s (43301%num) 2 [::o 6;(choose s (19320%num) (o 7) (o 3))] := glue choices phase te s (43301%num) (19401%num) (19400%num) _ _ _ _ E43301 H19401 H19400 Logic.eq_refl Logic.eq_refl.
 have H43311 : field te s (43311%num) 1 [::o 1] := cut_field choices phase te s (43311%num) (19527%num) _ _ 1 1 E43311 H19527.
 have H43310 : field te s (43310%num) 1 [::o 1] := copy_field choices phase te s (43310%num) (43311%num) _ _ E43310 H43311 Logic.eq_refl.
 have H43309 : field te s (43309%num) 1 [::o 1] := copy_field choices phase te s (43309%num) (43310%num) _ _ E43309 H43310 Logic.eq_refl.
 have H43308 : field te s (43308%num) 1 [::o 1].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43308 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H43309) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H43309) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19455%num) s)); rewrite B in V; exact V. }
 have H43306 : field te s (43306%num) 1 [::o 1].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43306 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H43309) (proj1 H43308) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H43309) (proj2 H43308) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19449%num) s)); rewrite B in V; exact V. }
 have H43307 : field te s (43307%num) 1 [::o 5] := cut_field choices phase te s (43307%num) (43287%num) _ _ 5 5 E43307 H43287.
 have H43305 : field te s (43305%num) 1 [::o 5] := copy_field choices phase te s (43305%num) (43307%num) _ _ E43305 H43307 Logic.eq_refl.
 have H43304 : field te s (43304%num) 1 [::(choose s (19320%num) (o 1) (o 5))].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43304 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H43306) (proj1 H43305) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H43306) (proj2 H43305) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19320%num) s)); rewrite B in V; exact V. }
 have H19403 : field te s (19403%num) 1 [::(choose s (19320%num) (o 1) (o 5))] := copy_field choices phase te s (19403%num) (43304%num) _ _ E19403 H43304 Logic.eq_refl.
 have H43303 : field te s (43303%num) 1 [::o 4] := cut_field choices phase te s (43303%num) (43287%num) _ _ 4 4 E43303 H43287.
 have H43302 : field te s (43302%num) 1 [::o 4] := copy_field choices phase te s (43302%num) (43303%num) _ _ E43302 H43303 Logic.eq_refl.
 have H19402 : field te s (19402%num) 1 [::o 4] := copy_field choices phase te s (19402%num) (43302%num) _ _ E19402 H43302 Logic.eq_refl.
 have H43300 : field te s (43300%num) 2 [::o 4;(choose s (19320%num) (o 1) (o 5))] := glue choices phase te s (43300%num) (19403%num) (19402%num) _ _ _ _ E43300 H19403 H19402 Logic.eq_refl Logic.eq_refl.
 have H43282 : field te s (43282%num) 4 [::o 4;(choose s (19320%num) (o 1) (o 5));o 6;(choose s (19320%num) (o 7) (o 3))] := glue choices phase te s (43282%num) (43301%num) (43300%num) _ _ _ _ E43282 H43301 H43300 Logic.eq_refl Logic.eq_refl.
 have H43299 : field te s (43299%num) 1 [::o 3] := cut_field choices phase te s (43299%num) (43287%num) _ _ 3 3 E43299 H43287.
 have H43297 : field te s (43297%num) 1 [::o 3] := copy_field choices phase te s (43297%num) (43299%num) _ _ E43297 H43299 Logic.eq_refl.
 have H43298 : field te s (43298%num) 1 [::false].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43298 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref  in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19334%num) s)); rewrite B in V; exact V. }
 have H43296 : field te s (43296%num) 1 [::false].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43296 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H43298) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H43298) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19328%num) s)); rewrite B in V; exact V. }
 have H43295 : field te s (43295%num) 1 [::(choose s (19320%num) (o 3) false)].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43295 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H43297) (proj1 H43296) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H43297) (proj2 H43296) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19320%num) s)); rewrite B in V; exact V. }
 have H19407 : field te s (19407%num) 1 [::(choose s (19320%num) (o 3) false)] := copy_field choices phase te s (19407%num) (43295%num) _ _ E19407 H43295 Logic.eq_refl.
 have H43294 : field te s (43294%num) 1 [::o 2] := cut_field choices phase te s (43294%num) (43287%num) _ _ 2 2 E43294 H43287.
 have H43293 : field te s (43293%num) 1 [::o 2] := copy_field choices phase te s (43293%num) (43294%num) _ _ E43293 H43294 Logic.eq_refl.
 have H19406 : field te s (19406%num) 1 [::o 2] := copy_field choices phase te s (19406%num) (43293%num) _ _ E19406 H43293 Logic.eq_refl.
 have H43284 : field te s (43284%num) 2 [::o 2;(choose s (19320%num) (o 3) false)] := glue choices phase te s (43284%num) (19407%num) (19406%num) _ _ _ _ E43284 H19407 H19406 Logic.eq_refl Logic.eq_refl.
 have H43292 : field te s (43292%num) 1 [::false].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43292 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref  in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19455%num) s)); rewrite B in V; exact V. }
 have H43290 : field te s (43290%num) 1 [::false].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43290 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H43292) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H43292) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19449%num) s)); rewrite B in V; exact V. }
 have H43291 : field te s (43291%num) 1 [::o 1] := cut_field choices phase te s (43291%num) (43287%num) _ _ 1 1 E43291 H43287.
 have H43289 : field te s (43289%num) 1 [::o 1] := copy_field choices phase te s (43289%num) (43291%num) _ _ E43289 H43291 Logic.eq_refl.
 have H43288 : field te s (43288%num) 1 [::(choose s (19320%num) false (o 1))].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43288 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H43290) (proj1 H43289) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H43290) (proj2 H43289) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (19320%num) s)); rewrite B in V; exact V. }
 have H19409 : field te s (19409%num) 1 [::(choose s (19320%num) false (o 1))] := copy_field choices phase te s (19409%num) (43288%num) _ _ E19409 H43288 Logic.eq_refl.
 have H43286 : field te s (43286%num) 1 [::o 0] := cut_field choices phase te s (43286%num) (43287%num) _ _ 0 0 E43286 H43287.
 have H43285 : field te s (43285%num) 1 [::o 0] := copy_field choices phase te s (43285%num) (43286%num) _ _ E43285 H43286 Logic.eq_refl.
 have H19408 : field te s (19408%num) 1 [::o 0] := copy_field choices phase te s (19408%num) (43285%num) _ _ E19408 H43285 Logic.eq_refl.
 have H43283 : field te s (43283%num) 2 [::o 0;(choose s (19320%num) false (o 1))] := glue choices phase te s (43283%num) (19409%num) (19408%num) _ _ _ _ E43283 H19409 H19408 Logic.eq_refl Logic.eq_refl.
 have H43281 : field te s (43281%num) 4 [::o 0;(choose s (19320%num) false (o 1));o 2;(choose s (19320%num) (o 3) false)] := glue choices phase te s (43281%num) (43284%num) (43283%num) _ _ _ _ E43281 H43284 H43283 Logic.eq_refl Logic.eq_refl.
 have H43279 : field te s (43279%num) 8 [::o 0;(choose s (19320%num) false (o 1));o 2;(choose s (19320%num) (o 3) false);o 4;(choose s (19320%num) (o 1) (o 5));o 6;(choose s (19320%num) (o 7) (o 3))] := glue choices phase te s (43279%num) (43282%num) (43281%num) _ _ _ _ E43279 H43282 H43281 Logic.eq_refl Logic.eq_refl.
 have H43277 : field te s (43277%num) 20 [::o 0;(choose s (19320%num) false (o 1));o 2;(choose s (19320%num) (o 3) false);o 4;(choose s (19320%num) (o 1) (o 5));o 6;(choose s (19320%num) (o 7) (o 3));(choose s (19320%num) (p 0) (o 8));o 9;o 10;(choose s (19320%num) (o 11) (p 0));(choose s (19320%num) (o 12) (p 1));o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (43277%num) (43280%num) (43279%num) _ _ _ _ E43277 H43280 H43279 Logic.eq_refl Logic.eq_refl.
 have H41712 : field te s (41712%num) 64 [::o 0;(choose s (19320%num) false (o 1));o 2;(choose s (19320%num) (o 3) false);o 4;(choose s (19320%num) (o 1) (o 5));o 6;(choose s (19320%num) (o 7) (o 3));(choose s (19320%num) (p 0) (o 8));o 9;o 10;(choose s (19320%num) (o 11) (p 0));(choose s (19320%num) (o 12) (p 1));o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (41712%num) (43278%num) (43277%num) _ _ _ _ E41712 H43278 H43277 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H41712).
Qed.
Definition nodes45356 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_54232;
 lo_module_0_stmt_54265;
 lo_module_0_stmt_54362;
 lo_module_0_stmt_54363;
 lo_module_0_stmt_54264;
 lo_module_0_stmt_54364;
 lo_module_0_stmt_54365;
 lo_module_0_stmt_54366;
 lo_module_0_stmt_54263;
 lo_module_0_stmt_54367;
 lo_module_0_stmt_54368;
 lo_module_0_stmt_54369;
 lo_module_0_stmt_54262;
 lo_module_0_stmt_54357;
 lo_module_0_stmt_54358;
 lo_module_0_stmt_54261;
 lo_module_0_stmt_54359;
 lo_module_0_stmt_54360;
 lo_module_0_stmt_54361;
 lo_module_0_stmt_54370;
 lo_module_0_stmt_54260;
 lo_module_0_stmt_54351;
 lo_module_0_stmt_54352;
 lo_module_0_stmt_54259;
 lo_module_0_stmt_54353;
 lo_module_0_stmt_54354;
 lo_module_0_stmt_54355;
 lo_module_0_stmt_54258;
 lo_module_0_stmt_54346;
 lo_module_0_stmt_54347;
 lo_module_0_stmt_54257;
 lo_module_0_stmt_54348;
 lo_module_0_stmt_54349;
 lo_module_0_stmt_54350;
 lo_module_0_stmt_54356;
 lo_module_0_stmt_54371;
 lo_module_0_stmt_54256;
 lo_module_0_stmt_54339;
 lo_module_0_stmt_54340;
 lo_module_0_stmt_54255;
 lo_module_0_stmt_54341;
 lo_module_0_stmt_54342;
 lo_module_0_stmt_54343;
 lo_module_0_stmt_54254;
 lo_module_0_stmt_54334;
 lo_module_0_stmt_54335;
 lo_module_0_stmt_54253;
 lo_module_0_stmt_54336;
 lo_module_0_stmt_54337;
 lo_module_0_stmt_54338;
 lo_module_0_stmt_54344;
 lo_module_0_stmt_54252;
 lo_module_0_stmt_54328;
 lo_module_0_stmt_54329;
 lo_module_0_stmt_54251;
 lo_module_0_stmt_54330;
 lo_module_0_stmt_54331;
 lo_module_0_stmt_54332;
 lo_module_0_stmt_54250;
 lo_module_0_stmt_54323;
 lo_module_0_stmt_54324;
 lo_module_0_stmt_54249;
 lo_module_0_stmt_54325;
 lo_module_0_stmt_54326;
 lo_module_0_stmt_54327;
 lo_module_0_stmt_54333;
 lo_module_0_stmt_54345;
 lo_module_0_stmt_54372;
 lo_module_0_stmt_54248;
 lo_module_0_stmt_54315;
 lo_module_0_stmt_54316;
 lo_module_0_stmt_54247;
 lo_module_0_stmt_54317;
 lo_module_0_stmt_54318;
 lo_module_0_stmt_54319;
 lo_module_0_stmt_54246;
 lo_module_0_stmt_54309;
 lo_module_0_stmt_54310;
 lo_module_0_stmt_54311;
 lo_module_0_stmt_54245;
 lo_module_0_stmt_54312;
 lo_module_0_stmt_54313;
 lo_module_0_stmt_54314;
 lo_module_0_stmt_54320;
 lo_module_0_stmt_54244;
 lo_module_0_stmt_54303;
 lo_module_0_stmt_54304;
 lo_module_0_stmt_54243;
 lo_module_0_stmt_54305;
 lo_module_0_stmt_54306;
 lo_module_0_stmt_54307;
 lo_module_0_stmt_54242;
 lo_module_0_stmt_54297;
 lo_module_0_stmt_54298;
 lo_module_0_stmt_54241;
 lo_module_0_stmt_54299;
 lo_module_0_stmt_54269;
 lo_module_0_stmt_54300;
 lo_module_0_stmt_54301;
 lo_module_0_stmt_54302;
 lo_module_0_stmt_54308;
 lo_module_0_stmt_54321;
 lo_module_0_stmt_54240;
 lo_module_0_stmt_54290;
 lo_module_0_stmt_54291;
 lo_module_0_stmt_54239;
 lo_module_0_stmt_54292;
 lo_module_0_stmt_54293;
 lo_module_0_stmt_54294;
 lo_module_0_stmt_54238;
 lo_module_0_stmt_54284;
 lo_module_0_stmt_54285;
 lo_module_0_stmt_54286;
 lo_module_0_stmt_54237;
 lo_module_0_stmt_54287;
 lo_module_0_stmt_54288;
 lo_module_0_stmt_54289;
 lo_module_0_stmt_54295;
 lo_module_0_stmt_54236;
 lo_module_0_stmt_54278;
 lo_module_0_stmt_54279;
 lo_module_0_stmt_54235;
 lo_module_0_stmt_54280;
 lo_module_0_stmt_54281;
 lo_module_0_stmt_54282;
 lo_module_0_stmt_54234;
 lo_module_0_stmt_54270;
 lo_module_0_stmt_37100;
 lo_module_0_stmt_54205;
 lo_module_0_stmt_54271;
 lo_module_0_stmt_54272;
 lo_module_0_stmt_54273;
 lo_module_0_stmt_54274;
 lo_module_0_stmt_54233;
 lo_module_0_stmt_54275;
 lo_module_0_stmt_54276;
 lo_module_0_stmt_54277;
 lo_module_0_stmt_54283;
 lo_module_0_stmt_54296;
 lo_module_0_stmt_54322;
 lo_module_0_stmt_54373].
Lemma eval45356 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes45356 ->
 (Store.acc (45356%num) s) = supervisor_ret (active s (45354%num)) (Store.acc (21061%num) s).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E50423 E].
 destruct E as [E50299 E].
 destruct E as [E50298 E].
 destruct E as [E50295 E].
 destruct E as [E50297 E].
 destruct E as [E50296 E].
 destruct E as [E50294 E].
 destruct E as [E50291 E].
 destruct E as [E50293 E].
 destruct E as [E50292 E].
 destruct E as [E50290 E].
 destruct E as [E50289 E].
 destruct E as [E50305 E].
 destruct E as [E50304 E].
 destruct E as [E50301 E].
 destruct E as [E50303 E].
 destruct E as [E50302 E].
 destruct E as [E50300 E].
 destruct E as [E50288 E].
 destruct E as [E50287 E].
 destruct E as [E50313 E].
 destruct E as [E50312 E].
 destruct E as [E50309 E].
 destruct E as [E50311 E].
 destruct E as [E50310 E].
 destruct E as [E50308 E].
 destruct E as [E50307 E].
 destruct E as [E50319 E].
 destruct E as [E50318 E].
 destruct E as [E50315 E].
 destruct E as [E50317 E].
 destruct E as [E50316 E].
 destruct E as [E50314 E].
 destruct E as [E50306 E].
 destruct E as [E50286 E].
 destruct E as [E50285 E].
 destruct E as [E50329 E].
 destruct E as [E50328 E].
 destruct E as [E50325 E].
 destruct E as [E50327 E].
 destruct E as [E50326 E].
 destruct E as [E50324 E].
 destruct E as [E50323 E].
 destruct E as [E50335 E].
 destruct E as [E50334 E].
 destruct E as [E50331 E].
 destruct E as [E50333 E].
 destruct E as [E50332 E].
 destruct E as [E50330 E].
 destruct E as [E50322 E].
 destruct E as [E50321 E].
 destruct E as [E50343 E].
 destruct E as [E50342 E].
 destruct E as [E50339 E].
 destruct E as [E50341 E].
 destruct E as [E50340 E].
 destruct E as [E50338 E].
 destruct E as [E50337 E].
 destruct E as [E50349 E].
 destruct E as [E50348 E].
 destruct E as [E50345 E].
 destruct E as [E50347 E].
 destruct E as [E50346 E].
 destruct E as [E50344 E].
 destruct E as [E50336 E].
 destruct E as [E50320 E].
 destruct E as [E50284 E].
 destruct E as [E50283 E].
 destruct E as [E50361 E].
 destruct E as [E50360 E].
 destruct E as [E50357 E].
 destruct E as [E50359 E].
 destruct E as [E50358 E].
 destruct E as [E50356 E].
 destruct E as [E50355 E].
 destruct E as [E50368 E].
 destruct E as [E50367 E].
 destruct E as [E50366 E].
 destruct E as [E50363 E].
 destruct E as [E50365 E].
 destruct E as [E50364 E].
 destruct E as [E50362 E].
 destruct E as [E50354 E].
 destruct E as [E50353 E].
 destruct E as [E50376 E].
 destruct E as [E50375 E].
 destruct E as [E50372 E].
 destruct E as [E50374 E].
 destruct E as [E50373 E].
 destruct E as [E50371 E].
 destruct E as [E50370 E].
 destruct E as [E50384 E].
 destruct E as [E50383 E].
 destruct E as [E50378 E].
 destruct E as [E50382 E].
 destruct E as [E50381 E].
 destruct E as [E50380 E].
 destruct E as [E50379 E].
 destruct E as [E50377 E].
 destruct E as [E50369 E].
 destruct E as [E50352 E].
 destruct E as [E50351 E].
 destruct E as [E50394 E].
 destruct E as [E50393 E].
 destruct E as [E50390 E].
 destruct E as [E50392 E].
 destruct E as [E50391 E].
 destruct E as [E50389 E].
 destruct E as [E50388 E].
 destruct E as [E50401 E].
 destruct E as [E50400 E].
 destruct E as [E50399 E].
 destruct E as [E50396 E].
 destruct E as [E50398 E].
 destruct E as [E50397 E].
 destruct E as [E50395 E].
 destruct E as [E50387 E].
 destruct E as [E50386 E].
 destruct E as [E50409 E].
 destruct E as [E50408 E].
 destruct E as [E50405 E].
 destruct E as [E50407 E].
 destruct E as [E50406 E].
 destruct E as [E50404 E].
 destruct E as [E50403 E].
 destruct E as [E50419 E].
 destruct E as [E50416 E].
 destruct E as [E50424 E].
 destruct E as [E50418 E].
 destruct E as [E50417 E].
 destruct E as [E50415 E].
 destruct E as [E50414 E].
 destruct E as [E50411 E].
 destruct E as [E50413 E].
 destruct E as [E50412 E].
 destruct E as [E50410 E].
 destruct E as [E50402 E].
 destruct E as [E50385 E].
 destruct E as [E50350 E].
 destruct E as [E50282 E].
 destruct E as [E45356 E].
 have H21061 := input te s (21061%num) 64 T21061 W21061.
 pose o := nth false (Store.acc (21061%num) s).
 have H50423 : field te s (50423%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (50423%num) (21061%num) _ _ E50423 H21061 Logic.eq_refl.
 have H50299 : field te s (50299%num) 1 [::o 63] := cut_field choices phase te s (50299%num) (50423%num) _ _ 63 63 E50299 H50423.
 have H50298 : field te s (50298%num) 1 [::o 63] := copy_field choices phase te s (50298%num) (50299%num) _ _ E50298 H50299 Logic.eq_refl.
 have H50295 : field te s (50295%num) 1 [::o 63] := copy_field choices phase te s (50295%num) (50298%num) _ _ E50295 H50298 Logic.eq_refl.
 have H50297 : field te s (50297%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (50297%num) (50423%num) _ _ 62 43 E50297 H50423.
 have H50296 : field te s (50296%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (50296%num) (50297%num) _ _ E50296 H50297 Logic.eq_refl.
 have H50294 : field te s (50294%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (50294%num) (50296%num) _ _ E50294 H50296 Logic.eq_refl.
 have H50291 : field te s (50291%num) 21 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (50291%num) (50295%num) (50294%num) _ _ _ _ E50291 H50295 H50294 Logic.eq_refl Logic.eq_refl.
 have H50293 : field te s (50293%num) 1 [::o 42] := cut_field choices phase te s (50293%num) (50423%num) _ _ 42 42 E50293 H50423.
 have H50292 : field te s (50292%num) 1 [::o 42] := copy_field choices phase te s (50292%num) (50293%num) _ _ E50292 H50293 Logic.eq_refl.
 have H50290 : field te s (50290%num) 1 [::o 42] := copy_field choices phase te s (50290%num) (50292%num) _ _ E50290 H50292 Logic.eq_refl.
 have H50289 : field te s (50289%num) 22 [::o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (50289%num) (50291%num) (50290%num) _ _ _ _ E50289 H50291 H50290 Logic.eq_refl Logic.eq_refl.
 have H50305 : field te s (50305%num) 1 [::o 41] := cut_field choices phase te s (50305%num) (50423%num) _ _ 41 41 E50305 H50423.
 have H50304 : field te s (50304%num) 1 [::o 41] := copy_field choices phase te s (50304%num) (50305%num) _ _ E50304 H50305 Logic.eq_refl.
 have H50301 : field te s (50301%num) 1 [::o 41] := copy_field choices phase te s (50301%num) (50304%num) _ _ E50301 H50304 Logic.eq_refl.
 have H50303 : field te s (50303%num) 1 [::o 40] := cut_field choices phase te s (50303%num) (50423%num) _ _ 40 40 E50303 H50423.
 have H50302 : field te s (50302%num) 1 [::o 40] := copy_field choices phase te s (50302%num) (50303%num) _ _ E50302 H50303 Logic.eq_refl.
 have H50300 : field te s (50300%num) 1 [::o 40] := copy_field choices phase te s (50300%num) (50302%num) _ _ E50300 H50302 Logic.eq_refl.
 have H50288 : field te s (50288%num) 2 [::o 40;o 41] := glue choices phase te s (50288%num) (50301%num) (50300%num) _ _ _ _ E50288 H50301 H50300 Logic.eq_refl Logic.eq_refl.
 have H50287 : field te s (50287%num) 24 [::o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (50287%num) (50289%num) (50288%num) _ _ _ _ E50287 H50289 H50288 Logic.eq_refl Logic.eq_refl.
 have H50313 : field te s (50313%num) 1 [::o 39] := cut_field choices phase te s (50313%num) (50423%num) _ _ 39 39 E50313 H50423.
 have H50312 : field te s (50312%num) 1 [::o 39] := copy_field choices phase te s (50312%num) (50313%num) _ _ E50312 H50313 Logic.eq_refl.
 have H50309 : field te s (50309%num) 1 [::o 39] := copy_field choices phase te s (50309%num) (50312%num) _ _ E50309 H50312 Logic.eq_refl.
 have H50311 : field te s (50311%num) 1 [::o 38] := cut_field choices phase te s (50311%num) (50423%num) _ _ 38 38 E50311 H50423.
 have H50310 : field te s (50310%num) 1 [::o 38] := copy_field choices phase te s (50310%num) (50311%num) _ _ E50310 H50311 Logic.eq_refl.
 have H50308 : field te s (50308%num) 1 [::o 38] := copy_field choices phase te s (50308%num) (50310%num) _ _ E50308 H50310 Logic.eq_refl.
 have H50307 : field te s (50307%num) 2 [::o 38;o 39] := glue choices phase te s (50307%num) (50309%num) (50308%num) _ _ _ _ E50307 H50309 H50308 Logic.eq_refl Logic.eq_refl.
 have H50319 : field te s (50319%num) 1 [::o 37] := cut_field choices phase te s (50319%num) (50423%num) _ _ 37 37 E50319 H50423.
 have H50318 : field te s (50318%num) 1 [::o 37] := copy_field choices phase te s (50318%num) (50319%num) _ _ E50318 H50319 Logic.eq_refl.
 have H50315 : field te s (50315%num) 1 [::o 37] := copy_field choices phase te s (50315%num) (50318%num) _ _ E50315 H50318 Logic.eq_refl.
 have H50317 : field te s (50317%num) 1 [::o 36] := cut_field choices phase te s (50317%num) (50423%num) _ _ 36 36 E50317 H50423.
 have H50316 : field te s (50316%num) 1 [::o 36] := copy_field choices phase te s (50316%num) (50317%num) _ _ E50316 H50317 Logic.eq_refl.
 have H50314 : field te s (50314%num) 1 [::o 36] := copy_field choices phase te s (50314%num) (50316%num) _ _ E50314 H50316 Logic.eq_refl.
 have H50306 : field te s (50306%num) 2 [::o 36;o 37] := glue choices phase te s (50306%num) (50315%num) (50314%num) _ _ _ _ E50306 H50315 H50314 Logic.eq_refl Logic.eq_refl.
 have H50286 : field te s (50286%num) 4 [::o 36;o 37;o 38;o 39] := glue choices phase te s (50286%num) (50307%num) (50306%num) _ _ _ _ E50286 H50307 H50306 Logic.eq_refl Logic.eq_refl.
 have H50285 : field te s (50285%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (50285%num) (50287%num) (50286%num) _ _ _ _ E50285 H50287 H50286 Logic.eq_refl Logic.eq_refl.
 have H50329 : field te s (50329%num) 2 [::o 34;o 35] := cut_field choices phase te s (50329%num) (50423%num) _ _ 35 34 E50329 H50423.
 have H50328 : field te s (50328%num) 2 [::o 34;o 35] := copy_field choices phase te s (50328%num) (50329%num) _ _ E50328 H50329 Logic.eq_refl.
 have H50325 : field te s (50325%num) 2 [::o 34;o 35] := copy_field choices phase te s (50325%num) (50328%num) _ _ E50325 H50328 Logic.eq_refl.
 have H50327 : field te s (50327%num) 2 [::o 32;o 33] := cut_field choices phase te s (50327%num) (50423%num) _ _ 33 32 E50327 H50423.
 have H50326 : field te s (50326%num) 2 [::o 32;o 33] := copy_field choices phase te s (50326%num) (50327%num) _ _ E50326 H50327 Logic.eq_refl.
 have H50324 : field te s (50324%num) 2 [::o 32;o 33] := copy_field choices phase te s (50324%num) (50326%num) _ _ E50324 H50326 Logic.eq_refl.
 have H50323 : field te s (50323%num) 4 [::o 32;o 33;o 34;o 35] := glue choices phase te s (50323%num) (50325%num) (50324%num) _ _ _ _ E50323 H50325 H50324 Logic.eq_refl Logic.eq_refl.
 have H50335 : field te s (50335%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (50335%num) (50423%num) _ _ 31 25 E50335 H50423.
 have H50334 : field te s (50334%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (50334%num) (50335%num) _ _ E50334 H50335 Logic.eq_refl.
 have H50331 : field te s (50331%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (50331%num) (50334%num) _ _ E50331 H50334 Logic.eq_refl.
 have H50333 : field te s (50333%num) 1 [::o 24] := cut_field choices phase te s (50333%num) (50423%num) _ _ 24 24 E50333 H50423.
 have H50332 : field te s (50332%num) 1 [::o 24] := copy_field choices phase te s (50332%num) (50333%num) _ _ E50332 H50333 Logic.eq_refl.
 have H50330 : field te s (50330%num) 1 [::o 24] := copy_field choices phase te s (50330%num) (50332%num) _ _ E50330 H50332 Logic.eq_refl.
 have H50322 : field te s (50322%num) 8 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := glue choices phase te s (50322%num) (50331%num) (50330%num) _ _ _ _ E50322 H50331 H50330 Logic.eq_refl Logic.eq_refl.
 have H50321 : field te s (50321%num) 12 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (50321%num) (50323%num) (50322%num) _ _ _ _ E50321 H50323 H50322 Logic.eq_refl Logic.eq_refl.
 have H50343 : field te s (50343%num) 1 [::o 23] := cut_field choices phase te s (50343%num) (50423%num) _ _ 23 23 E50343 H50423.
 have H50342 : field te s (50342%num) 1 [::o 23] := copy_field choices phase te s (50342%num) (50343%num) _ _ E50342 H50343 Logic.eq_refl.
 have H50339 : field te s (50339%num) 1 [::o 23] := copy_field choices phase te s (50339%num) (50342%num) _ _ E50339 H50342 Logic.eq_refl.
 have H50341 : field te s (50341%num) 1 [::o 22] := cut_field choices phase te s (50341%num) (50423%num) _ _ 22 22 E50341 H50423.
 have H50340 : field te s (50340%num) 1 [::o 22] := copy_field choices phase te s (50340%num) (50341%num) _ _ E50340 H50341 Logic.eq_refl.
 have H50338 : field te s (50338%num) 1 [::o 22] := copy_field choices phase te s (50338%num) (50340%num) _ _ E50338 H50340 Logic.eq_refl.
 have H50337 : field te s (50337%num) 2 [::o 22;o 23] := glue choices phase te s (50337%num) (50339%num) (50338%num) _ _ _ _ E50337 H50339 H50338 Logic.eq_refl Logic.eq_refl.
 have H50349 : field te s (50349%num) 1 [::o 21] := cut_field choices phase te s (50349%num) (50423%num) _ _ 21 21 E50349 H50423.
 have H50348 : field te s (50348%num) 1 [::o 21] := copy_field choices phase te s (50348%num) (50349%num) _ _ E50348 H50349 Logic.eq_refl.
 have H50345 : field te s (50345%num) 1 [::o 21] := copy_field choices phase te s (50345%num) (50348%num) _ _ E50345 H50348 Logic.eq_refl.
 have H50347 : field te s (50347%num) 1 [::o 20] := cut_field choices phase te s (50347%num) (50423%num) _ _ 20 20 E50347 H50423.
 have H50346 : field te s (50346%num) 1 [::o 20] := copy_field choices phase te s (50346%num) (50347%num) _ _ E50346 H50347 Logic.eq_refl.
 have H50344 : field te s (50344%num) 1 [::o 20] := copy_field choices phase te s (50344%num) (50346%num) _ _ E50344 H50346 Logic.eq_refl.
 have H50336 : field te s (50336%num) 2 [::o 20;o 21] := glue choices phase te s (50336%num) (50345%num) (50344%num) _ _ _ _ E50336 H50345 H50344 Logic.eq_refl Logic.eq_refl.
 have H50320 : field te s (50320%num) 4 [::o 20;o 21;o 22;o 23] := glue choices phase te s (50320%num) (50337%num) (50336%num) _ _ _ _ E50320 H50337 H50336 Logic.eq_refl Logic.eq_refl.
 have H50284 : field te s (50284%num) 16 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (50284%num) (50321%num) (50320%num) _ _ _ _ E50284 H50321 H50320 Logic.eq_refl Logic.eq_refl.
 have H50283 : field te s (50283%num) 44 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (50283%num) (50285%num) (50284%num) _ _ _ _ E50283 H50285 H50284 Logic.eq_refl Logic.eq_refl.
 have H50361 : field te s (50361%num) 1 [::o 19] := cut_field choices phase te s (50361%num) (50423%num) _ _ 19 19 E50361 H50423.
 have H50360 : field te s (50360%num) 1 [::o 19] := copy_field choices phase te s (50360%num) (50361%num) _ _ E50360 H50361 Logic.eq_refl.
 have H50357 : field te s (50357%num) 1 [::o 19] := copy_field choices phase te s (50357%num) (50360%num) _ _ E50357 H50360 Logic.eq_refl.
 have H50359 : field te s (50359%num) 1 [::o 18] := cut_field choices phase te s (50359%num) (50423%num) _ _ 18 18 E50359 H50423.
 have H50358 : field te s (50358%num) 1 [::o 18] := copy_field choices phase te s (50358%num) (50359%num) _ _ E50358 H50359 Logic.eq_refl.
 have H50356 : field te s (50356%num) 1 [::o 18] := copy_field choices phase te s (50356%num) (50358%num) _ _ E50356 H50358 Logic.eq_refl.
 have H50355 : field te s (50355%num) 2 [::o 18;o 19] := glue choices phase te s (50355%num) (50357%num) (50356%num) _ _ _ _ E50355 H50357 H50356 Logic.eq_refl Logic.eq_refl.
 have H50368 : field te s (50368%num) 1 [::o 17] := cut_field choices phase te s (50368%num) (50423%num) _ _ 17 17 E50368 H50423.
 have H50367 : field te s (50367%num) 1 [::o 17] := copy_field choices phase te s (50367%num) (50368%num) _ _ E50367 H50368 Logic.eq_refl.
 have H50366 : field te s (50366%num) 1 [::(choose s (45354%num) (o 17) false)].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E50366 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H50367) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H50367) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (45354%num) s)); rewrite B in V; exact V. }
 have H50363 : field te s (50363%num) 1 [::(choose s (45354%num) (o 17) false)] := copy_field choices phase te s (50363%num) (50366%num) _ _ E50363 H50366 Logic.eq_refl.
 have H50365 : field te s (50365%num) 2 [::o 15;o 16] := cut_field choices phase te s (50365%num) (50423%num) _ _ 16 15 E50365 H50423.
 have H50364 : field te s (50364%num) 2 [::o 15;o 16] := copy_field choices phase te s (50364%num) (50365%num) _ _ E50364 H50365 Logic.eq_refl.
 have H50362 : field te s (50362%num) 2 [::o 15;o 16] := copy_field choices phase te s (50362%num) (50364%num) _ _ E50362 H50364 Logic.eq_refl.
 have H50354 : field te s (50354%num) 3 [::o 15;o 16;(choose s (45354%num) (o 17) false)] := glue choices phase te s (50354%num) (50363%num) (50362%num) _ _ _ _ E50354 H50363 H50362 Logic.eq_refl Logic.eq_refl.
 have H50353 : field te s (50353%num) 5 [::o 15;o 16;(choose s (45354%num) (o 17) false);o 18;o 19] := glue choices phase te s (50353%num) (50355%num) (50354%num) _ _ _ _ E50353 H50355 H50354 Logic.eq_refl Logic.eq_refl.
 have H50376 : field te s (50376%num) 2 [::o 13;o 14] := cut_field choices phase te s (50376%num) (50423%num) _ _ 14 13 E50376 H50423.
 have H50375 : field te s (50375%num) 2 [::o 13;o 14] := copy_field choices phase te s (50375%num) (50376%num) _ _ E50375 H50376 Logic.eq_refl.
 have H50372 : field te s (50372%num) 2 [::o 13;o 14] := copy_field choices phase te s (50372%num) (50375%num) _ _ E50372 H50375 Logic.eq_refl.
 have H50374 : field te s (50374%num) 2 [::o 11;o 12] := cut_field choices phase te s (50374%num) (50423%num) _ _ 12 11 E50374 H50423.
 have H50373 : field te s (50373%num) 2 [::o 11;o 12] := copy_field choices phase te s (50373%num) (50374%num) _ _ E50373 H50374 Logic.eq_refl.
 have H50371 : field te s (50371%num) 2 [::o 11;o 12] := copy_field choices phase te s (50371%num) (50373%num) _ _ E50371 H50373 Logic.eq_refl.
 have H50370 : field te s (50370%num) 4 [::o 11;o 12;o 13;o 14] := glue choices phase te s (50370%num) (50372%num) (50371%num) _ _ _ _ E50370 H50372 H50371 Logic.eq_refl Logic.eq_refl.
 have H50384 : field te s (50384%num) 2 [::o 9;o 10] := cut_field choices phase te s (50384%num) (50423%num) _ _ 10 9 E50384 H50423.
 have H50383 : field te s (50383%num) 2 [::o 9;o 10] := copy_field choices phase te s (50383%num) (50384%num) _ _ E50383 H50384 Logic.eq_refl.
 have H50378 : field te s (50378%num) 2 [::o 9;o 10] := copy_field choices phase te s (50378%num) (50383%num) _ _ E50378 H50383 Logic.eq_refl.
 have H50382 : field te s (50382%num) 1 [::o 8] := cut_field choices phase te s (50382%num) (50423%num) _ _ 8 8 E50382 H50423.
 have H50381 : field te s (50381%num) 1 [::o 8] := copy_field choices phase te s (50381%num) (50382%num) _ _ E50381 H50382 Logic.eq_refl.
 have H50380 : field te s (50380%num) 1 [::false] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E50380 Logic.eq_refl.
 have H50379 : field te s (50379%num) 1 [::(choose s (45354%num) (o 8) false)].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E50379 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H50381) (proj1 H50380) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H50381) (proj2 H50380) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (45354%num) s)); rewrite B in V; exact V. }
 have H50377 : field te s (50377%num) 1 [::(choose s (45354%num) (o 8) false)] := copy_field choices phase te s (50377%num) (50379%num) _ _ E50377 H50379 Logic.eq_refl.
 have H50369 : field te s (50369%num) 3 [::(choose s (45354%num) (o 8) false);o 9;o 10] := glue choices phase te s (50369%num) (50378%num) (50377%num) _ _ _ _ E50369 H50378 H50377 Logic.eq_refl Logic.eq_refl.
 have H50352 : field te s (50352%num) 7 [::(choose s (45354%num) (o 8) false);o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (50352%num) (50370%num) (50369%num) _ _ _ _ E50352 H50370 H50369 Logic.eq_refl Logic.eq_refl.
 have H50351 : field te s (50351%num) 12 [::(choose s (45354%num) (o 8) false);o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;(choose s (45354%num) (o 17) false);o 18;o 19] := glue choices phase te s (50351%num) (50353%num) (50352%num) _ _ _ _ E50351 H50353 H50352 Logic.eq_refl Logic.eq_refl.
 have H50394 : field te s (50394%num) 1 [::o 7] := cut_field choices phase te s (50394%num) (50423%num) _ _ 7 7 E50394 H50423.
 have H50393 : field te s (50393%num) 1 [::o 7] := copy_field choices phase te s (50393%num) (50394%num) _ _ E50393 H50394 Logic.eq_refl.
 have H50390 : field te s (50390%num) 1 [::o 7] := copy_field choices phase te s (50390%num) (50393%num) _ _ E50390 H50393 Logic.eq_refl.
 have H50392 : field te s (50392%num) 1 [::o 6] := cut_field choices phase te s (50392%num) (50423%num) _ _ 6 6 E50392 H50423.
 have H50391 : field te s (50391%num) 1 [::o 6] := copy_field choices phase te s (50391%num) (50392%num) _ _ E50391 H50392 Logic.eq_refl.
 have H50389 : field te s (50389%num) 1 [::o 6] := copy_field choices phase te s (50389%num) (50391%num) _ _ E50389 H50391 Logic.eq_refl.
 have H50388 : field te s (50388%num) 2 [::o 6;o 7] := glue choices phase te s (50388%num) (50390%num) (50389%num) _ _ _ _ E50388 H50390 H50389 Logic.eq_refl Logic.eq_refl.
 have H50401 : field te s (50401%num) 1 [::o 5] := cut_field choices phase te s (50401%num) (50423%num) _ _ 5 5 E50401 H50423.
 have H50400 : field te s (50400%num) 1 [::o 5] := copy_field choices phase te s (50400%num) (50401%num) _ _ E50400 H50401 Logic.eq_refl.
 have H50399 : field te s (50399%num) 1 [::(choose s (45354%num) (o 5) true)].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E50399 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H50400) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H50400) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (45354%num) s)); rewrite B in V; exact V. }
 have H50396 : field te s (50396%num) 1 [::(choose s (45354%num) (o 5) true)] := copy_field choices phase te s (50396%num) (50399%num) _ _ E50396 H50399 Logic.eq_refl.
 have H50398 : field te s (50398%num) 1 [::o 4] := cut_field choices phase te s (50398%num) (50423%num) _ _ 4 4 E50398 H50423.
 have H50397 : field te s (50397%num) 1 [::o 4] := copy_field choices phase te s (50397%num) (50398%num) _ _ E50397 H50398 Logic.eq_refl.
 have H50395 : field te s (50395%num) 1 [::o 4] := copy_field choices phase te s (50395%num) (50397%num) _ _ E50395 H50397 Logic.eq_refl.
 have H50387 : field te s (50387%num) 2 [::o 4;(choose s (45354%num) (o 5) true)] := glue choices phase te s (50387%num) (50396%num) (50395%num) _ _ _ _ E50387 H50396 H50395 Logic.eq_refl Logic.eq_refl.
 have H50386 : field te s (50386%num) 4 [::o 4;(choose s (45354%num) (o 5) true);o 6;o 7] := glue choices phase te s (50386%num) (50388%num) (50387%num) _ _ _ _ E50386 H50388 H50387 Logic.eq_refl Logic.eq_refl.
 have H50409 : field te s (50409%num) 1 [::o 3] := cut_field choices phase te s (50409%num) (50423%num) _ _ 3 3 E50409 H50423.
 have H50408 : field te s (50408%num) 1 [::o 3] := copy_field choices phase te s (50408%num) (50409%num) _ _ E50408 H50409 Logic.eq_refl.
 have H50405 : field te s (50405%num) 1 [::o 3] := copy_field choices phase te s (50405%num) (50408%num) _ _ E50405 H50408 Logic.eq_refl.
 have H50407 : field te s (50407%num) 1 [::o 2] := cut_field choices phase te s (50407%num) (50423%num) _ _ 2 2 E50407 H50423.
 have H50406 : field te s (50406%num) 1 [::o 2] := copy_field choices phase te s (50406%num) (50407%num) _ _ E50406 H50407 Logic.eq_refl.
 have H50404 : field te s (50404%num) 1 [::o 2] := copy_field choices phase te s (50404%num) (50406%num) _ _ E50404 H50406 Logic.eq_refl.
 have H50403 : field te s (50403%num) 2 [::o 2;o 3] := glue choices phase te s (50403%num) (50405%num) (50404%num) _ _ _ _ E50403 H50405 H50404 Logic.eq_refl Logic.eq_refl.
 have H50419 : field te s (50419%num) 1 [::o 1] := cut_field choices phase te s (50419%num) (50423%num) _ _ 1 1 E50419 H50423.
 have H50416 : field te s (50416%num) 1 [::o 1] := copy_field choices phase te s (50416%num) (50419%num) _ _ E50416 H50419 Logic.eq_refl.
 have H50424 : field te s (50424%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (50424%num) (21061%num) _ _ E50424 H21061 Logic.eq_refl.
 have H50418 : field te s (50418%num) 1 [::o 5] := cut_field choices phase te s (50418%num) (50424%num) _ _ 5 5 E50418 H50424.
 have H50417 : field te s (50417%num) 1 [::o 5] := copy_field choices phase te s (50417%num) (50418%num) _ _ E50417 H50418 Logic.eq_refl.
 have H50415 : field te s (50415%num) 1 [::o 5] := copy_field choices phase te s (50415%num) (50417%num) _ _ E50415 H50417 Logic.eq_refl.
 have H50414 : field te s (50414%num) 1 [::(choose s (45354%num) (o 1) (o 5))].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E50414 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H50416) (proj1 H50415) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H50416) (proj2 H50415) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (45354%num) s)); rewrite B in V; exact V. }
 have H50411 : field te s (50411%num) 1 [::(choose s (45354%num) (o 1) (o 5))] := copy_field choices phase te s (50411%num) (50414%num) _ _ E50411 H50414 Logic.eq_refl.
 have H50413 : field te s (50413%num) 1 [::o 0] := cut_field choices phase te s (50413%num) (50423%num) _ _ 0 0 E50413 H50423.
 have H50412 : field te s (50412%num) 1 [::o 0] := copy_field choices phase te s (50412%num) (50413%num) _ _ E50412 H50413 Logic.eq_refl.
 have H50410 : field te s (50410%num) 1 [::o 0] := copy_field choices phase te s (50410%num) (50412%num) _ _ E50410 H50412 Logic.eq_refl.
 have H50402 : field te s (50402%num) 2 [::o 0;(choose s (45354%num) (o 1) (o 5))] := glue choices phase te s (50402%num) (50411%num) (50410%num) _ _ _ _ E50402 H50411 H50410 Logic.eq_refl Logic.eq_refl.
 have H50385 : field te s (50385%num) 4 [::o 0;(choose s (45354%num) (o 1) (o 5));o 2;o 3] := glue choices phase te s (50385%num) (50403%num) (50402%num) _ _ _ _ E50385 H50403 H50402 Logic.eq_refl Logic.eq_refl.
 have H50350 : field te s (50350%num) 8 [::o 0;(choose s (45354%num) (o 1) (o 5));o 2;o 3;o 4;(choose s (45354%num) (o 5) true);o 6;o 7] := glue choices phase te s (50350%num) (50386%num) (50385%num) _ _ _ _ E50350 H50386 H50385 Logic.eq_refl Logic.eq_refl.
 have H50282 : field te s (50282%num) 20 [::o 0;(choose s (45354%num) (o 1) (o 5));o 2;o 3;o 4;(choose s (45354%num) (o 5) true);o 6;o 7;(choose s (45354%num) (o 8) false);o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;(choose s (45354%num) (o 17) false);o 18;o 19] := glue choices phase te s (50282%num) (50351%num) (50350%num) _ _ _ _ E50282 H50351 H50350 Logic.eq_refl Logic.eq_refl.
 have H45356 : field te s (45356%num) 64 [::o 0;(choose s (45354%num) (o 1) (o 5));o 2;o 3;o 4;(choose s (45354%num) (o 5) true);o 6;o 7;(choose s (45354%num) (o 8) false);o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;(choose s (45354%num) (o 17) false);o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (45356%num) (50283%num) (50282%num) _ _ _ _ E45356 H50283 H50282 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H45356).
Qed.
Definition nodes45130 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_59530;
 lo_module_0_stmt_59563;
 lo_module_0_stmt_59650;
 lo_module_0_stmt_59651;
 lo_module_0_stmt_59562;
 lo_module_0_stmt_59652;
 lo_module_0_stmt_59653;
 lo_module_0_stmt_59654;
 lo_module_0_stmt_59561;
 lo_module_0_stmt_59655;
 lo_module_0_stmt_59656;
 lo_module_0_stmt_59657;
 lo_module_0_stmt_59560;
 lo_module_0_stmt_59645;
 lo_module_0_stmt_59646;
 lo_module_0_stmt_59559;
 lo_module_0_stmt_59647;
 lo_module_0_stmt_59648;
 lo_module_0_stmt_59649;
 lo_module_0_stmt_59658;
 lo_module_0_stmt_59558;
 lo_module_0_stmt_59639;
 lo_module_0_stmt_59640;
 lo_module_0_stmt_59557;
 lo_module_0_stmt_59641;
 lo_module_0_stmt_59642;
 lo_module_0_stmt_59643;
 lo_module_0_stmt_59556;
 lo_module_0_stmt_59634;
 lo_module_0_stmt_59635;
 lo_module_0_stmt_59555;
 lo_module_0_stmt_59636;
 lo_module_0_stmt_59637;
 lo_module_0_stmt_59638;
 lo_module_0_stmt_59644;
 lo_module_0_stmt_59659;
 lo_module_0_stmt_59554;
 lo_module_0_stmt_59627;
 lo_module_0_stmt_59628;
 lo_module_0_stmt_59553;
 lo_module_0_stmt_59629;
 lo_module_0_stmt_59630;
 lo_module_0_stmt_59631;
 lo_module_0_stmt_59552;
 lo_module_0_stmt_59622;
 lo_module_0_stmt_59623;
 lo_module_0_stmt_59551;
 lo_module_0_stmt_59624;
 lo_module_0_stmt_59625;
 lo_module_0_stmt_59626;
 lo_module_0_stmt_59632;
 lo_module_0_stmt_59550;
 lo_module_0_stmt_59616;
 lo_module_0_stmt_59617;
 lo_module_0_stmt_59549;
 lo_module_0_stmt_59618;
 lo_module_0_stmt_59619;
 lo_module_0_stmt_59620;
 lo_module_0_stmt_59548;
 lo_module_0_stmt_59611;
 lo_module_0_stmt_59612;
 lo_module_0_stmt_59547;
 lo_module_0_stmt_59613;
 lo_module_0_stmt_59614;
 lo_module_0_stmt_59615;
 lo_module_0_stmt_59621;
 lo_module_0_stmt_59633;
 lo_module_0_stmt_59660;
 lo_module_0_stmt_59546;
 lo_module_0_stmt_59603;
 lo_module_0_stmt_59604;
 lo_module_0_stmt_59545;
 lo_module_0_stmt_59605;
 lo_module_0_stmt_59606;
 lo_module_0_stmt_59607;
 lo_module_0_stmt_59544;
 lo_module_0_stmt_59598;
 lo_module_0_stmt_59599;
 lo_module_0_stmt_59543;
 lo_module_0_stmt_59600;
 lo_module_0_stmt_59601;
 lo_module_0_stmt_59602;
 lo_module_0_stmt_59608;
 lo_module_0_stmt_59542;
 lo_module_0_stmt_59593;
 lo_module_0_stmt_59594;
 lo_module_0_stmt_59564;
 lo_module_0_stmt_59595;
 lo_module_0_stmt_59596;
 lo_module_0_stmt_59540;
 lo_module_0_stmt_59588;
 lo_module_0_stmt_59589;
 lo_module_0_stmt_59539;
 lo_module_0_stmt_59590;
 lo_module_0_stmt_59591;
 lo_module_0_stmt_59592;
 lo_module_0_stmt_59597;
 lo_module_0_stmt_59609;
 lo_module_0_stmt_59582;
 lo_module_0_stmt_59537;
 lo_module_0_stmt_59583;
 lo_module_0_stmt_59584;
 lo_module_0_stmt_59585;
 lo_module_0_stmt_59536;
 lo_module_0_stmt_59577;
 lo_module_0_stmt_59578;
 lo_module_0_stmt_59535;
 lo_module_0_stmt_59579;
 lo_module_0_stmt_59580;
 lo_module_0_stmt_59581;
 lo_module_0_stmt_59586;
 lo_module_0_stmt_59496;
 lo_module_0_stmt_59504;
 lo_module_0_stmt_59570;
 lo_module_0_stmt_59571;
 lo_module_0_stmt_59572;
 lo_module_0_stmt_59533;
 lo_module_0_stmt_59573;
 lo_module_0_stmt_59574;
 lo_module_0_stmt_59575;
 lo_module_0_stmt_59532;
 lo_module_0_stmt_59565;
 lo_module_0_stmt_59566;
 lo_module_0_stmt_59531;
 lo_module_0_stmt_59567;
 lo_module_0_stmt_59568;
 lo_module_0_stmt_59569;
 lo_module_0_stmt_59576;
 lo_module_0_stmt_59587;
 lo_module_0_stmt_59610;
 lo_module_0_stmt_59661].
Lemma eval45130 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes45130 ->
 (Store.acc (45130%num) s) = mret (Store.acc (21061%num) s).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E45338 E].
 destruct E as [E45227 E].
 destruct E as [E45226 E].
 destruct E as [E45223 E].
 destruct E as [E45225 E].
 destruct E as [E45224 E].
 destruct E as [E45222 E].
 destruct E as [E45219 E].
 destruct E as [E45221 E].
 destruct E as [E45220 E].
 destruct E as [E45218 E].
 destruct E as [E45217 E].
 destruct E as [E45233 E].
 destruct E as [E45232 E].
 destruct E as [E45229 E].
 destruct E as [E45231 E].
 destruct E as [E45230 E].
 destruct E as [E45228 E].
 destruct E as [E45216 E].
 destruct E as [E45215 E].
 destruct E as [E45241 E].
 destruct E as [E45240 E].
 destruct E as [E45237 E].
 destruct E as [E45239 E].
 destruct E as [E45238 E].
 destruct E as [E45236 E].
 destruct E as [E45235 E].
 destruct E as [E45247 E].
 destruct E as [E45246 E].
 destruct E as [E45243 E].
 destruct E as [E45245 E].
 destruct E as [E45244 E].
 destruct E as [E45242 E].
 destruct E as [E45234 E].
 destruct E as [E45214 E].
 destruct E as [E45213 E].
 destruct E as [E45257 E].
 destruct E as [E45256 E].
 destruct E as [E45253 E].
 destruct E as [E45255 E].
 destruct E as [E45254 E].
 destruct E as [E45252 E].
 destruct E as [E45251 E].
 destruct E as [E45263 E].
 destruct E as [E45262 E].
 destruct E as [E45259 E].
 destruct E as [E45261 E].
 destruct E as [E45260 E].
 destruct E as [E45258 E].
 destruct E as [E45250 E].
 destruct E as [E45249 E].
 destruct E as [E45271 E].
 destruct E as [E45270 E].
 destruct E as [E45267 E].
 destruct E as [E45269 E].
 destruct E as [E45268 E].
 destruct E as [E45266 E].
 destruct E as [E45265 E].
 destruct E as [E45277 E].
 destruct E as [E45276 E].
 destruct E as [E45273 E].
 destruct E as [E45275 E].
 destruct E as [E45274 E].
 destruct E as [E45272 E].
 destruct E as [E45264 E].
 destruct E as [E45248 E].
 destruct E as [E45212 E].
 destruct E as [E45211 E].
 destruct E as [E45289 E].
 destruct E as [E45288 E].
 destruct E as [E45285 E].
 destruct E as [E45287 E].
 destruct E as [E45286 E].
 destruct E as [E45284 E].
 destruct E as [E45283 E].
 destruct E as [E45295 E].
 destruct E as [E45294 E].
 destruct E as [E45291 E].
 destruct E as [E45293 E].
 destruct E as [E45292 E].
 destruct E as [E45290 E].
 destruct E as [E45282 E].
 destruct E as [E45281 E].
 destruct E as [E45302 E].
 destruct E as [E45301 E].
 destruct E as [E45299 E].
 destruct E as [E45300 E].
 destruct E as [E45298 E].
 destruct E as [E45297 E].
 destruct E as [E45308 E].
 destruct E as [E45307 E].
 destruct E as [E45304 E].
 destruct E as [E45306 E].
 destruct E as [E45305 E].
 destruct E as [E45303 E].
 destruct E as [E45296 E].
 destruct E as [E45280 E].
 destruct E as [E45279 E].
 destruct E as [E45314 E].
 destruct E as [E45316 E].
 destruct E as [E45315 E].
 destruct E as [E45313 E].
 destruct E as [E45312 E].
 destruct E as [E45322 E].
 destruct E as [E45321 E].
 destruct E as [E45318 E].
 destruct E as [E45320 E].
 destruct E as [E45319 E].
 destruct E as [E45317 E].
 destruct E as [E45311 E].
 destruct E as [E45310 E].
 destruct E as [E45339 E].
 destruct E as [E45331 E].
 destruct E as [E45330 E].
 destruct E as [E45329 E].
 destruct E as [E45326 E].
 destruct E as [E45328 E].
 destruct E as [E45327 E].
 destruct E as [E45325 E].
 destruct E as [E45324 E].
 destruct E as [E45337 E].
 destruct E as [E45336 E].
 destruct E as [E45333 E].
 destruct E as [E45335 E].
 destruct E as [E45334 E].
 destruct E as [E45332 E].
 destruct E as [E45323 E].
 destruct E as [E45309 E].
 destruct E as [E45278 E].
 destruct E as [E45210 E].
 destruct E as [E45130 E].
 have H21061 := input te s (21061%num) 64 T21061 W21061.
 pose o := nth false (Store.acc (21061%num) s).
 have H45338 : field te s (45338%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (45338%num) (21061%num) _ _ E45338 H21061 Logic.eq_refl.
 have H45227 : field te s (45227%num) 1 [::o 63] := cut_field choices phase te s (45227%num) (45338%num) _ _ 63 63 E45227 H45338.
 have H45226 : field te s (45226%num) 1 [::o 63] := copy_field choices phase te s (45226%num) (45227%num) _ _ E45226 H45227 Logic.eq_refl.
 have H45223 : field te s (45223%num) 1 [::o 63] := copy_field choices phase te s (45223%num) (45226%num) _ _ E45223 H45226 Logic.eq_refl.
 have H45225 : field te s (45225%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (45225%num) (45338%num) _ _ 62 43 E45225 H45338.
 have H45224 : field te s (45224%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (45224%num) (45225%num) _ _ E45224 H45225 Logic.eq_refl.
 have H45222 : field te s (45222%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (45222%num) (45224%num) _ _ E45222 H45224 Logic.eq_refl.
 have H45219 : field te s (45219%num) 21 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (45219%num) (45223%num) (45222%num) _ _ _ _ E45219 H45223 H45222 Logic.eq_refl Logic.eq_refl.
 have H45221 : field te s (45221%num) 1 [::o 42] := cut_field choices phase te s (45221%num) (45338%num) _ _ 42 42 E45221 H45338.
 have H45220 : field te s (45220%num) 1 [::o 42] := copy_field choices phase te s (45220%num) (45221%num) _ _ E45220 H45221 Logic.eq_refl.
 have H45218 : field te s (45218%num) 1 [::o 42] := copy_field choices phase te s (45218%num) (45220%num) _ _ E45218 H45220 Logic.eq_refl.
 have H45217 : field te s (45217%num) 22 [::o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (45217%num) (45219%num) (45218%num) _ _ _ _ E45217 H45219 H45218 Logic.eq_refl Logic.eq_refl.
 have H45233 : field te s (45233%num) 1 [::o 41] := cut_field choices phase te s (45233%num) (45338%num) _ _ 41 41 E45233 H45338.
 have H45232 : field te s (45232%num) 1 [::o 41] := copy_field choices phase te s (45232%num) (45233%num) _ _ E45232 H45233 Logic.eq_refl.
 have H45229 : field te s (45229%num) 1 [::o 41] := copy_field choices phase te s (45229%num) (45232%num) _ _ E45229 H45232 Logic.eq_refl.
 have H45231 : field te s (45231%num) 1 [::o 40] := cut_field choices phase te s (45231%num) (45338%num) _ _ 40 40 E45231 H45338.
 have H45230 : field te s (45230%num) 1 [::o 40] := copy_field choices phase te s (45230%num) (45231%num) _ _ E45230 H45231 Logic.eq_refl.
 have H45228 : field te s (45228%num) 1 [::o 40] := copy_field choices phase te s (45228%num) (45230%num) _ _ E45228 H45230 Logic.eq_refl.
 have H45216 : field te s (45216%num) 2 [::o 40;o 41] := glue choices phase te s (45216%num) (45229%num) (45228%num) _ _ _ _ E45216 H45229 H45228 Logic.eq_refl Logic.eq_refl.
 have H45215 : field te s (45215%num) 24 [::o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (45215%num) (45217%num) (45216%num) _ _ _ _ E45215 H45217 H45216 Logic.eq_refl Logic.eq_refl.
 have H45241 : field te s (45241%num) 1 [::o 39] := cut_field choices phase te s (45241%num) (45338%num) _ _ 39 39 E45241 H45338.
 have H45240 : field te s (45240%num) 1 [::o 39] := copy_field choices phase te s (45240%num) (45241%num) _ _ E45240 H45241 Logic.eq_refl.
 have H45237 : field te s (45237%num) 1 [::o 39] := copy_field choices phase te s (45237%num) (45240%num) _ _ E45237 H45240 Logic.eq_refl.
 have H45239 : field te s (45239%num) 1 [::o 38] := cut_field choices phase te s (45239%num) (45338%num) _ _ 38 38 E45239 H45338.
 have H45238 : field te s (45238%num) 1 [::o 38] := copy_field choices phase te s (45238%num) (45239%num) _ _ E45238 H45239 Logic.eq_refl.
 have H45236 : field te s (45236%num) 1 [::o 38] := copy_field choices phase te s (45236%num) (45238%num) _ _ E45236 H45238 Logic.eq_refl.
 have H45235 : field te s (45235%num) 2 [::o 38;o 39] := glue choices phase te s (45235%num) (45237%num) (45236%num) _ _ _ _ E45235 H45237 H45236 Logic.eq_refl Logic.eq_refl.
 have H45247 : field te s (45247%num) 1 [::o 37] := cut_field choices phase te s (45247%num) (45338%num) _ _ 37 37 E45247 H45338.
 have H45246 : field te s (45246%num) 1 [::o 37] := copy_field choices phase te s (45246%num) (45247%num) _ _ E45246 H45247 Logic.eq_refl.
 have H45243 : field te s (45243%num) 1 [::o 37] := copy_field choices phase te s (45243%num) (45246%num) _ _ E45243 H45246 Logic.eq_refl.
 have H45245 : field te s (45245%num) 1 [::o 36] := cut_field choices phase te s (45245%num) (45338%num) _ _ 36 36 E45245 H45338.
 have H45244 : field te s (45244%num) 1 [::o 36] := copy_field choices phase te s (45244%num) (45245%num) _ _ E45244 H45245 Logic.eq_refl.
 have H45242 : field te s (45242%num) 1 [::o 36] := copy_field choices phase te s (45242%num) (45244%num) _ _ E45242 H45244 Logic.eq_refl.
 have H45234 : field te s (45234%num) 2 [::o 36;o 37] := glue choices phase te s (45234%num) (45243%num) (45242%num) _ _ _ _ E45234 H45243 H45242 Logic.eq_refl Logic.eq_refl.
 have H45214 : field te s (45214%num) 4 [::o 36;o 37;o 38;o 39] := glue choices phase te s (45214%num) (45235%num) (45234%num) _ _ _ _ E45214 H45235 H45234 Logic.eq_refl Logic.eq_refl.
 have H45213 : field te s (45213%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (45213%num) (45215%num) (45214%num) _ _ _ _ E45213 H45215 H45214 Logic.eq_refl Logic.eq_refl.
 have H45257 : field te s (45257%num) 2 [::o 34;o 35] := cut_field choices phase te s (45257%num) (45338%num) _ _ 35 34 E45257 H45338.
 have H45256 : field te s (45256%num) 2 [::o 34;o 35] := copy_field choices phase te s (45256%num) (45257%num) _ _ E45256 H45257 Logic.eq_refl.
 have H45253 : field te s (45253%num) 2 [::o 34;o 35] := copy_field choices phase te s (45253%num) (45256%num) _ _ E45253 H45256 Logic.eq_refl.
 have H45255 : field te s (45255%num) 2 [::o 32;o 33] := cut_field choices phase te s (45255%num) (45338%num) _ _ 33 32 E45255 H45338.
 have H45254 : field te s (45254%num) 2 [::o 32;o 33] := copy_field choices phase te s (45254%num) (45255%num) _ _ E45254 H45255 Logic.eq_refl.
 have H45252 : field te s (45252%num) 2 [::o 32;o 33] := copy_field choices phase te s (45252%num) (45254%num) _ _ E45252 H45254 Logic.eq_refl.
 have H45251 : field te s (45251%num) 4 [::o 32;o 33;o 34;o 35] := glue choices phase te s (45251%num) (45253%num) (45252%num) _ _ _ _ E45251 H45253 H45252 Logic.eq_refl Logic.eq_refl.
 have H45263 : field te s (45263%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (45263%num) (45338%num) _ _ 31 25 E45263 H45338.
 have H45262 : field te s (45262%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (45262%num) (45263%num) _ _ E45262 H45263 Logic.eq_refl.
 have H45259 : field te s (45259%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (45259%num) (45262%num) _ _ E45259 H45262 Logic.eq_refl.
 have H45261 : field te s (45261%num) 1 [::o 24] := cut_field choices phase te s (45261%num) (45338%num) _ _ 24 24 E45261 H45338.
 have H45260 : field te s (45260%num) 1 [::o 24] := copy_field choices phase te s (45260%num) (45261%num) _ _ E45260 H45261 Logic.eq_refl.
 have H45258 : field te s (45258%num) 1 [::o 24] := copy_field choices phase te s (45258%num) (45260%num) _ _ E45258 H45260 Logic.eq_refl.
 have H45250 : field te s (45250%num) 8 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := glue choices phase te s (45250%num) (45259%num) (45258%num) _ _ _ _ E45250 H45259 H45258 Logic.eq_refl Logic.eq_refl.
 have H45249 : field te s (45249%num) 12 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (45249%num) (45251%num) (45250%num) _ _ _ _ E45249 H45251 H45250 Logic.eq_refl Logic.eq_refl.
 have H45271 : field te s (45271%num) 1 [::o 23] := cut_field choices phase te s (45271%num) (45338%num) _ _ 23 23 E45271 H45338.
 have H45270 : field te s (45270%num) 1 [::o 23] := copy_field choices phase te s (45270%num) (45271%num) _ _ E45270 H45271 Logic.eq_refl.
 have H45267 : field te s (45267%num) 1 [::o 23] := copy_field choices phase te s (45267%num) (45270%num) _ _ E45267 H45270 Logic.eq_refl.
 have H45269 : field te s (45269%num) 1 [::o 22] := cut_field choices phase te s (45269%num) (45338%num) _ _ 22 22 E45269 H45338.
 have H45268 : field te s (45268%num) 1 [::o 22] := copy_field choices phase te s (45268%num) (45269%num) _ _ E45268 H45269 Logic.eq_refl.
 have H45266 : field te s (45266%num) 1 [::o 22] := copy_field choices phase te s (45266%num) (45268%num) _ _ E45266 H45268 Logic.eq_refl.
 have H45265 : field te s (45265%num) 2 [::o 22;o 23] := glue choices phase te s (45265%num) (45267%num) (45266%num) _ _ _ _ E45265 H45267 H45266 Logic.eq_refl Logic.eq_refl.
 have H45277 : field te s (45277%num) 1 [::o 21] := cut_field choices phase te s (45277%num) (45338%num) _ _ 21 21 E45277 H45338.
 have H45276 : field te s (45276%num) 1 [::o 21] := copy_field choices phase te s (45276%num) (45277%num) _ _ E45276 H45277 Logic.eq_refl.
 have H45273 : field te s (45273%num) 1 [::o 21] := copy_field choices phase te s (45273%num) (45276%num) _ _ E45273 H45276 Logic.eq_refl.
 have H45275 : field te s (45275%num) 1 [::o 20] := cut_field choices phase te s (45275%num) (45338%num) _ _ 20 20 E45275 H45338.
 have H45274 : field te s (45274%num) 1 [::o 20] := copy_field choices phase te s (45274%num) (45275%num) _ _ E45274 H45275 Logic.eq_refl.
 have H45272 : field te s (45272%num) 1 [::o 20] := copy_field choices phase te s (45272%num) (45274%num) _ _ E45272 H45274 Logic.eq_refl.
 have H45264 : field te s (45264%num) 2 [::o 20;o 21] := glue choices phase te s (45264%num) (45273%num) (45272%num) _ _ _ _ E45264 H45273 H45272 Logic.eq_refl Logic.eq_refl.
 have H45248 : field te s (45248%num) 4 [::o 20;o 21;o 22;o 23] := glue choices phase te s (45248%num) (45265%num) (45264%num) _ _ _ _ E45248 H45265 H45264 Logic.eq_refl Logic.eq_refl.
 have H45212 : field te s (45212%num) 16 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (45212%num) (45249%num) (45248%num) _ _ _ _ E45212 H45249 H45248 Logic.eq_refl Logic.eq_refl.
 have H45211 : field te s (45211%num) 44 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (45211%num) (45213%num) (45212%num) _ _ _ _ E45211 H45213 H45212 Logic.eq_refl Logic.eq_refl.
 have H45289 : field te s (45289%num) 1 [::o 19] := cut_field choices phase te s (45289%num) (45338%num) _ _ 19 19 E45289 H45338.
 have H45288 : field te s (45288%num) 1 [::o 19] := copy_field choices phase te s (45288%num) (45289%num) _ _ E45288 H45289 Logic.eq_refl.
 have H45285 : field te s (45285%num) 1 [::o 19] := copy_field choices phase te s (45285%num) (45288%num) _ _ E45285 H45288 Logic.eq_refl.
 have H45287 : field te s (45287%num) 1 [::o 18] := cut_field choices phase te s (45287%num) (45338%num) _ _ 18 18 E45287 H45338.
 have H45286 : field te s (45286%num) 1 [::o 18] := copy_field choices phase te s (45286%num) (45287%num) _ _ E45286 H45287 Logic.eq_refl.
 have H45284 : field te s (45284%num) 1 [::o 18] := copy_field choices phase te s (45284%num) (45286%num) _ _ E45284 H45286 Logic.eq_refl.
 have H45283 : field te s (45283%num) 2 [::o 18;o 19] := glue choices phase te s (45283%num) (45285%num) (45284%num) _ _ _ _ E45283 H45285 H45284 Logic.eq_refl Logic.eq_refl.
 have H45295 : field te s (45295%num) 1 [::o 17] := cut_field choices phase te s (45295%num) (45338%num) _ _ 17 17 E45295 H45338.
 have H45294 : field te s (45294%num) 1 [::o 17] := copy_field choices phase te s (45294%num) (45295%num) _ _ E45294 H45295 Logic.eq_refl.
 have H45291 : field te s (45291%num) 1 [::o 17] := copy_field choices phase te s (45291%num) (45294%num) _ _ E45291 H45294 Logic.eq_refl.
 have H45293 : field te s (45293%num) 2 [::o 15;o 16] := cut_field choices phase te s (45293%num) (45338%num) _ _ 16 15 E45293 H45338.
 have H45292 : field te s (45292%num) 2 [::o 15;o 16] := copy_field choices phase te s (45292%num) (45293%num) _ _ E45292 H45293 Logic.eq_refl.
 have H45290 : field te s (45290%num) 2 [::o 15;o 16] := copy_field choices phase te s (45290%num) (45292%num) _ _ E45290 H45292 Logic.eq_refl.
 have H45282 : field te s (45282%num) 3 [::o 15;o 16;o 17] := glue choices phase te s (45282%num) (45291%num) (45290%num) _ _ _ _ E45282 H45291 H45290 Logic.eq_refl Logic.eq_refl.
 have H45281 : field te s (45281%num) 5 [::o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (45281%num) (45283%num) (45282%num) _ _ _ _ E45281 H45283 H45282 Logic.eq_refl Logic.eq_refl.
 have H45302 : field te s (45302%num) 2 [::o 13;o 14] := cut_field choices phase te s (45302%num) (45338%num) _ _ 14 13 E45302 H45338.
 have H45301 : field te s (45301%num) 2 [::o 13;o 14] := copy_field choices phase te s (45301%num) (45302%num) _ _ E45301 H45302 Logic.eq_refl.
 have H45299 : field te s (45299%num) 2 [::o 13;o 14] := copy_field choices phase te s (45299%num) (45301%num) _ _ E45299 H45301 Logic.eq_refl.
 have H45300 : field te s (45300%num) 1 [::false] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E45300 Logic.eq_refl.
 have H45298 : field te s (45298%num) 2 [::false;false].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E45298 Logic.eq_refl.
   unfold LoCircuit.LoCircuit.value in V. simpl in V. cbn [LoFirrtl.type_of_fexpr] in T.
   rewrite (proj1 H45300) in T,V. rewrite (proj2 H45300) in V. exact (conj T V). }
 have H45297 : field te s (45297%num) 4 [::false;false;o 13;o 14] := glue choices phase te s (45297%num) (45299%num) (45298%num) _ _ _ _ E45297 H45299 H45298 Logic.eq_refl Logic.eq_refl.
 have H45308 : field te s (45308%num) 2 [::o 9;o 10] := cut_field choices phase te s (45308%num) (45338%num) _ _ 10 9 E45308 H45338.
 have H45307 : field te s (45307%num) 2 [::o 9;o 10] := copy_field choices phase te s (45307%num) (45308%num) _ _ E45307 H45308 Logic.eq_refl.
 have H45304 : field te s (45304%num) 2 [::o 9;o 10] := copy_field choices phase te s (45304%num) (45307%num) _ _ E45304 H45307 Logic.eq_refl.
 have H45306 : field te s (45306%num) 1 [::o 8] := cut_field choices phase te s (45306%num) (45338%num) _ _ 8 8 E45306 H45338.
 have H45305 : field te s (45305%num) 1 [::o 8] := copy_field choices phase te s (45305%num) (45306%num) _ _ E45305 H45306 Logic.eq_refl.
 have H45303 : field te s (45303%num) 1 [::o 8] := copy_field choices phase te s (45303%num) (45305%num) _ _ E45303 H45305 Logic.eq_refl.
 have H45296 : field te s (45296%num) 3 [::o 8;o 9;o 10] := glue choices phase te s (45296%num) (45304%num) (45303%num) _ _ _ _ E45296 H45304 H45303 Logic.eq_refl Logic.eq_refl.
 have H45280 : field te s (45280%num) 7 [::o 8;o 9;o 10;false;false;o 13;o 14] := glue choices phase te s (45280%num) (45297%num) (45296%num) _ _ _ _ E45280 H45297 H45296 Logic.eq_refl Logic.eq_refl.
 have H45279 : field te s (45279%num) 12 [::o 8;o 9;o 10;false;false;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (45279%num) (45281%num) (45280%num) _ _ _ _ E45279 H45281 H45280 Logic.eq_refl Logic.eq_refl.
 have H45314 : field te s (45314%num) 1 [::true] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E45314 Logic.eq_refl.
 have H45316 : field te s (45316%num) 1 [::o 6] := cut_field choices phase te s (45316%num) (45338%num) _ _ 6 6 E45316 H45338.
 have H45315 : field te s (45315%num) 1 [::o 6] := copy_field choices phase te s (45315%num) (45316%num) _ _ E45315 H45316 Logic.eq_refl.
 have H45313 : field te s (45313%num) 1 [::o 6] := copy_field choices phase te s (45313%num) (45315%num) _ _ E45313 H45315 Logic.eq_refl.
 have H45312 : field te s (45312%num) 2 [::o 6;true] := glue choices phase te s (45312%num) (45314%num) (45313%num) _ _ _ _ E45312 H45314 H45313 Logic.eq_refl Logic.eq_refl.
 have H45322 : field te s (45322%num) 1 [::o 5] := cut_field choices phase te s (45322%num) (45338%num) _ _ 5 5 E45322 H45338.
 have H45321 : field te s (45321%num) 1 [::o 5] := copy_field choices phase te s (45321%num) (45322%num) _ _ E45321 H45322 Logic.eq_refl.
 have H45318 : field te s (45318%num) 1 [::o 5] := copy_field choices phase te s (45318%num) (45321%num) _ _ E45318 H45321 Logic.eq_refl.
 have H45320 : field te s (45320%num) 1 [::o 4] := cut_field choices phase te s (45320%num) (45338%num) _ _ 4 4 E45320 H45338.
 have H45319 : field te s (45319%num) 1 [::o 4] := copy_field choices phase te s (45319%num) (45320%num) _ _ E45319 H45320 Logic.eq_refl.
 have H45317 : field te s (45317%num) 1 [::o 4] := copy_field choices phase te s (45317%num) (45319%num) _ _ E45317 H45319 Logic.eq_refl.
 have H45311 : field te s (45311%num) 2 [::o 4;o 5] := glue choices phase te s (45311%num) (45318%num) (45317%num) _ _ _ _ E45311 H45318 H45317 Logic.eq_refl Logic.eq_refl.
 have H45310 : field te s (45310%num) 4 [::o 4;o 5;o 6;true] := glue choices phase te s (45310%num) (45312%num) (45311%num) _ _ _ _ E45310 H45312 H45311 Logic.eq_refl Logic.eq_refl.
 have H45339 : field te s (45339%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (45339%num) (21061%num) _ _ E45339 H21061 Logic.eq_refl.
 have H45331 : field te s (45331%num) 1 [::o 7] := cut_field choices phase te s (45331%num) (45339%num) _ _ 7 7 E45331 H45339.
 have H45330 : field te s (45330%num) 1 [::o 7] := copy_field choices phase te s (45330%num) (45331%num) _ _ E45330 H45331 Logic.eq_refl.
 have H45329 : field te s (45329%num) 1 [::o 7] := copy_field choices phase te s (45329%num) (45330%num) _ _ E45329 H45330 Logic.eq_refl.
 have H45326 : field te s (45326%num) 1 [::o 7] := copy_field choices phase te s (45326%num) (45329%num) _ _ E45326 H45329 Logic.eq_refl.
 have H45328 : field te s (45328%num) 1 [::o 2] := cut_field choices phase te s (45328%num) (45338%num) _ _ 2 2 E45328 H45338.
 have H45327 : field te s (45327%num) 1 [::o 2] := copy_field choices phase te s (45327%num) (45328%num) _ _ E45327 H45328 Logic.eq_refl.
 have H45325 : field te s (45325%num) 1 [::o 2] := copy_field choices phase te s (45325%num) (45327%num) _ _ E45325 H45327 Logic.eq_refl.
 have H45324 : field te s (45324%num) 2 [::o 2;o 7] := glue choices phase te s (45324%num) (45326%num) (45325%num) _ _ _ _ E45324 H45326 H45325 Logic.eq_refl Logic.eq_refl.
 have H45337 : field te s (45337%num) 1 [::o 1] := cut_field choices phase te s (45337%num) (45338%num) _ _ 1 1 E45337 H45338.
 have H45336 : field te s (45336%num) 1 [::o 1] := copy_field choices phase te s (45336%num) (45337%num) _ _ E45336 H45337 Logic.eq_refl.
 have H45333 : field te s (45333%num) 1 [::o 1] := copy_field choices phase te s (45333%num) (45336%num) _ _ E45333 H45336 Logic.eq_refl.
 have H45335 : field te s (45335%num) 1 [::o 0] := cut_field choices phase te s (45335%num) (45338%num) _ _ 0 0 E45335 H45338.
 have H45334 : field te s (45334%num) 1 [::o 0] := copy_field choices phase te s (45334%num) (45335%num) _ _ E45334 H45335 Logic.eq_refl.
 have H45332 : field te s (45332%num) 1 [::o 0] := copy_field choices phase te s (45332%num) (45334%num) _ _ E45332 H45334 Logic.eq_refl.
 have H45323 : field te s (45323%num) 2 [::o 0;o 1] := glue choices phase te s (45323%num) (45333%num) (45332%num) _ _ _ _ E45323 H45333 H45332 Logic.eq_refl Logic.eq_refl.
 have H45309 : field te s (45309%num) 4 [::o 0;o 1;o 2;o 7] := glue choices phase te s (45309%num) (45324%num) (45323%num) _ _ _ _ E45309 H45324 H45323 Logic.eq_refl Logic.eq_refl.
 have H45278 : field te s (45278%num) 8 [::o 0;o 1;o 2;o 7;o 4;o 5;o 6;true] := glue choices phase te s (45278%num) (45310%num) (45309%num) _ _ _ _ E45278 H45310 H45309 Logic.eq_refl Logic.eq_refl.
 have H45210 : field te s (45210%num) 20 [::o 0;o 1;o 2;o 7;o 4;o 5;o 6;true;o 8;o 9;o 10;false;false;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (45210%num) (45279%num) (45278%num) _ _ _ _ E45210 H45279 H45278 Logic.eq_refl Logic.eq_refl.
 have H45130 : field te s (45130%num) 64 [::o 0;o 1;o 2;o 7;o 4;o 5;o 6;true;o 8;o 9;o 10;false;false;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (45130%num) (45211%num) (45210%num) _ _ _ _ E45130 H45211 H45210 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H45130).
Qed.
Print Assumptions eval45130.
End CSRPortStatusUpdates.
