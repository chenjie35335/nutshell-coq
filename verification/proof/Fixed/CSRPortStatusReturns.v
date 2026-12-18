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
Module CSRPortStatusReturns.
Definition nodes77882 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_21365;
 lo_module_0_stmt_21389;
 lo_module_0_stmt_21477;
 lo_module_0_stmt_21478;
 lo_module_0_stmt_21388;
 lo_module_0_stmt_21479;
 lo_module_0_stmt_21480;
 lo_module_0_stmt_21481;
 lo_module_0_stmt_21387;
 lo_module_0_stmt_21482;
 lo_module_0_stmt_21483;
 lo_module_0_stmt_21484;
 lo_module_0_stmt_21386;
 lo_module_0_stmt_21469;
 lo_module_0_stmt_21470;
 lo_module_0_stmt_21385;
 lo_module_0_stmt_21471;
 lo_module_0_stmt_21472;
 lo_module_0_stmt_21473;
 lo_module_0_stmt_21384;
 lo_module_0_stmt_21474;
 lo_module_0_stmt_21475;
 lo_module_0_stmt_21476;
 lo_module_0_stmt_21485;
 lo_module_0_stmt_21383;
 lo_module_0_stmt_21460;
 lo_module_0_stmt_21461;
 lo_module_0_stmt_21382;
 lo_module_0_stmt_21462;
 lo_module_0_stmt_21463;
 lo_module_0_stmt_21464;
 lo_module_0_stmt_21381;
 lo_module_0_stmt_21465;
 lo_module_0_stmt_21466;
 lo_module_0_stmt_21467;
 lo_module_0_stmt_21380;
 lo_module_0_stmt_21452;
 lo_module_0_stmt_21453;
 lo_module_0_stmt_21379;
 lo_module_0_stmt_21454;
 lo_module_0_stmt_21455;
 lo_module_0_stmt_21456;
 lo_module_0_stmt_21378;
 lo_module_0_stmt_21457;
 lo_module_0_stmt_21458;
 lo_module_0_stmt_21459;
 lo_module_0_stmt_21468;
 lo_module_0_stmt_21486;
 lo_module_0_stmt_21377;
 lo_module_0_stmt_21443;
 lo_module_0_stmt_21444;
 lo_module_0_stmt_21376;
 lo_module_0_stmt_21414;
 lo_module_0_stmt_21415;
 lo_module_0_stmt_21445;
 lo_module_0_stmt_21446;
 lo_module_0_stmt_21375;
 lo_module_0_stmt_21447;
 lo_module_0_stmt_21448;
 lo_module_0_stmt_21449;
 lo_module_0_stmt_21374;
 lo_module_0_stmt_21402;
 lo_module_0_stmt_21403;
 lo_module_0_stmt_21437;
 lo_module_0_stmt_21373;
 lo_module_0_stmt_21416;
 lo_module_0_stmt_21340;
 lo_module_0_stmt_21344;
 lo_module_0_stmt_21417;
 lo_module_0_stmt_21418;
 lo_module_0_stmt_21419;
 lo_module_0_stmt_21438;
 lo_module_0_stmt_21439;
 lo_module_0_stmt_21372;
 lo_module_0_stmt_21440;
 lo_module_0_stmt_21441;
 lo_module_0_stmt_21442;
 lo_module_0_stmt_21450;
 lo_module_0_stmt_21342;
 lo_module_0_stmt_21404;
 lo_module_0_stmt_21405;
 lo_module_0_stmt_21371;
 lo_module_0_stmt_21406;
 lo_module_0_stmt_21407;
 lo_module_0_stmt_21430;
 lo_module_0_stmt_21370;
 lo_module_0_stmt_21431;
 lo_module_0_stmt_21432;
 lo_module_0_stmt_21433;
 lo_module_0_stmt_21369;
 lo_module_0_stmt_21420;
 lo_module_0_stmt_21421;
 lo_module_0_stmt_21434;
 lo_module_0_stmt_21435;
 lo_module_0_stmt_21368;
 lo_module_0_stmt_21423;
 lo_module_0_stmt_21424;
 lo_module_0_stmt_21367;
 lo_module_0_stmt_21408;
 lo_module_0_stmt_21409;
 lo_module_0_stmt_21425;
 lo_module_0_stmt_21426;
 lo_module_0_stmt_21366;
 lo_module_0_stmt_21427;
 lo_module_0_stmt_21428;
 lo_module_0_stmt_21429;
 lo_module_0_stmt_21436;
 lo_module_0_stmt_21451;
 lo_module_0_stmt_21487].
Lemma eval77882 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes77882 ->
 (Store.acc (77894%num) s) = incoming (active s (77999%num)) (Store.acc (76658%num) s) (Store.acc (76599%num) s).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E78017 E].
 destruct E as [E77913 E].
 destruct E as [E77912 E].
 destruct E as [E77909 E].
 destruct E as [E77911 E].
 destruct E as [E77910 E].
 destruct E as [E77908 E].
 destruct E as [E77905 E].
 destruct E as [E77907 E].
 destruct E as [E77906 E].
 destruct E as [E77904 E].
 destruct E as [E77903 E].
 destruct E as [E77923 E].
 destruct E as [E77922 E].
 destruct E as [E77919 E].
 destruct E as [E77921 E].
 destruct E as [E77920 E].
 destruct E as [E77918 E].
 destruct E as [E77915 E].
 destruct E as [E77917 E].
 destruct E as [E77916 E].
 destruct E as [E77914 E].
 destruct E as [E77902 E].
 destruct E as [E77901 E].
 destruct E as [E77935 E].
 destruct E as [E77934 E].
 destruct E as [E77931 E].
 destruct E as [E77933 E].
 destruct E as [E77932 E].
 destruct E as [E77930 E].
 destruct E as [E77927 E].
 destruct E as [E77929 E].
 destruct E as [E77928 E].
 destruct E as [E77926 E].
 destruct E as [E77925 E].
 destruct E as [E77945 E].
 destruct E as [E77944 E].
 destruct E as [E77941 E].
 destruct E as [E77943 E].
 destruct E as [E77942 E].
 destruct E as [E77940 E].
 destruct E as [E77937 E].
 destruct E as [E77939 E].
 destruct E as [E77938 E].
 destruct E as [E77936 E].
 destruct E as [E77924 E].
 destruct E as [E77900 E].
 destruct E as [E77899 E].
 destruct E as [E77958 E].
 destruct E as [E77957 E].
 destruct E as [E77955 E].
 destruct E as [E77996 E].
 destruct E as [E77995 E].
 destruct E as [E77956 E].
 destruct E as [E77954 E].
 destruct E as [E77951 E].
 destruct E as [E77953 E].
 destruct E as [E77952 E].
 destruct E as [E77950 E].
 destruct E as [E77949 E].
 destruct E as [E78008 E].
 destruct E as [E78007 E].
 destruct E as [E77966 E].
 destruct E as [E77964 E].
 destruct E as [E77994 E].
 destruct E as [E77991 E].
 destruct E as [E78018 E].
 destruct E as [E77993 E].
 destruct E as [E77992 E].
 destruct E as [E77990 E].
 destruct E as [E77965 E].
 destruct E as [E77963 E].
 destruct E as [E77960 E].
 destruct E as [E77962 E].
 destruct E as [E77961 E].
 destruct E as [E77959 E].
 destruct E as [E77948 E].
 destruct E as [E77947 E].
 destruct E as [E78006 E].
 destruct E as [E78005 E].
 destruct E as [E78003 E].
 destruct E as [E78004 E].
 destruct E as [E78002 E].
 destruct E as [E77976 E].
 destruct E as [E77973 E].
 destruct E as [E77975 E].
 destruct E as [E77974 E].
 destruct E as [E77972 E].
 destruct E as [E77970 E].
 destruct E as [E77989 E].
 destruct E as [E77988 E].
 destruct E as [E77971 E].
 destruct E as [E77969 E].
 destruct E as [E77968 E].
 destruct E as [E77985 E].
 destruct E as [E77984 E].
 destruct E as [E77982 E].
 destruct E as [E78001 E].
 destruct E as [E78000 E].
 destruct E as [E77983 E].
 destruct E as [E77981 E].
 destruct E as [E77978 E].
 destruct E as [E77980 E].
 destruct E as [E77979 E].
 destruct E as [E77977 E].
 destruct E as [E77967 E].
 destruct E as [E77946 E].
 destruct E as [E77898 E].
 destruct E as [E77882 E].
 have H76587 := input te s (76599%num) 64 T76587 W76587.
 pose o := nth false (Store.acc (76599%num) s).
 have H76646 := input te s (76658%num) 2 T76646 W76646.
 pose p := nth false (Store.acc (76658%num) s).
 have H78017 : field te s (78029%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (78029%num) (76599%num) _ _ E78017 H76587 Logic.eq_refl.
 have H77913 : field te s (77925%num) 1 [::o 63] := cut_field choices phase te s (77925%num) (78029%num) _ _ 63 63 E77913 H78017.
 have H77912 : field te s (77924%num) 1 [::o 63] := copy_field choices phase te s (77924%num) (77925%num) _ _ E77912 H77913 Logic.eq_refl.
 have H77909 : field te s (77921%num) 1 [::o 63] := copy_field choices phase te s (77921%num) (77924%num) _ _ E77909 H77912 Logic.eq_refl.
 have H77911 : field te s (77923%num) 27 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (77923%num) (78029%num) _ _ 62 36 E77911 H78017.
 have H77910 : field te s (77922%num) 27 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (77922%num) (77923%num) _ _ E77910 H77911 Logic.eq_refl.
 have H77908 : field te s (77920%num) 27 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (77920%num) (77922%num) _ _ E77908 H77910 Logic.eq_refl.
 have H77905 : field te s (77917%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (77917%num) (77921%num) (77920%num) _ _ _ _ E77905 H77909 H77908 Logic.eq_refl Logic.eq_refl.
 have H77907 : field te s (77919%num) 2 [::o 34;o 35] := cut_field choices phase te s (77919%num) (78029%num) _ _ 35 34 E77907 H78017.
 have H77906 : field te s (77918%num) 2 [::o 34;o 35] := copy_field choices phase te s (77918%num) (77919%num) _ _ E77906 H77907 Logic.eq_refl.
 have H77904 : field te s (77916%num) 2 [::o 34;o 35] := copy_field choices phase te s (77916%num) (77918%num) _ _ E77904 H77906 Logic.eq_refl.
 have H77903 : field te s (77915%num) 30 [::o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (77915%num) (77917%num) (77916%num) _ _ _ _ E77903 H77905 H77904 Logic.eq_refl Logic.eq_refl.
 have H77923 : field te s (77935%num) 2 [::o 32;o 33] := cut_field choices phase te s (77935%num) (78029%num) _ _ 33 32 E77923 H78017.
 have H77922 : field te s (77934%num) 2 [::o 32;o 33] := copy_field choices phase te s (77934%num) (77935%num) _ _ E77922 H77923 Logic.eq_refl.
 have H77919 : field te s (77931%num) 2 [::o 32;o 33] := copy_field choices phase te s (77931%num) (77934%num) _ _ E77919 H77922 Logic.eq_refl.
 have H77921 : field te s (77933%num) 9 [::o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (77933%num) (78029%num) _ _ 31 23 E77921 H78017.
 have H77920 : field te s (77932%num) 9 [::o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (77932%num) (77933%num) _ _ E77920 H77921 Logic.eq_refl.
 have H77918 : field te s (77930%num) 9 [::o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (77930%num) (77932%num) _ _ E77918 H77920 Logic.eq_refl.
 have H77915 : field te s (77927%num) 11 [::o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33] := glue choices phase te s (77927%num) (77931%num) (77930%num) _ _ _ _ E77915 H77919 H77918 Logic.eq_refl Logic.eq_refl.
 have H77917 : field te s (77929%num) 1 [::o 22] := cut_field choices phase te s (77929%num) (78029%num) _ _ 22 22 E77917 H78017.
 have H77916 : field te s (77928%num) 1 [::o 22] := copy_field choices phase te s (77928%num) (77929%num) _ _ E77916 H77917 Logic.eq_refl.
 have H77914 : field te s (77926%num) 1 [::o 22] := copy_field choices phase te s (77926%num) (77928%num) _ _ E77914 H77916 Logic.eq_refl.
 have H77902 : field te s (77914%num) 12 [::o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33] := glue choices phase te s (77914%num) (77927%num) (77926%num) _ _ _ _ E77902 H77915 H77914 Logic.eq_refl Logic.eq_refl.
 have H77901 : field te s (77913%num) 42 [::o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (77913%num) (77915%num) (77914%num) _ _ _ _ E77901 H77903 H77902 Logic.eq_refl Logic.eq_refl.
 have H77935 : field te s (77947%num) 1 [::o 21] := cut_field choices phase te s (77947%num) (78029%num) _ _ 21 21 E77935 H78017.
 have H77934 : field te s (77946%num) 1 [::o 21] := copy_field choices phase te s (77946%num) (77947%num) _ _ E77934 H77935 Logic.eq_refl.
 have H77931 : field te s (77943%num) 1 [::o 21] := copy_field choices phase te s (77943%num) (77946%num) _ _ E77931 H77934 Logic.eq_refl.
 have H77933 : field te s (77945%num) 1 [::o 20] := cut_field choices phase te s (77945%num) (78029%num) _ _ 20 20 E77933 H78017.
 have H77932 : field te s (77944%num) 1 [::o 20] := copy_field choices phase te s (77944%num) (77945%num) _ _ E77932 H77933 Logic.eq_refl.
 have H77930 : field te s (77942%num) 1 [::o 20] := copy_field choices phase te s (77942%num) (77944%num) _ _ E77930 H77932 Logic.eq_refl.
 have H77927 : field te s (77939%num) 2 [::o 20;o 21] := glue choices phase te s (77939%num) (77943%num) (77942%num) _ _ _ _ E77927 H77931 H77930 Logic.eq_refl Logic.eq_refl.
 have H77929 : field te s (77941%num) 1 [::o 19] := cut_field choices phase te s (77941%num) (78029%num) _ _ 19 19 E77929 H78017.
 have H77928 : field te s (77940%num) 1 [::o 19] := copy_field choices phase te s (77940%num) (77941%num) _ _ E77928 H77929 Logic.eq_refl.
 have H77926 : field te s (77938%num) 1 [::o 19] := copy_field choices phase te s (77938%num) (77940%num) _ _ E77926 H77928 Logic.eq_refl.
 have H77925 : field te s (77937%num) 3 [::o 19;o 20;o 21] := glue choices phase te s (77937%num) (77939%num) (77938%num) _ _ _ _ E77925 H77927 H77926 Logic.eq_refl Logic.eq_refl.
 have H77945 : field te s (77957%num) 1 [::o 18] := cut_field choices phase te s (77957%num) (78029%num) _ _ 18 18 E77945 H78017.
 have H77944 : field te s (77956%num) 1 [::o 18] := copy_field choices phase te s (77956%num) (77957%num) _ _ E77944 H77945 Logic.eq_refl.
 have H77941 : field te s (77953%num) 1 [::o 18] := copy_field choices phase te s (77953%num) (77956%num) _ _ E77941 H77944 Logic.eq_refl.
 have H77943 : field te s (77955%num) 1 [::o 17] := cut_field choices phase te s (77955%num) (78029%num) _ _ 17 17 E77943 H78017.
 have H77942 : field te s (77954%num) 1 [::o 17] := copy_field choices phase te s (77954%num) (77955%num) _ _ E77942 H77943 Logic.eq_refl.
 have H77940 : field te s (77952%num) 1 [::o 17] := copy_field choices phase te s (77952%num) (77954%num) _ _ E77940 H77942 Logic.eq_refl.
 have H77937 : field te s (77949%num) 2 [::o 17;o 18] := glue choices phase te s (77949%num) (77953%num) (77952%num) _ _ _ _ E77937 H77941 H77940 Logic.eq_refl Logic.eq_refl.
 have H77939 : field te s (77951%num) 2 [::o 15;o 16] := cut_field choices phase te s (77951%num) (78029%num) _ _ 16 15 E77939 H78017.
 have H77938 : field te s (77950%num) 2 [::o 15;o 16] := copy_field choices phase te s (77950%num) (77951%num) _ _ E77938 H77939 Logic.eq_refl.
 have H77936 : field te s (77948%num) 2 [::o 15;o 16] := copy_field choices phase te s (77948%num) (77950%num) _ _ E77936 H77938 Logic.eq_refl.
 have H77924 : field te s (77936%num) 4 [::o 15;o 16;o 17;o 18] := glue choices phase te s (77936%num) (77949%num) (77948%num) _ _ _ _ E77924 H77937 H77936 Logic.eq_refl Logic.eq_refl.
 have H77900 : field te s (77912%num) 7 [::o 15;o 16;o 17;o 18;o 19;o 20;o 21] := glue choices phase te s (77912%num) (77937%num) (77936%num) _ _ _ _ E77900 H77925 H77924 Logic.eq_refl Logic.eq_refl.
 have H77899 : field te s (77911%num) 49 [::o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (77911%num) (77913%num) (77912%num) _ _ _ _ E77899 H77901 H77900 Logic.eq_refl Logic.eq_refl.
 have H77958 : field te s (77970%num) 2 [::o 13;o 14] := cut_field choices phase te s (77970%num) (78029%num) _ _ 14 13 E77958 H78017.
 have H77957 : field te s (77969%num) 2 [::o 13;o 14] := copy_field choices phase te s (77969%num) (77970%num) _ _ E77957 H77958 Logic.eq_refl.
 have H77955 : field te s (77967%num) 2 [::o 13;o 14] := copy_field choices phase te s (77967%num) (77969%num) _ _ E77955 H77957 Logic.eq_refl.
 have H77996 : field te s (78008%num) 2 [::o 11;o 12] := cut_field choices phase te s (78008%num) (78029%num) _ _ 12 11 E77996 H78017.
 have H77995 : field te s (78007%num) 2 [::o 11;o 12] := copy_field choices phase te s (78007%num) (78008%num) _ _ E77995 H77996 Logic.eq_refl.
 have H77956 : field te s (77968%num) 2 [::(choose s (77999%num) (o 11) (p 0));(choose s (77999%num) (o 12) (p 1))].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E77956 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H77995) (proj1 H76646) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H77995) (proj2 H76646) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (77999%num) s)); rewrite B in V; exact V. }
 have H77954 : field te s (77966%num) 2 [::(choose s (77999%num) (o 11) (p 0));(choose s (77999%num) (o 12) (p 1))] := copy_field choices phase te s (77966%num) (77968%num) _ _ E77954 H77956 Logic.eq_refl.
 have H77951 : field te s (77963%num) 4 [::(choose s (77999%num) (o 11) (p 0));(choose s (77999%num) (o 12) (p 1));o 13;o 14] := glue choices phase te s (77963%num) (77967%num) (77966%num) _ _ _ _ E77951 H77955 H77954 Logic.eq_refl Logic.eq_refl.
 have H77953 : field te s (77965%num) 2 [::o 9;o 10] := cut_field choices phase te s (77965%num) (78029%num) _ _ 10 9 E77953 H78017.
 have H77952 : field te s (77964%num) 2 [::o 9;o 10] := copy_field choices phase te s (77964%num) (77965%num) _ _ E77952 H77953 Logic.eq_refl.
 have H77950 : field te s (77962%num) 2 [::o 9;o 10] := copy_field choices phase te s (77962%num) (77964%num) _ _ E77950 H77952 Logic.eq_refl.
 have H77949 : field te s (77961%num) 6 [::o 9;o 10;(choose s (77999%num) (o 11) (p 0));(choose s (77999%num) (o 12) (p 1));o 13;o 14] := glue choices phase te s (77961%num) (77963%num) (77962%num) _ _ _ _ E77949 H77951 H77950 Logic.eq_refl Logic.eq_refl.
 have H78008 : field te s (78020%num) 1 [::o 8] := cut_field choices phase te s (78020%num) (78029%num) _ _ 8 8 E78008 H78017.
 have H78007 : field te s (78019%num) 1 [::o 8] := copy_field choices phase te s (78019%num) (78020%num) _ _ E78007 H78008 Logic.eq_refl.
 have H77966 : field te s (77978%num) 2 [::(choose s (77999%num) (p 0) (o 8));(choose s (77999%num) (p 1) false)].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E77966 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H76646) (proj1 H78007) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H76646) (proj2 H78007) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (77999%num) s)); rewrite B in V; exact V. }
 have H77964 : field te s (77976%num) 1 [::(choose s (77999%num) (p 0) (o 8))] := cut_field choices phase te s (77976%num) (77978%num) _ _ 0 0 E77964 H77966.
 have H77994 : field te s (78006%num) 1 [::o 7] := cut_field choices phase te s (78006%num) (78029%num) _ _ 7 7 E77994 H78017.
 have H77991 : field te s (78003%num) 1 [::o 7] := copy_field choices phase te s (78003%num) (78006%num) _ _ E77991 H77994 Logic.eq_refl.
 have H78018 : field te s (78030%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (78030%num) (76599%num) _ _ E78018 H76587 Logic.eq_refl.
 have H77993 : field te s (78005%num) 1 [::o 3] := cut_field choices phase te s (78005%num) (78030%num) _ _ 3 3 E77993 H78018.
 have H77992 : field te s (78004%num) 1 [::o 3] := copy_field choices phase te s (78004%num) (78005%num) _ _ E77992 H77993 Logic.eq_refl.
 have H77990 : field te s (78002%num) 1 [::o 3] := copy_field choices phase te s (78002%num) (78004%num) _ _ E77990 H77992 Logic.eq_refl.
 have H77965 : field te s (77977%num) 1 [::(choose s (77999%num) (o 7) (o 3))].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E77965 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H77991) (proj1 H77990) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H77991) (proj2 H77990) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (77999%num) s)); rewrite B in V; exact V. }
 have H77963 : field te s (77975%num) 1 [::(choose s (77999%num) (o 7) (o 3))] := copy_field choices phase te s (77975%num) (77977%num) _ _ E77963 H77965 Logic.eq_refl.
 have H77960 : field te s (77972%num) 2 [::(choose s (77999%num) (o 7) (o 3));(choose s (77999%num) (p 0) (o 8))] := glue choices phase te s (77972%num) (77976%num) (77975%num) _ _ _ _ E77960 H77964 H77963 Logic.eq_refl Logic.eq_refl.
 have H77962 : field te s (77974%num) 1 [::o 6] := cut_field choices phase te s (77974%num) (78029%num) _ _ 6 6 E77962 H78017.
 have H77961 : field te s (77973%num) 1 [::o 6] := copy_field choices phase te s (77973%num) (77974%num) _ _ E77961 H77962 Logic.eq_refl.
 have H77959 : field te s (77971%num) 1 [::o 6] := copy_field choices phase te s (77971%num) (77973%num) _ _ E77959 H77961 Logic.eq_refl.
 have H77948 : field te s (77960%num) 3 [::o 6;(choose s (77999%num) (o 7) (o 3));(choose s (77999%num) (p 0) (o 8))] := glue choices phase te s (77960%num) (77972%num) (77971%num) _ _ _ _ E77948 H77960 H77959 Logic.eq_refl Logic.eq_refl.
 have H77947 : field te s (77959%num) 9 [::o 6;(choose s (77999%num) (o 7) (o 3));(choose s (77999%num) (p 0) (o 8));o 9;o 10;(choose s (77999%num) (o 11) (p 0));(choose s (77999%num) (o 12) (p 1));o 13;o 14] := glue choices phase te s (77959%num) (77961%num) (77960%num) _ _ _ _ E77947 H77949 H77948 Logic.eq_refl Logic.eq_refl.
 have H78006 : field te s (78018%num) 1 [::o 1] := cut_field choices phase te s (78018%num) (78030%num) _ _ 1 1 E78006 H78018.
 have H78005 : field te s (78017%num) 1 [::o 1] := copy_field choices phase te s (78017%num) (78018%num) _ _ E78005 H78006 Logic.eq_refl.
 have H78003 : field te s (78015%num) 1 [::o 1] := copy_field choices phase te s (78015%num) (78017%num) _ _ E78003 H78005 Logic.eq_refl.
 have H78004 : field te s (78016%num) 1 [::o 5] := cut_field choices phase te s (78016%num) (78029%num) _ _ 5 5 E78004 H78017.
 have H78002 : field te s (78014%num) 1 [::o 5] := copy_field choices phase te s (78014%num) (78016%num) _ _ E78002 H78004 Logic.eq_refl.
 have H77976 : field te s (77988%num) 1 [::(choose s (77999%num) (o 1) (o 5))].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E77976 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H78003) (proj1 H78002) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H78003) (proj2 H78002) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (77999%num) s)); rewrite B in V; exact V. }
 have H77973 : field te s (77985%num) 1 [::(choose s (77999%num) (o 1) (o 5))] := copy_field choices phase te s (77985%num) (77988%num) _ _ E77973 H77976 Logic.eq_refl.
 have H77975 : field te s (77987%num) 1 [::o 4] := cut_field choices phase te s (77987%num) (78029%num) _ _ 4 4 E77975 H78017.
 have H77974 : field te s (77986%num) 1 [::o 4] := copy_field choices phase te s (77986%num) (77987%num) _ _ E77974 H77975 Logic.eq_refl.
 have H77972 : field te s (77984%num) 1 [::o 4] := copy_field choices phase te s (77984%num) (77986%num) _ _ E77972 H77974 Logic.eq_refl.
 have H77970 : field te s (77982%num) 2 [::o 4;(choose s (77999%num) (o 1) (o 5))] := glue choices phase te s (77982%num) (77985%num) (77984%num) _ _ _ _ E77970 H77973 H77972 Logic.eq_refl Logic.eq_refl.
 have H77989 : field te s (78001%num) 1 [::o 3] := cut_field choices phase te s (78001%num) (78029%num) _ _ 3 3 E77989 H78017.
 have H77988 : field te s (78000%num) 1 [::o 3] := copy_field choices phase te s (78000%num) (78001%num) _ _ E77988 H77989 Logic.eq_refl.
 have H77971 : field te s (77983%num) 1 [::(choose s (77999%num) (o 3) false)].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E77971 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H77988) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H77988) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (77999%num) s)); rewrite B in V; exact V. }
 have H77969 : field te s (77981%num) 1 [::(choose s (77999%num) (o 3) false)] := copy_field choices phase te s (77981%num) (77983%num) _ _ E77969 H77971 Logic.eq_refl.
 have H77968 : field te s (77980%num) 3 [::(choose s (77999%num) (o 3) false);o 4;(choose s (77999%num) (o 1) (o 5))] := glue choices phase te s (77980%num) (77982%num) (77981%num) _ _ _ _ E77968 H77970 H77969 Logic.eq_refl Logic.eq_refl.
 have H77985 : field te s (77997%num) 1 [::o 2] := cut_field choices phase te s (77997%num) (78029%num) _ _ 2 2 E77985 H78017.
 have H77984 : field te s (77996%num) 1 [::o 2] := copy_field choices phase te s (77996%num) (77997%num) _ _ E77984 H77985 Logic.eq_refl.
 have H77982 : field te s (77994%num) 1 [::o 2] := copy_field choices phase te s (77994%num) (77996%num) _ _ E77982 H77984 Logic.eq_refl.
 have H78001 : field te s (78013%num) 1 [::o 1] := cut_field choices phase te s (78013%num) (78029%num) _ _ 1 1 E78001 H78017.
 have H78000 : field te s (78012%num) 1 [::o 1] := copy_field choices phase te s (78012%num) (78013%num) _ _ E78000 H78001 Logic.eq_refl.
 have H77983 : field te s (77995%num) 1 [::(choose s (77999%num) false (o 1))].
 { have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E77983 Logic.eq_refl.
   rewrite PCRegisterCapture.PCRegisterCapture.value_mux in V.
   cbn [LoFirrtl.type_of_fexpr] in T,V.
   rewrite (proj1 H78000) in T,V.
   rewrite !PCRegisterCapture.PCRegisterCapture.value_ref (proj2 H78000) in V.
   split; first exact T.
   unfold choose,active. case B:(is_zero (Store.acc (77999%num) s)); rewrite B in V; exact V. }
 have H77981 : field te s (77993%num) 1 [::(choose s (77999%num) false (o 1))] := copy_field choices phase te s (77993%num) (77995%num) _ _ E77981 H77983 Logic.eq_refl.
 have H77978 : field te s (77990%num) 2 [::(choose s (77999%num) false (o 1));o 2] := glue choices phase te s (77990%num) (77994%num) (77993%num) _ _ _ _ E77978 H77982 H77981 Logic.eq_refl Logic.eq_refl.
 have H77980 : field te s (77992%num) 1 [::o 0] := cut_field choices phase te s (77992%num) (78029%num) _ _ 0 0 E77980 H78017.
 have H77979 : field te s (77991%num) 1 [::o 0] := copy_field choices phase te s (77991%num) (77992%num) _ _ E77979 H77980 Logic.eq_refl.
 have H77977 : field te s (77989%num) 1 [::o 0] := copy_field choices phase te s (77989%num) (77991%num) _ _ E77977 H77979 Logic.eq_refl.
 have H77967 : field te s (77979%num) 3 [::o 0;(choose s (77999%num) false (o 1));o 2] := glue choices phase te s (77979%num) (77990%num) (77989%num) _ _ _ _ E77967 H77978 H77977 Logic.eq_refl Logic.eq_refl.
 have H77946 : field te s (77958%num) 6 [::o 0;(choose s (77999%num) false (o 1));o 2;(choose s (77999%num) (o 3) false);o 4;(choose s (77999%num) (o 1) (o 5))] := glue choices phase te s (77958%num) (77980%num) (77979%num) _ _ _ _ E77946 H77968 H77967 Logic.eq_refl Logic.eq_refl.
 have H77898 : field te s (77910%num) 15 [::o 0;(choose s (77999%num) false (o 1));o 2;(choose s (77999%num) (o 3) false);o 4;(choose s (77999%num) (o 1) (o 5));o 6;(choose s (77999%num) (o 7) (o 3));(choose s (77999%num) (p 0) (o 8));o 9;o 10;(choose s (77999%num) (o 11) (p 0));(choose s (77999%num) (o 12) (p 1));o 13;o 14] := glue choices phase te s (77910%num) (77959%num) (77958%num) _ _ _ _ E77898 H77947 H77946 Logic.eq_refl Logic.eq_refl.
 have H77882 : field te s (77894%num) 64 [::o 0;(choose s (77999%num) false (o 1));o 2;(choose s (77999%num) (o 3) false);o 4;(choose s (77999%num) (o 1) (o 5));o 6;(choose s (77999%num) (o 7) (o 3));(choose s (77999%num) (p 0) (o 8));o 9;o 10;(choose s (77999%num) (o 11) (p 0));(choose s (77999%num) (o 12) (p 1));o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (77894%num) (77911%num) (77910%num) _ _ _ _ E77882 H77899 H77898 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H77882).
Qed.
Definition nodes78020 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_21242;
 lo_module_0_stmt_21266;
 lo_module_0_stmt_21327;
 lo_module_0_stmt_21328;
 lo_module_0_stmt_21265;
 lo_module_0_stmt_21329;
 lo_module_0_stmt_21330;
 lo_module_0_stmt_21331;
 lo_module_0_stmt_21264;
 lo_module_0_stmt_21332;
 lo_module_0_stmt_21333;
 lo_module_0_stmt_21334;
 lo_module_0_stmt_21263;
 lo_module_0_stmt_21319;
 lo_module_0_stmt_21320;
 lo_module_0_stmt_21262;
 lo_module_0_stmt_21321;
 lo_module_0_stmt_21322;
 lo_module_0_stmt_21323;
 lo_module_0_stmt_21261;
 lo_module_0_stmt_21324;
 lo_module_0_stmt_21325;
 lo_module_0_stmt_21326;
 lo_module_0_stmt_21335;
 lo_module_0_stmt_21260;
 lo_module_0_stmt_21310;
 lo_module_0_stmt_21311;
 lo_module_0_stmt_21259;
 lo_module_0_stmt_21312;
 lo_module_0_stmt_21313;
 lo_module_0_stmt_21314;
 lo_module_0_stmt_21258;
 lo_module_0_stmt_21315;
 lo_module_0_stmt_21316;
 lo_module_0_stmt_21317;
 lo_module_0_stmt_21257;
 lo_module_0_stmt_21302;
 lo_module_0_stmt_21303;
 lo_module_0_stmt_21256;
 lo_module_0_stmt_21304;
 lo_module_0_stmt_21305;
 lo_module_0_stmt_21306;
 lo_module_0_stmt_21255;
 lo_module_0_stmt_21307;
 lo_module_0_stmt_21308;
 lo_module_0_stmt_21309;
 lo_module_0_stmt_21318;
 lo_module_0_stmt_21336;
 lo_module_0_stmt_21254;
 lo_module_0_stmt_21292;
 lo_module_0_stmt_21293;
 lo_module_0_stmt_21253;
 lo_module_0_stmt_21294;
 lo_module_0_stmt_21295;
 lo_module_0_stmt_21296;
 lo_module_0_stmt_21252;
 lo_module_0_stmt_21297;
 lo_module_0_stmt_21298;
 lo_module_0_stmt_21299;
 lo_module_0_stmt_21251;
 lo_module_0_stmt_21284;
 lo_module_0_stmt_21285;
 lo_module_0_stmt_21250;
 lo_module_0_stmt_21286;
 lo_module_0_stmt_21287;
 lo_module_0_stmt_21288;
 lo_module_0_stmt_21249;
 lo_module_0_stmt_21289;
 lo_module_0_stmt_21290;
 lo_module_0_stmt_21291;
 lo_module_0_stmt_21300;
 lo_module_0_stmt_21248;
 lo_module_0_stmt_21276;
 lo_module_0_stmt_21277;
 lo_module_0_stmt_21278;
 lo_module_0_stmt_21279;
 lo_module_0_stmt_21246;
 lo_module_0_stmt_21280;
 lo_module_0_stmt_21281;
 lo_module_0_stmt_21282;
 lo_module_0_stmt_21245;
 lo_module_0_stmt_21267;
 lo_module_0_stmt_21268;
 lo_module_0_stmt_21244;
 lo_module_0_stmt_21269;
 lo_module_0_stmt_21270;
 lo_module_0_stmt_21271;
 lo_module_0_stmt_21217;
 lo_module_0_stmt_21222;
 lo_module_0_stmt_21272;
 lo_module_0_stmt_21273;
 lo_module_0_stmt_21274;
 lo_module_0_stmt_21275;
 lo_module_0_stmt_21283;
 lo_module_0_stmt_21301;
 lo_module_0_stmt_21337].
Lemma eval78020 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes78020 ->
 (Store.acc (78032%num) s) = uret (Store.acc (76599%num) s).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E78116 E].
 destruct E as [E78038 E].
 destruct E as [E78037 E].
 destruct E as [E78034 E].
 destruct E as [E78036 E].
 destruct E as [E78035 E].
 destruct E as [E78033 E].
 destruct E as [E78030 E].
 destruct E as [E78032 E].
 destruct E as [E78031 E].
 destruct E as [E78029 E].
 destruct E as [E78028 E].
 destruct E as [E78048 E].
 destruct E as [E78047 E].
 destruct E as [E78044 E].
 destruct E as [E78046 E].
 destruct E as [E78045 E].
 destruct E as [E78043 E].
 destruct E as [E78040 E].
 destruct E as [E78042 E].
 destruct E as [E78041 E].
 destruct E as [E78039 E].
 destruct E as [E78027 E].
 destruct E as [E78026 E].
 destruct E as [E78060 E].
 destruct E as [E78059 E].
 destruct E as [E78056 E].
 destruct E as [E78058 E].
 destruct E as [E78057 E].
 destruct E as [E78055 E].
 destruct E as [E78052 E].
 destruct E as [E78054 E].
 destruct E as [E78053 E].
 destruct E as [E78051 E].
 destruct E as [E78050 E].
 destruct E as [E78070 E].
 destruct E as [E78069 E].
 destruct E as [E78066 E].
 destruct E as [E78068 E].
 destruct E as [E78067 E].
 destruct E as [E78065 E].
 destruct E as [E78062 E].
 destruct E as [E78064 E].
 destruct E as [E78063 E].
 destruct E as [E78061 E].
 destruct E as [E78049 E].
 destruct E as [E78025 E].
 destruct E as [E78024 E].
 destruct E as [E78084 E].
 destruct E as [E78083 E].
 destruct E as [E78080 E].
 destruct E as [E78082 E].
 destruct E as [E78081 E].
 destruct E as [E78079 E].
 destruct E as [E78076 E].
 destruct E as [E78078 E].
 destruct E as [E78077 E].
 destruct E as [E78075 E].
 destruct E as [E78074 E].
 destruct E as [E78094 E].
 destruct E as [E78093 E].
 destruct E as [E78090 E].
 destruct E as [E78092 E].
 destruct E as [E78091 E].
 destruct E as [E78089 E].
 destruct E as [E78086 E].
 destruct E as [E78088 E].
 destruct E as [E78087 E].
 destruct E as [E78085 E].
 destruct E as [E78073 E].
 destruct E as [E78072 E].
 destruct E as [E78104 E].
 destruct E as [E78103 E].
 destruct E as [E78102 E].
 destruct E as [E78101 E].
 destruct E as [E78098 E].
 destruct E as [E78100 E].
 destruct E as [E78099 E].
 destruct E as [E78097 E].
 destruct E as [E78096 E].
 destruct E as [E78115 E].
 destruct E as [E78114 E].
 destruct E as [E78111 E].
 destruct E as [E78113 E].
 destruct E as [E78112 E].
 destruct E as [E78110 E].
 destruct E as [E78106 E].
 destruct E as [E78117 E].
 destruct E as [E78109 E].
 destruct E as [E78108 E].
 destruct E as [E78107 E].
 destruct E as [E78105 E].
 destruct E as [E78095 E].
 destruct E as [E78071 E].
 destruct E as [E78023 E].
 destruct E as [E78020 E].
 have H76587 := input te s (76599%num) 64 T76587 W76587.
 pose o := nth false (Store.acc (76599%num) s).
 have H78116 : field te s (78128%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (78128%num) (76599%num) _ _ E78116 H76587 Logic.eq_refl.
 have H78038 : field te s (78050%num) 1 [::o 63] := cut_field choices phase te s (78050%num) (78128%num) _ _ 63 63 E78038 H78116.
 have H78037 : field te s (78049%num) 1 [::o 63] := copy_field choices phase te s (78049%num) (78050%num) _ _ E78037 H78038 Logic.eq_refl.
 have H78034 : field te s (78046%num) 1 [::o 63] := copy_field choices phase te s (78046%num) (78049%num) _ _ E78034 H78037 Logic.eq_refl.
 have H78036 : field te s (78048%num) 27 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (78048%num) (78128%num) _ _ 62 36 E78036 H78116.
 have H78035 : field te s (78047%num) 27 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (78047%num) (78048%num) _ _ E78035 H78036 Logic.eq_refl.
 have H78033 : field te s (78045%num) 27 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (78045%num) (78047%num) _ _ E78033 H78035 Logic.eq_refl.
 have H78030 : field te s (78042%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (78042%num) (78046%num) (78045%num) _ _ _ _ E78030 H78034 H78033 Logic.eq_refl Logic.eq_refl.
 have H78032 : field te s (78044%num) 2 [::o 34;o 35] := cut_field choices phase te s (78044%num) (78128%num) _ _ 35 34 E78032 H78116.
 have H78031 : field te s (78043%num) 2 [::o 34;o 35] := copy_field choices phase te s (78043%num) (78044%num) _ _ E78031 H78032 Logic.eq_refl.
 have H78029 : field te s (78041%num) 2 [::o 34;o 35] := copy_field choices phase te s (78041%num) (78043%num) _ _ E78029 H78031 Logic.eq_refl.
 have H78028 : field te s (78040%num) 30 [::o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (78040%num) (78042%num) (78041%num) _ _ _ _ E78028 H78030 H78029 Logic.eq_refl Logic.eq_refl.
 have H78048 : field te s (78060%num) 2 [::o 32;o 33] := cut_field choices phase te s (78060%num) (78128%num) _ _ 33 32 E78048 H78116.
 have H78047 : field te s (78059%num) 2 [::o 32;o 33] := copy_field choices phase te s (78059%num) (78060%num) _ _ E78047 H78048 Logic.eq_refl.
 have H78044 : field te s (78056%num) 2 [::o 32;o 33] := copy_field choices phase te s (78056%num) (78059%num) _ _ E78044 H78047 Logic.eq_refl.
 have H78046 : field te s (78058%num) 9 [::o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (78058%num) (78128%num) _ _ 31 23 E78046 H78116.
 have H78045 : field te s (78057%num) 9 [::o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (78057%num) (78058%num) _ _ E78045 H78046 Logic.eq_refl.
 have H78043 : field te s (78055%num) 9 [::o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (78055%num) (78057%num) _ _ E78043 H78045 Logic.eq_refl.
 have H78040 : field te s (78052%num) 11 [::o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33] := glue choices phase te s (78052%num) (78056%num) (78055%num) _ _ _ _ E78040 H78044 H78043 Logic.eq_refl Logic.eq_refl.
 have H78042 : field te s (78054%num) 1 [::o 22] := cut_field choices phase te s (78054%num) (78128%num) _ _ 22 22 E78042 H78116.
 have H78041 : field te s (78053%num) 1 [::o 22] := copy_field choices phase te s (78053%num) (78054%num) _ _ E78041 H78042 Logic.eq_refl.
 have H78039 : field te s (78051%num) 1 [::o 22] := copy_field choices phase te s (78051%num) (78053%num) _ _ E78039 H78041 Logic.eq_refl.
 have H78027 : field te s (78039%num) 12 [::o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33] := glue choices phase te s (78039%num) (78052%num) (78051%num) _ _ _ _ E78027 H78040 H78039 Logic.eq_refl Logic.eq_refl.
 have H78026 : field te s (78038%num) 42 [::o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (78038%num) (78040%num) (78039%num) _ _ _ _ E78026 H78028 H78027 Logic.eq_refl Logic.eq_refl.
 have H78060 : field te s (78072%num) 1 [::o 21] := cut_field choices phase te s (78072%num) (78128%num) _ _ 21 21 E78060 H78116.
 have H78059 : field te s (78071%num) 1 [::o 21] := copy_field choices phase te s (78071%num) (78072%num) _ _ E78059 H78060 Logic.eq_refl.
 have H78056 : field te s (78068%num) 1 [::o 21] := copy_field choices phase te s (78068%num) (78071%num) _ _ E78056 H78059 Logic.eq_refl.
 have H78058 : field te s (78070%num) 1 [::o 20] := cut_field choices phase te s (78070%num) (78128%num) _ _ 20 20 E78058 H78116.
 have H78057 : field te s (78069%num) 1 [::o 20] := copy_field choices phase te s (78069%num) (78070%num) _ _ E78057 H78058 Logic.eq_refl.
 have H78055 : field te s (78067%num) 1 [::o 20] := copy_field choices phase te s (78067%num) (78069%num) _ _ E78055 H78057 Logic.eq_refl.
 have H78052 : field te s (78064%num) 2 [::o 20;o 21] := glue choices phase te s (78064%num) (78068%num) (78067%num) _ _ _ _ E78052 H78056 H78055 Logic.eq_refl Logic.eq_refl.
 have H78054 : field te s (78066%num) 1 [::o 19] := cut_field choices phase te s (78066%num) (78128%num) _ _ 19 19 E78054 H78116.
 have H78053 : field te s (78065%num) 1 [::o 19] := copy_field choices phase te s (78065%num) (78066%num) _ _ E78053 H78054 Logic.eq_refl.
 have H78051 : field te s (78063%num) 1 [::o 19] := copy_field choices phase te s (78063%num) (78065%num) _ _ E78051 H78053 Logic.eq_refl.
 have H78050 : field te s (78062%num) 3 [::o 19;o 20;o 21] := glue choices phase te s (78062%num) (78064%num) (78063%num) _ _ _ _ E78050 H78052 H78051 Logic.eq_refl Logic.eq_refl.
 have H78070 : field te s (78082%num) 1 [::o 18] := cut_field choices phase te s (78082%num) (78128%num) _ _ 18 18 E78070 H78116.
 have H78069 : field te s (78081%num) 1 [::o 18] := copy_field choices phase te s (78081%num) (78082%num) _ _ E78069 H78070 Logic.eq_refl.
 have H78066 : field te s (78078%num) 1 [::o 18] := copy_field choices phase te s (78078%num) (78081%num) _ _ E78066 H78069 Logic.eq_refl.
 have H78068 : field te s (78080%num) 1 [::o 17] := cut_field choices phase te s (78080%num) (78128%num) _ _ 17 17 E78068 H78116.
 have H78067 : field te s (78079%num) 1 [::o 17] := copy_field choices phase te s (78079%num) (78080%num) _ _ E78067 H78068 Logic.eq_refl.
 have H78065 : field te s (78077%num) 1 [::o 17] := copy_field choices phase te s (78077%num) (78079%num) _ _ E78065 H78067 Logic.eq_refl.
 have H78062 : field te s (78074%num) 2 [::o 17;o 18] := glue choices phase te s (78074%num) (78078%num) (78077%num) _ _ _ _ E78062 H78066 H78065 Logic.eq_refl Logic.eq_refl.
 have H78064 : field te s (78076%num) 2 [::o 15;o 16] := cut_field choices phase te s (78076%num) (78128%num) _ _ 16 15 E78064 H78116.
 have H78063 : field te s (78075%num) 2 [::o 15;o 16] := copy_field choices phase te s (78075%num) (78076%num) _ _ E78063 H78064 Logic.eq_refl.
 have H78061 : field te s (78073%num) 2 [::o 15;o 16] := copy_field choices phase te s (78073%num) (78075%num) _ _ E78061 H78063 Logic.eq_refl.
 have H78049 : field te s (78061%num) 4 [::o 15;o 16;o 17;o 18] := glue choices phase te s (78061%num) (78074%num) (78073%num) _ _ _ _ E78049 H78062 H78061 Logic.eq_refl Logic.eq_refl.
 have H78025 : field te s (78037%num) 7 [::o 15;o 16;o 17;o 18;o 19;o 20;o 21] := glue choices phase te s (78037%num) (78062%num) (78061%num) _ _ _ _ E78025 H78050 H78049 Logic.eq_refl Logic.eq_refl.
 have H78024 : field te s (78036%num) 49 [::o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (78036%num) (78038%num) (78037%num) _ _ _ _ E78024 H78026 H78025 Logic.eq_refl Logic.eq_refl.
 have H78084 : field te s (78096%num) 2 [::o 13;o 14] := cut_field choices phase te s (78096%num) (78128%num) _ _ 14 13 E78084 H78116.
 have H78083 : field te s (78095%num) 2 [::o 13;o 14] := copy_field choices phase te s (78095%num) (78096%num) _ _ E78083 H78084 Logic.eq_refl.
 have H78080 : field te s (78092%num) 2 [::o 13;o 14] := copy_field choices phase te s (78092%num) (78095%num) _ _ E78080 H78083 Logic.eq_refl.
 have H78082 : field te s (78094%num) 2 [::o 11;o 12] := cut_field choices phase te s (78094%num) (78128%num) _ _ 12 11 E78082 H78116.
 have H78081 : field te s (78093%num) 2 [::o 11;o 12] := copy_field choices phase te s (78093%num) (78094%num) _ _ E78081 H78082 Logic.eq_refl.
 have H78079 : field te s (78091%num) 2 [::o 11;o 12] := copy_field choices phase te s (78091%num) (78093%num) _ _ E78079 H78081 Logic.eq_refl.
 have H78076 : field te s (78088%num) 4 [::o 11;o 12;o 13;o 14] := glue choices phase te s (78088%num) (78092%num) (78091%num) _ _ _ _ E78076 H78080 H78079 Logic.eq_refl Logic.eq_refl.
 have H78078 : field te s (78090%num) 2 [::o 9;o 10] := cut_field choices phase te s (78090%num) (78128%num) _ _ 10 9 E78078 H78116.
 have H78077 : field te s (78089%num) 2 [::o 9;o 10] := copy_field choices phase te s (78089%num) (78090%num) _ _ E78077 H78078 Logic.eq_refl.
 have H78075 : field te s (78087%num) 2 [::o 9;o 10] := copy_field choices phase te s (78087%num) (78089%num) _ _ E78075 H78077 Logic.eq_refl.
 have H78074 : field te s (78086%num) 6 [::o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (78086%num) (78088%num) (78087%num) _ _ _ _ E78074 H78076 H78075 Logic.eq_refl Logic.eq_refl.
 have H78094 : field te s (78106%num) 1 [::o 8] := cut_field choices phase te s (78106%num) (78128%num) _ _ 8 8 E78094 H78116.
 have H78093 : field te s (78105%num) 1 [::o 8] := copy_field choices phase te s (78105%num) (78106%num) _ _ E78093 H78094 Logic.eq_refl.
 have H78090 : field te s (78102%num) 1 [::o 8] := copy_field choices phase te s (78102%num) (78105%num) _ _ E78090 H78093 Logic.eq_refl.
 have H78092 : field te s (78104%num) 1 [::o 7] := cut_field choices phase te s (78104%num) (78128%num) _ _ 7 7 E78092 H78116.
 have H78091 : field te s (78103%num) 1 [::o 7] := copy_field choices phase te s (78103%num) (78104%num) _ _ E78091 H78092 Logic.eq_refl.
 have H78089 : field te s (78101%num) 1 [::o 7] := copy_field choices phase te s (78101%num) (78103%num) _ _ E78089 H78091 Logic.eq_refl.
 have H78086 : field te s (78098%num) 2 [::o 7;o 8] := glue choices phase te s (78098%num) (78102%num) (78101%num) _ _ _ _ E78086 H78090 H78089 Logic.eq_refl Logic.eq_refl.
 have H78088 : field te s (78100%num) 1 [::o 6] := cut_field choices phase te s (78100%num) (78128%num) _ _ 6 6 E78088 H78116.
 have H78087 : field te s (78099%num) 1 [::o 6] := copy_field choices phase te s (78099%num) (78100%num) _ _ E78087 H78088 Logic.eq_refl.
 have H78085 : field te s (78097%num) 1 [::o 6] := copy_field choices phase te s (78097%num) (78099%num) _ _ E78085 H78087 Logic.eq_refl.
 have H78073 : field te s (78085%num) 3 [::o 6;o 7;o 8] := glue choices phase te s (78085%num) (78098%num) (78097%num) _ _ _ _ E78073 H78086 H78085 Logic.eq_refl Logic.eq_refl.
 have H78072 : field te s (78084%num) 9 [::o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (78084%num) (78086%num) (78085%num) _ _ _ _ E78072 H78074 H78073 Logic.eq_refl Logic.eq_refl.
 have H78104 : field te s (78116%num) 1 [::o 5] := cut_field choices phase te s (78116%num) (78128%num) _ _ 5 5 E78104 H78116.
 have H78103 : field te s (78115%num) 1 [::o 5] := copy_field choices phase te s (78115%num) (78116%num) _ _ E78103 H78104 Logic.eq_refl.
 have H78102 : field te s (78114%num) 1 [::o 5] := copy_field choices phase te s (78114%num) (78115%num) _ _ E78102 H78103 Logic.eq_refl.
 have H78101 : field te s (78113%num) 1 [::true] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E78101 Logic.eq_refl.
 have H78098 : field te s (78110%num) 2 [::true;o 5] := glue choices phase te s (78110%num) (78114%num) (78113%num) _ _ _ _ E78098 H78102 H78101 Logic.eq_refl Logic.eq_refl.
 have H78100 : field te s (78112%num) 1 [::o 3] := cut_field choices phase te s (78112%num) (78128%num) _ _ 3 3 E78100 H78116.
 have H78099 : field te s (78111%num) 1 [::o 3] := copy_field choices phase te s (78111%num) (78112%num) _ _ E78099 H78100 Logic.eq_refl.
 have H78097 : field te s (78109%num) 1 [::o 3] := copy_field choices phase te s (78109%num) (78111%num) _ _ E78097 H78099 Logic.eq_refl.
 have H78096 : field te s (78108%num) 3 [::o 3;true;o 5] := glue choices phase te s (78108%num) (78110%num) (78109%num) _ _ _ _ E78096 H78098 H78097 Logic.eq_refl Logic.eq_refl.
 have H78115 : field te s (78127%num) 1 [::o 2] := cut_field choices phase te s (78127%num) (78128%num) _ _ 2 2 E78115 H78116.
 have H78114 : field te s (78126%num) 1 [::o 2] := copy_field choices phase te s (78126%num) (78127%num) _ _ E78114 H78115 Logic.eq_refl.
 have H78111 : field te s (78123%num) 1 [::o 2] := copy_field choices phase te s (78123%num) (78126%num) _ _ E78111 H78114 Logic.eq_refl.
 have H78113 : field te s (78125%num) 1 [::o 1] := cut_field choices phase te s (78125%num) (78128%num) _ _ 1 1 E78113 H78116.
 have H78112 : field te s (78124%num) 1 [::o 1] := copy_field choices phase te s (78124%num) (78125%num) _ _ E78112 H78113 Logic.eq_refl.
 have H78110 : field te s (78122%num) 1 [::o 1] := copy_field choices phase te s (78122%num) (78124%num) _ _ E78110 H78112 Logic.eq_refl.
 have H78106 : field te s (78118%num) 2 [::o 1;o 2] := glue choices phase te s (78118%num) (78123%num) (78122%num) _ _ _ _ E78106 H78111 H78110 Logic.eq_refl Logic.eq_refl.
 have H78117 : field te s (78129%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (78129%num) (76599%num) _ _ E78117 H76587 Logic.eq_refl.
 have H78109 : field te s (78121%num) 1 [::o 4] := cut_field choices phase te s (78121%num) (78129%num) _ _ 4 4 E78109 H78117.
 have H78108 : field te s (78120%num) 1 [::o 4] := copy_field choices phase te s (78120%num) (78121%num) _ _ E78108 H78109 Logic.eq_refl.
 have H78107 : field te s (78119%num) 1 [::o 4] := copy_field choices phase te s (78119%num) (78120%num) _ _ E78107 H78108 Logic.eq_refl.
 have H78105 : field te s (78117%num) 1 [::o 4] := copy_field choices phase te s (78117%num) (78119%num) _ _ E78105 H78107 Logic.eq_refl.
 have H78095 : field te s (78107%num) 3 [::o 4;o 1;o 2] := glue choices phase te s (78107%num) (78118%num) (78117%num) _ _ _ _ E78095 H78106 H78105 Logic.eq_refl Logic.eq_refl.
 have H78071 : field te s (78083%num) 6 [::o 4;o 1;o 2;o 3;true;o 5] := glue choices phase te s (78083%num) (78108%num) (78107%num) _ _ _ _ E78071 H78096 H78095 Logic.eq_refl Logic.eq_refl.
 have H78023 : field te s (78035%num) 15 [::o 4;o 1;o 2;o 3;true;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (78035%num) (78084%num) (78083%num) _ _ _ _ E78023 H78072 H78071 Logic.eq_refl Logic.eq_refl.
 have H78020 : field te s (78032%num) 64 [::o 4;o 1;o 2;o 3;true;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (78032%num) (78036%num) (78035%num) _ _ _ _ E78020 H78024 H78023 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H78020).
Qed.
Definition nodes78121 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_21116;
 lo_module_0_stmt_21140;
 lo_module_0_stmt_21203;
 lo_module_0_stmt_21204;
 lo_module_0_stmt_21139;
 lo_module_0_stmt_21205;
 lo_module_0_stmt_21206;
 lo_module_0_stmt_21207;
 lo_module_0_stmt_21138;
 lo_module_0_stmt_21208;
 lo_module_0_stmt_21209;
 lo_module_0_stmt_21210;
 lo_module_0_stmt_21137;
 lo_module_0_stmt_21195;
 lo_module_0_stmt_21196;
 lo_module_0_stmt_21136;
 lo_module_0_stmt_21197;
 lo_module_0_stmt_21198;
 lo_module_0_stmt_21199;
 lo_module_0_stmt_21135;
 lo_module_0_stmt_21200;
 lo_module_0_stmt_21201;
 lo_module_0_stmt_21202;
 lo_module_0_stmt_21211;
 lo_module_0_stmt_21134;
 lo_module_0_stmt_21186;
 lo_module_0_stmt_21187;
 lo_module_0_stmt_21133;
 lo_module_0_stmt_21188;
 lo_module_0_stmt_21189;
 lo_module_0_stmt_21190;
 lo_module_0_stmt_21132;
 lo_module_0_stmt_21191;
 lo_module_0_stmt_21192;
 lo_module_0_stmt_21193;
 lo_module_0_stmt_21131;
 lo_module_0_stmt_21178;
 lo_module_0_stmt_21179;
 lo_module_0_stmt_21130;
 lo_module_0_stmt_21180;
 lo_module_0_stmt_21181;
 lo_module_0_stmt_21182;
 lo_module_0_stmt_21129;
 lo_module_0_stmt_21183;
 lo_module_0_stmt_21184;
 lo_module_0_stmt_21185;
 lo_module_0_stmt_21194;
 lo_module_0_stmt_21212;
 lo_module_0_stmt_21128;
 lo_module_0_stmt_21168;
 lo_module_0_stmt_21169;
 lo_module_0_stmt_21127;
 lo_module_0_stmt_21170;
 lo_module_0_stmt_21171;
 lo_module_0_stmt_21172;
 lo_module_0_stmt_21126;
 lo_module_0_stmt_21173;
 lo_module_0_stmt_21174;
 lo_module_0_stmt_21175;
 lo_module_0_stmt_21161;
 lo_module_0_stmt_21124;
 lo_module_0_stmt_21162;
 lo_module_0_stmt_21163;
 lo_module_0_stmt_21164;
 lo_module_0_stmt_21123;
 lo_module_0_stmt_21165;
 lo_module_0_stmt_21166;
 lo_module_0_stmt_21167;
 lo_module_0_stmt_21176;
 lo_module_0_stmt_21153;
 lo_module_0_stmt_21121;
 lo_module_0_stmt_21154;
 lo_module_0_stmt_21155;
 lo_module_0_stmt_21156;
 lo_module_0_stmt_21120;
 lo_module_0_stmt_21157;
 lo_module_0_stmt_21158;
 lo_module_0_stmt_21159;
 lo_module_0_stmt_21119;
 lo_module_0_stmt_21144;
 lo_module_0_stmt_21145;
 lo_module_0_stmt_21091;
 lo_module_0_stmt_21097;
 lo_module_0_stmt_21146;
 lo_module_0_stmt_21147;
 lo_module_0_stmt_21148;
 lo_module_0_stmt_21149;
 lo_module_0_stmt_21117;
 lo_module_0_stmt_21150;
 lo_module_0_stmt_21151;
 lo_module_0_stmt_21152;
 lo_module_0_stmt_21160;
 lo_module_0_stmt_21177;
 lo_module_0_stmt_21213].
Lemma eval78121 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes78121 ->
 (Store.acc (78133%num) s) = sret (Store.acc (76599%num) s).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E78218 E].
 destruct E as [E78139 E].
 destruct E as [E78138 E].
 destruct E as [E78135 E].
 destruct E as [E78137 E].
 destruct E as [E78136 E].
 destruct E as [E78134 E].
 destruct E as [E78131 E].
 destruct E as [E78133 E].
 destruct E as [E78132 E].
 destruct E as [E78130 E].
 destruct E as [E78129 E].
 destruct E as [E78149 E].
 destruct E as [E78148 E].
 destruct E as [E78145 E].
 destruct E as [E78147 E].
 destruct E as [E78146 E].
 destruct E as [E78144 E].
 destruct E as [E78141 E].
 destruct E as [E78143 E].
 destruct E as [E78142 E].
 destruct E as [E78140 E].
 destruct E as [E78128 E].
 destruct E as [E78127 E].
 destruct E as [E78161 E].
 destruct E as [E78160 E].
 destruct E as [E78157 E].
 destruct E as [E78159 E].
 destruct E as [E78158 E].
 destruct E as [E78156 E].
 destruct E as [E78153 E].
 destruct E as [E78155 E].
 destruct E as [E78154 E].
 destruct E as [E78152 E].
 destruct E as [E78151 E].
 destruct E as [E78171 E].
 destruct E as [E78170 E].
 destruct E as [E78167 E].
 destruct E as [E78169 E].
 destruct E as [E78168 E].
 destruct E as [E78166 E].
 destruct E as [E78163 E].
 destruct E as [E78165 E].
 destruct E as [E78164 E].
 destruct E as [E78162 E].
 destruct E as [E78150 E].
 destruct E as [E78126 E].
 destruct E as [E78125 E].
 destruct E as [E78185 E].
 destruct E as [E78184 E].
 destruct E as [E78181 E].
 destruct E as [E78183 E].
 destruct E as [E78182 E].
 destruct E as [E78180 E].
 destruct E as [E78177 E].
 destruct E as [E78179 E].
 destruct E as [E78178 E].
 destruct E as [E78176 E].
 destruct E as [E78175 E].
 destruct E as [E78191 E].
 destruct E as [E78193 E].
 destruct E as [E78192 E].
 destruct E as [E78190 E].
 destruct E as [E78187 E].
 destruct E as [E78189 E].
 destruct E as [E78188 E].
 destruct E as [E78186 E].
 destruct E as [E78174 E].
 destruct E as [E78173 E].
 destruct E as [E78201 E].
 destruct E as [E78203 E].
 destruct E as [E78202 E].
 destruct E as [E78200 E].
 destruct E as [E78197 E].
 destruct E as [E78199 E].
 destruct E as [E78198 E].
 destruct E as [E78196 E].
 destruct E as [E78195 E].
 destruct E as [E78214 E].
 destruct E as [E78213 E].
 destruct E as [E78209 E].
 destruct E as [E78219 E].
 destruct E as [E78212 E].
 destruct E as [E78211 E].
 destruct E as [E78210 E].
 destruct E as [E78208 E].
 destruct E as [E78205 E].
 destruct E as [E78207 E].
 destruct E as [E78206 E].
 destruct E as [E78204 E].
 destruct E as [E78194 E].
 destruct E as [E78172 E].
 destruct E as [E78124 E].
 destruct E as [E78121 E].
 have H76587 := input te s (76599%num) 64 T76587 W76587.
 pose o := nth false (Store.acc (76599%num) s).
 have H78218 : field te s (78230%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (78230%num) (76599%num) _ _ E78218 H76587 Logic.eq_refl.
 have H78139 : field te s (78151%num) 1 [::o 63] := cut_field choices phase te s (78151%num) (78230%num) _ _ 63 63 E78139 H78218.
 have H78138 : field te s (78150%num) 1 [::o 63] := copy_field choices phase te s (78150%num) (78151%num) _ _ E78138 H78139 Logic.eq_refl.
 have H78135 : field te s (78147%num) 1 [::o 63] := copy_field choices phase te s (78147%num) (78150%num) _ _ E78135 H78138 Logic.eq_refl.
 have H78137 : field te s (78149%num) 27 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (78149%num) (78230%num) _ _ 62 36 E78137 H78218.
 have H78136 : field te s (78148%num) 27 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (78148%num) (78149%num) _ _ E78136 H78137 Logic.eq_refl.
 have H78134 : field te s (78146%num) 27 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (78146%num) (78148%num) _ _ E78134 H78136 Logic.eq_refl.
 have H78131 : field te s (78143%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (78143%num) (78147%num) (78146%num) _ _ _ _ E78131 H78135 H78134 Logic.eq_refl Logic.eq_refl.
 have H78133 : field te s (78145%num) 2 [::o 34;o 35] := cut_field choices phase te s (78145%num) (78230%num) _ _ 35 34 E78133 H78218.
 have H78132 : field te s (78144%num) 2 [::o 34;o 35] := copy_field choices phase te s (78144%num) (78145%num) _ _ E78132 H78133 Logic.eq_refl.
 have H78130 : field te s (78142%num) 2 [::o 34;o 35] := copy_field choices phase te s (78142%num) (78144%num) _ _ E78130 H78132 Logic.eq_refl.
 have H78129 : field te s (78141%num) 30 [::o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (78141%num) (78143%num) (78142%num) _ _ _ _ E78129 H78131 H78130 Logic.eq_refl Logic.eq_refl.
 have H78149 : field te s (78161%num) 2 [::o 32;o 33] := cut_field choices phase te s (78161%num) (78230%num) _ _ 33 32 E78149 H78218.
 have H78148 : field te s (78160%num) 2 [::o 32;o 33] := copy_field choices phase te s (78160%num) (78161%num) _ _ E78148 H78149 Logic.eq_refl.
 have H78145 : field te s (78157%num) 2 [::o 32;o 33] := copy_field choices phase te s (78157%num) (78160%num) _ _ E78145 H78148 Logic.eq_refl.
 have H78147 : field te s (78159%num) 9 [::o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (78159%num) (78230%num) _ _ 31 23 E78147 H78218.
 have H78146 : field te s (78158%num) 9 [::o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (78158%num) (78159%num) _ _ E78146 H78147 Logic.eq_refl.
 have H78144 : field te s (78156%num) 9 [::o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (78156%num) (78158%num) _ _ E78144 H78146 Logic.eq_refl.
 have H78141 : field te s (78153%num) 11 [::o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33] := glue choices phase te s (78153%num) (78157%num) (78156%num) _ _ _ _ E78141 H78145 H78144 Logic.eq_refl Logic.eq_refl.
 have H78143 : field te s (78155%num) 1 [::o 22] := cut_field choices phase te s (78155%num) (78230%num) _ _ 22 22 E78143 H78218.
 have H78142 : field te s (78154%num) 1 [::o 22] := copy_field choices phase te s (78154%num) (78155%num) _ _ E78142 H78143 Logic.eq_refl.
 have H78140 : field te s (78152%num) 1 [::o 22] := copy_field choices phase te s (78152%num) (78154%num) _ _ E78140 H78142 Logic.eq_refl.
 have H78128 : field te s (78140%num) 12 [::o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33] := glue choices phase te s (78140%num) (78153%num) (78152%num) _ _ _ _ E78128 H78141 H78140 Logic.eq_refl Logic.eq_refl.
 have H78127 : field te s (78139%num) 42 [::o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (78139%num) (78141%num) (78140%num) _ _ _ _ E78127 H78129 H78128 Logic.eq_refl Logic.eq_refl.
 have H78161 : field te s (78173%num) 1 [::o 21] := cut_field choices phase te s (78173%num) (78230%num) _ _ 21 21 E78161 H78218.
 have H78160 : field te s (78172%num) 1 [::o 21] := copy_field choices phase te s (78172%num) (78173%num) _ _ E78160 H78161 Logic.eq_refl.
 have H78157 : field te s (78169%num) 1 [::o 21] := copy_field choices phase te s (78169%num) (78172%num) _ _ E78157 H78160 Logic.eq_refl.
 have H78159 : field te s (78171%num) 1 [::o 20] := cut_field choices phase te s (78171%num) (78230%num) _ _ 20 20 E78159 H78218.
 have H78158 : field te s (78170%num) 1 [::o 20] := copy_field choices phase te s (78170%num) (78171%num) _ _ E78158 H78159 Logic.eq_refl.
 have H78156 : field te s (78168%num) 1 [::o 20] := copy_field choices phase te s (78168%num) (78170%num) _ _ E78156 H78158 Logic.eq_refl.
 have H78153 : field te s (78165%num) 2 [::o 20;o 21] := glue choices phase te s (78165%num) (78169%num) (78168%num) _ _ _ _ E78153 H78157 H78156 Logic.eq_refl Logic.eq_refl.
 have H78155 : field te s (78167%num) 1 [::o 19] := cut_field choices phase te s (78167%num) (78230%num) _ _ 19 19 E78155 H78218.
 have H78154 : field te s (78166%num) 1 [::o 19] := copy_field choices phase te s (78166%num) (78167%num) _ _ E78154 H78155 Logic.eq_refl.
 have H78152 : field te s (78164%num) 1 [::o 19] := copy_field choices phase te s (78164%num) (78166%num) _ _ E78152 H78154 Logic.eq_refl.
 have H78151 : field te s (78163%num) 3 [::o 19;o 20;o 21] := glue choices phase te s (78163%num) (78165%num) (78164%num) _ _ _ _ E78151 H78153 H78152 Logic.eq_refl Logic.eq_refl.
 have H78171 : field te s (78183%num) 1 [::o 18] := cut_field choices phase te s (78183%num) (78230%num) _ _ 18 18 E78171 H78218.
 have H78170 : field te s (78182%num) 1 [::o 18] := copy_field choices phase te s (78182%num) (78183%num) _ _ E78170 H78171 Logic.eq_refl.
 have H78167 : field te s (78179%num) 1 [::o 18] := copy_field choices phase te s (78179%num) (78182%num) _ _ E78167 H78170 Logic.eq_refl.
 have H78169 : field te s (78181%num) 1 [::o 17] := cut_field choices phase te s (78181%num) (78230%num) _ _ 17 17 E78169 H78218.
 have H78168 : field te s (78180%num) 1 [::o 17] := copy_field choices phase te s (78180%num) (78181%num) _ _ E78168 H78169 Logic.eq_refl.
 have H78166 : field te s (78178%num) 1 [::o 17] := copy_field choices phase te s (78178%num) (78180%num) _ _ E78166 H78168 Logic.eq_refl.
 have H78163 : field te s (78175%num) 2 [::o 17;o 18] := glue choices phase te s (78175%num) (78179%num) (78178%num) _ _ _ _ E78163 H78167 H78166 Logic.eq_refl Logic.eq_refl.
 have H78165 : field te s (78177%num) 2 [::o 15;o 16] := cut_field choices phase te s (78177%num) (78230%num) _ _ 16 15 E78165 H78218.
 have H78164 : field te s (78176%num) 2 [::o 15;o 16] := copy_field choices phase te s (78176%num) (78177%num) _ _ E78164 H78165 Logic.eq_refl.
 have H78162 : field te s (78174%num) 2 [::o 15;o 16] := copy_field choices phase te s (78174%num) (78176%num) _ _ E78162 H78164 Logic.eq_refl.
 have H78150 : field te s (78162%num) 4 [::o 15;o 16;o 17;o 18] := glue choices phase te s (78162%num) (78175%num) (78174%num) _ _ _ _ E78150 H78163 H78162 Logic.eq_refl Logic.eq_refl.
 have H78126 : field te s (78138%num) 7 [::o 15;o 16;o 17;o 18;o 19;o 20;o 21] := glue choices phase te s (78138%num) (78163%num) (78162%num) _ _ _ _ E78126 H78151 H78150 Logic.eq_refl Logic.eq_refl.
 have H78125 : field te s (78137%num) 49 [::o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (78137%num) (78139%num) (78138%num) _ _ _ _ E78125 H78127 H78126 Logic.eq_refl Logic.eq_refl.
 have H78185 : field te s (78197%num) 2 [::o 13;o 14] := cut_field choices phase te s (78197%num) (78230%num) _ _ 14 13 E78185 H78218.
 have H78184 : field te s (78196%num) 2 [::o 13;o 14] := copy_field choices phase te s (78196%num) (78197%num) _ _ E78184 H78185 Logic.eq_refl.
 have H78181 : field te s (78193%num) 2 [::o 13;o 14] := copy_field choices phase te s (78193%num) (78196%num) _ _ E78181 H78184 Logic.eq_refl.
 have H78183 : field te s (78195%num) 2 [::o 11;o 12] := cut_field choices phase te s (78195%num) (78230%num) _ _ 12 11 E78183 H78218.
 have H78182 : field te s (78194%num) 2 [::o 11;o 12] := copy_field choices phase te s (78194%num) (78195%num) _ _ E78182 H78183 Logic.eq_refl.
 have H78180 : field te s (78192%num) 2 [::o 11;o 12] := copy_field choices phase te s (78192%num) (78194%num) _ _ E78180 H78182 Logic.eq_refl.
 have H78177 : field te s (78189%num) 4 [::o 11;o 12;o 13;o 14] := glue choices phase te s (78189%num) (78193%num) (78192%num) _ _ _ _ E78177 H78181 H78180 Logic.eq_refl Logic.eq_refl.
 have H78179 : field te s (78191%num) 2 [::o 9;o 10] := cut_field choices phase te s (78191%num) (78230%num) _ _ 10 9 E78179 H78218.
 have H78178 : field te s (78190%num) 2 [::o 9;o 10] := copy_field choices phase te s (78190%num) (78191%num) _ _ E78178 H78179 Logic.eq_refl.
 have H78176 : field te s (78188%num) 2 [::o 9;o 10] := copy_field choices phase te s (78188%num) (78190%num) _ _ E78176 H78178 Logic.eq_refl.
 have H78175 : field te s (78187%num) 6 [::o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (78187%num) (78189%num) (78188%num) _ _ _ _ E78175 H78177 H78176 Logic.eq_refl Logic.eq_refl.
 have H78191 : field te s (78203%num) 1 [::false] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E78191 Logic.eq_refl.
 have H78193 : field te s (78205%num) 1 [::o 7] := cut_field choices phase te s (78205%num) (78230%num) _ _ 7 7 E78193 H78218.
 have H78192 : field te s (78204%num) 1 [::o 7] := copy_field choices phase te s (78204%num) (78205%num) _ _ E78192 H78193 Logic.eq_refl.
 have H78190 : field te s (78202%num) 1 [::o 7] := copy_field choices phase te s (78202%num) (78204%num) _ _ E78190 H78192 Logic.eq_refl.
 have H78187 : field te s (78199%num) 2 [::o 7;false] := glue choices phase te s (78199%num) (78203%num) (78202%num) _ _ _ _ E78187 H78191 H78190 Logic.eq_refl Logic.eq_refl.
 have H78189 : field te s (78201%num) 1 [::o 6] := cut_field choices phase te s (78201%num) (78230%num) _ _ 6 6 E78189 H78218.
 have H78188 : field te s (78200%num) 1 [::o 6] := copy_field choices phase te s (78200%num) (78201%num) _ _ E78188 H78189 Logic.eq_refl.
 have H78186 : field te s (78198%num) 1 [::o 6] := copy_field choices phase te s (78198%num) (78200%num) _ _ E78186 H78188 Logic.eq_refl.
 have H78174 : field te s (78186%num) 3 [::o 6;o 7;false] := glue choices phase te s (78186%num) (78199%num) (78198%num) _ _ _ _ E78174 H78187 H78186 Logic.eq_refl Logic.eq_refl.
 have H78173 : field te s (78185%num) 9 [::o 6;o 7;false;o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (78185%num) (78187%num) (78186%num) _ _ _ _ E78173 H78175 H78174 Logic.eq_refl Logic.eq_refl.
 have H78201 : field te s (78213%num) 1 [::true] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E78201 Logic.eq_refl.
 have H78203 : field te s (78215%num) 1 [::o 4] := cut_field choices phase te s (78215%num) (78230%num) _ _ 4 4 E78203 H78218.
 have H78202 : field te s (78214%num) 1 [::o 4] := copy_field choices phase te s (78214%num) (78215%num) _ _ E78202 H78203 Logic.eq_refl.
 have H78200 : field te s (78212%num) 1 [::o 4] := copy_field choices phase te s (78212%num) (78214%num) _ _ E78200 H78202 Logic.eq_refl.
 have H78197 : field te s (78209%num) 2 [::o 4;true] := glue choices phase te s (78209%num) (78213%num) (78212%num) _ _ _ _ E78197 H78201 H78200 Logic.eq_refl Logic.eq_refl.
 have H78199 : field te s (78211%num) 1 [::o 3] := cut_field choices phase te s (78211%num) (78230%num) _ _ 3 3 E78199 H78218.
 have H78198 : field te s (78210%num) 1 [::o 3] := copy_field choices phase te s (78210%num) (78211%num) _ _ E78198 H78199 Logic.eq_refl.
 have H78196 : field te s (78208%num) 1 [::o 3] := copy_field choices phase te s (78208%num) (78210%num) _ _ E78196 H78198 Logic.eq_refl.
 have H78195 : field te s (78207%num) 3 [::o 3;o 4;true] := glue choices phase te s (78207%num) (78209%num) (78208%num) _ _ _ _ E78195 H78197 H78196 Logic.eq_refl Logic.eq_refl.
 have H78214 : field te s (78226%num) 1 [::o 2] := cut_field choices phase te s (78226%num) (78230%num) _ _ 2 2 E78214 H78218.
 have H78213 : field te s (78225%num) 1 [::o 2] := copy_field choices phase te s (78225%num) (78226%num) _ _ E78213 H78214 Logic.eq_refl.
 have H78209 : field te s (78221%num) 1 [::o 2] := copy_field choices phase te s (78221%num) (78225%num) _ _ E78209 H78213 Logic.eq_refl.
 have H78219 : field te s (78231%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (78231%num) (76599%num) _ _ E78219 H76587 Logic.eq_refl.
 have H78212 : field te s (78224%num) 1 [::o 5] := cut_field choices phase te s (78224%num) (78231%num) _ _ 5 5 E78212 H78219.
 have H78211 : field te s (78223%num) 1 [::o 5] := copy_field choices phase te s (78223%num) (78224%num) _ _ E78211 H78212 Logic.eq_refl.
 have H78210 : field te s (78222%num) 1 [::o 5] := copy_field choices phase te s (78222%num) (78223%num) _ _ E78210 H78211 Logic.eq_refl.
 have H78208 : field te s (78220%num) 1 [::o 5] := copy_field choices phase te s (78220%num) (78222%num) _ _ E78208 H78210 Logic.eq_refl.
 have H78205 : field te s (78217%num) 2 [::o 5;o 2] := glue choices phase te s (78217%num) (78221%num) (78220%num) _ _ _ _ E78205 H78209 H78208 Logic.eq_refl Logic.eq_refl.
 have H78207 : field te s (78219%num) 1 [::o 0] := cut_field choices phase te s (78219%num) (78230%num) _ _ 0 0 E78207 H78218.
 have H78206 : field te s (78218%num) 1 [::o 0] := copy_field choices phase te s (78218%num) (78219%num) _ _ E78206 H78207 Logic.eq_refl.
 have H78204 : field te s (78216%num) 1 [::o 0] := copy_field choices phase te s (78216%num) (78218%num) _ _ E78204 H78206 Logic.eq_refl.
 have H78194 : field te s (78206%num) 3 [::o 0;o 5;o 2] := glue choices phase te s (78206%num) (78217%num) (78216%num) _ _ _ _ E78194 H78205 H78204 Logic.eq_refl Logic.eq_refl.
 have H78172 : field te s (78184%num) 6 [::o 0;o 5;o 2;o 3;o 4;true] := glue choices phase te s (78184%num) (78207%num) (78206%num) _ _ _ _ E78172 H78195 H78194 Logic.eq_refl Logic.eq_refl.
 have H78124 : field te s (78136%num) 15 [::o 0;o 5;o 2;o 3;o 4;true;o 6;o 7;false;o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (78136%num) (78185%num) (78184%num) _ _ _ _ E78124 H78173 H78172 Logic.eq_refl Logic.eq_refl.
 have H78121 : field te s (78133%num) 64 [::o 0;o 5;o 2;o 3;o 4;true;o 6;o 7;false;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (78133%num) (78137%num) (78136%num) _ _ _ _ E78121 H78125 H78124 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H78121).
Qed.
Definition nodes78223 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_20991;
 lo_module_0_stmt_21015;
 lo_module_0_stmt_21075;
 lo_module_0_stmt_21076;
 lo_module_0_stmt_21014;
 lo_module_0_stmt_21077;
 lo_module_0_stmt_21078;
 lo_module_0_stmt_21079;
 lo_module_0_stmt_21013;
 lo_module_0_stmt_21080;
 lo_module_0_stmt_21081;
 lo_module_0_stmt_21082;
 lo_module_0_stmt_21012;
 lo_module_0_stmt_21067;
 lo_module_0_stmt_21068;
 lo_module_0_stmt_21011;
 lo_module_0_stmt_21069;
 lo_module_0_stmt_21070;
 lo_module_0_stmt_21071;
 lo_module_0_stmt_21010;
 lo_module_0_stmt_21072;
 lo_module_0_stmt_21073;
 lo_module_0_stmt_21074;
 lo_module_0_stmt_21083;
 lo_module_0_stmt_21009;
 lo_module_0_stmt_21058;
 lo_module_0_stmt_21059;
 lo_module_0_stmt_21008;
 lo_module_0_stmt_21060;
 lo_module_0_stmt_21061;
 lo_module_0_stmt_21062;
 lo_module_0_stmt_21007;
 lo_module_0_stmt_21063;
 lo_module_0_stmt_21064;
 lo_module_0_stmt_21065;
 lo_module_0_stmt_21006;
 lo_module_0_stmt_21050;
 lo_module_0_stmt_21051;
 lo_module_0_stmt_21005;
 lo_module_0_stmt_21052;
 lo_module_0_stmt_21053;
 lo_module_0_stmt_21054;
 lo_module_0_stmt_21004;
 lo_module_0_stmt_21055;
 lo_module_0_stmt_21056;
 lo_module_0_stmt_21057;
 lo_module_0_stmt_21066;
 lo_module_0_stmt_21084;
 lo_module_0_stmt_21003;
 lo_module_0_stmt_21041;
 lo_module_0_stmt_21042;
 lo_module_0_stmt_21043;
 lo_module_0_stmt_21044;
 lo_module_0_stmt_21001;
 lo_module_0_stmt_21045;
 lo_module_0_stmt_21046;
 lo_module_0_stmt_21047;
 lo_module_0_stmt_21000;
 lo_module_0_stmt_21034;
 lo_module_0_stmt_21035;
 lo_module_0_stmt_21036;
 lo_module_0_stmt_21037;
 lo_module_0_stmt_20998;
 lo_module_0_stmt_21038;
 lo_module_0_stmt_21039;
 lo_module_0_stmt_21040;
 lo_module_0_stmt_21048;
 lo_module_0_stmt_20997;
 lo_module_0_stmt_21024;
 lo_module_0_stmt_21025;
 lo_module_0_stmt_20996;
 lo_module_0_stmt_21026;
 lo_module_0_stmt_21027;
 lo_module_0_stmt_21028;
 lo_module_0_stmt_20966;
 lo_module_0_stmt_20974;
 lo_module_0_stmt_21029;
 lo_module_0_stmt_21030;
 lo_module_0_stmt_21031;
 lo_module_0_stmt_21032;
 lo_module_0_stmt_20994;
 lo_module_0_stmt_21016;
 lo_module_0_stmt_21017;
 lo_module_0_stmt_20993;
 lo_module_0_stmt_21018;
 lo_module_0_stmt_21019;
 lo_module_0_stmt_21020;
 lo_module_0_stmt_20992;
 lo_module_0_stmt_21021;
 lo_module_0_stmt_21022;
 lo_module_0_stmt_21023;
 lo_module_0_stmt_21033;
 lo_module_0_stmt_21049;
 lo_module_0_stmt_21085].
Lemma eval78223 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes78223 ->
 (Store.acc (78235%num) s) = mret (Store.acc (76599%num) s).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E78318 E].
 destruct E as [E78242 E].
 destruct E as [E78241 E].
 destruct E as [E78238 E].
 destruct E as [E78240 E].
 destruct E as [E78239 E].
 destruct E as [E78237 E].
 destruct E as [E78234 E].
 destruct E as [E78236 E].
 destruct E as [E78235 E].
 destruct E as [E78233 E].
 destruct E as [E78232 E].
 destruct E as [E78252 E].
 destruct E as [E78251 E].
 destruct E as [E78248 E].
 destruct E as [E78250 E].
 destruct E as [E78249 E].
 destruct E as [E78247 E].
 destruct E as [E78244 E].
 destruct E as [E78246 E].
 destruct E as [E78245 E].
 destruct E as [E78243 E].
 destruct E as [E78231 E].
 destruct E as [E78230 E].
 destruct E as [E78264 E].
 destruct E as [E78263 E].
 destruct E as [E78260 E].
 destruct E as [E78262 E].
 destruct E as [E78261 E].
 destruct E as [E78259 E].
 destruct E as [E78256 E].
 destruct E as [E78258 E].
 destruct E as [E78257 E].
 destruct E as [E78255 E].
 destruct E as [E78254 E].
 destruct E as [E78274 E].
 destruct E as [E78273 E].
 destruct E as [E78270 E].
 destruct E as [E78272 E].
 destruct E as [E78271 E].
 destruct E as [E78269 E].
 destruct E as [E78266 E].
 destruct E as [E78268 E].
 destruct E as [E78267 E].
 destruct E as [E78265 E].
 destruct E as [E78253 E].
 destruct E as [E78229 E].
 destruct E as [E78228 E].
 destruct E as [E78286 E].
 destruct E as [E78285 E].
 destruct E as [E78284 E].
 destruct E as [E78283 E].
 destruct E as [E78280 E].
 destruct E as [E78282 E].
 destruct E as [E78281 E].
 destruct E as [E78279 E].
 destruct E as [E78278 E].
 destruct E as [E78294 E].
 destruct E as [E78293 E].
 destruct E as [E78292 E].
 destruct E as [E78291 E].
 destruct E as [E78288 E].
 destruct E as [E78290 E].
 destruct E as [E78289 E].
 destruct E as [E78287 E].
 destruct E as [E78277 E].
 destruct E as [E78276 E].
 destruct E as [E78307 E].
 destruct E as [E78306 E].
 destruct E as [E78303 E].
 destruct E as [E78305 E].
 destruct E as [E78304 E].
 destruct E as [E78302 E].
 destruct E as [E78298 E].
 destruct E as [E78319 E].
 destruct E as [E78301 E].
 destruct E as [E78300 E].
 destruct E as [E78299 E].
 destruct E as [E78297 E].
 destruct E as [E78296 E].
 destruct E as [E78317 E].
 destruct E as [E78316 E].
 destruct E as [E78313 E].
 destruct E as [E78315 E].
 destruct E as [E78314 E].
 destruct E as [E78312 E].
 destruct E as [E78309 E].
 destruct E as [E78311 E].
 destruct E as [E78310 E].
 destruct E as [E78308 E].
 destruct E as [E78295 E].
 destruct E as [E78275 E].
 destruct E as [E78227 E].
 destruct E as [E78223 E].
 have H76587 := input te s (76599%num) 64 T76587 W76587.
 pose o := nth false (Store.acc (76599%num) s).
 have H78318 : field te s (78330%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (78330%num) (76599%num) _ _ E78318 H76587 Logic.eq_refl.
 have H78242 : field te s (78254%num) 1 [::o 63] := cut_field choices phase te s (78254%num) (78330%num) _ _ 63 63 E78242 H78318.
 have H78241 : field te s (78253%num) 1 [::o 63] := copy_field choices phase te s (78253%num) (78254%num) _ _ E78241 H78242 Logic.eq_refl.
 have H78238 : field te s (78250%num) 1 [::o 63] := copy_field choices phase te s (78250%num) (78253%num) _ _ E78238 H78241 Logic.eq_refl.
 have H78240 : field te s (78252%num) 27 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (78252%num) (78330%num) _ _ 62 36 E78240 H78318.
 have H78239 : field te s (78251%num) 27 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (78251%num) (78252%num) _ _ E78239 H78240 Logic.eq_refl.
 have H78237 : field te s (78249%num) 27 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (78249%num) (78251%num) _ _ E78237 H78239 Logic.eq_refl.
 have H78234 : field te s (78246%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (78246%num) (78250%num) (78249%num) _ _ _ _ E78234 H78238 H78237 Logic.eq_refl Logic.eq_refl.
 have H78236 : field te s (78248%num) 2 [::o 34;o 35] := cut_field choices phase te s (78248%num) (78330%num) _ _ 35 34 E78236 H78318.
 have H78235 : field te s (78247%num) 2 [::o 34;o 35] := copy_field choices phase te s (78247%num) (78248%num) _ _ E78235 H78236 Logic.eq_refl.
 have H78233 : field te s (78245%num) 2 [::o 34;o 35] := copy_field choices phase te s (78245%num) (78247%num) _ _ E78233 H78235 Logic.eq_refl.
 have H78232 : field te s (78244%num) 30 [::o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (78244%num) (78246%num) (78245%num) _ _ _ _ E78232 H78234 H78233 Logic.eq_refl Logic.eq_refl.
 have H78252 : field te s (78264%num) 2 [::o 32;o 33] := cut_field choices phase te s (78264%num) (78330%num) _ _ 33 32 E78252 H78318.
 have H78251 : field te s (78263%num) 2 [::o 32;o 33] := copy_field choices phase te s (78263%num) (78264%num) _ _ E78251 H78252 Logic.eq_refl.
 have H78248 : field te s (78260%num) 2 [::o 32;o 33] := copy_field choices phase te s (78260%num) (78263%num) _ _ E78248 H78251 Logic.eq_refl.
 have H78250 : field te s (78262%num) 9 [::o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (78262%num) (78330%num) _ _ 31 23 E78250 H78318.
 have H78249 : field te s (78261%num) 9 [::o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (78261%num) (78262%num) _ _ E78249 H78250 Logic.eq_refl.
 have H78247 : field te s (78259%num) 9 [::o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (78259%num) (78261%num) _ _ E78247 H78249 Logic.eq_refl.
 have H78244 : field te s (78256%num) 11 [::o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33] := glue choices phase te s (78256%num) (78260%num) (78259%num) _ _ _ _ E78244 H78248 H78247 Logic.eq_refl Logic.eq_refl.
 have H78246 : field te s (78258%num) 1 [::o 22] := cut_field choices phase te s (78258%num) (78330%num) _ _ 22 22 E78246 H78318.
 have H78245 : field te s (78257%num) 1 [::o 22] := copy_field choices phase te s (78257%num) (78258%num) _ _ E78245 H78246 Logic.eq_refl.
 have H78243 : field te s (78255%num) 1 [::o 22] := copy_field choices phase te s (78255%num) (78257%num) _ _ E78243 H78245 Logic.eq_refl.
 have H78231 : field te s (78243%num) 12 [::o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33] := glue choices phase te s (78243%num) (78256%num) (78255%num) _ _ _ _ E78231 H78244 H78243 Logic.eq_refl Logic.eq_refl.
 have H78230 : field te s (78242%num) 42 [::o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (78242%num) (78244%num) (78243%num) _ _ _ _ E78230 H78232 H78231 Logic.eq_refl Logic.eq_refl.
 have H78264 : field te s (78276%num) 1 [::o 21] := cut_field choices phase te s (78276%num) (78330%num) _ _ 21 21 E78264 H78318.
 have H78263 : field te s (78275%num) 1 [::o 21] := copy_field choices phase te s (78275%num) (78276%num) _ _ E78263 H78264 Logic.eq_refl.
 have H78260 : field te s (78272%num) 1 [::o 21] := copy_field choices phase te s (78272%num) (78275%num) _ _ E78260 H78263 Logic.eq_refl.
 have H78262 : field te s (78274%num) 1 [::o 20] := cut_field choices phase te s (78274%num) (78330%num) _ _ 20 20 E78262 H78318.
 have H78261 : field te s (78273%num) 1 [::o 20] := copy_field choices phase te s (78273%num) (78274%num) _ _ E78261 H78262 Logic.eq_refl.
 have H78259 : field te s (78271%num) 1 [::o 20] := copy_field choices phase te s (78271%num) (78273%num) _ _ E78259 H78261 Logic.eq_refl.
 have H78256 : field te s (78268%num) 2 [::o 20;o 21] := glue choices phase te s (78268%num) (78272%num) (78271%num) _ _ _ _ E78256 H78260 H78259 Logic.eq_refl Logic.eq_refl.
 have H78258 : field te s (78270%num) 1 [::o 19] := cut_field choices phase te s (78270%num) (78330%num) _ _ 19 19 E78258 H78318.
 have H78257 : field te s (78269%num) 1 [::o 19] := copy_field choices phase te s (78269%num) (78270%num) _ _ E78257 H78258 Logic.eq_refl.
 have H78255 : field te s (78267%num) 1 [::o 19] := copy_field choices phase te s (78267%num) (78269%num) _ _ E78255 H78257 Logic.eq_refl.
 have H78254 : field te s (78266%num) 3 [::o 19;o 20;o 21] := glue choices phase te s (78266%num) (78268%num) (78267%num) _ _ _ _ E78254 H78256 H78255 Logic.eq_refl Logic.eq_refl.
 have H78274 : field te s (78286%num) 1 [::o 18] := cut_field choices phase te s (78286%num) (78330%num) _ _ 18 18 E78274 H78318.
 have H78273 : field te s (78285%num) 1 [::o 18] := copy_field choices phase te s (78285%num) (78286%num) _ _ E78273 H78274 Logic.eq_refl.
 have H78270 : field te s (78282%num) 1 [::o 18] := copy_field choices phase te s (78282%num) (78285%num) _ _ E78270 H78273 Logic.eq_refl.
 have H78272 : field te s (78284%num) 1 [::o 17] := cut_field choices phase te s (78284%num) (78330%num) _ _ 17 17 E78272 H78318.
 have H78271 : field te s (78283%num) 1 [::o 17] := copy_field choices phase te s (78283%num) (78284%num) _ _ E78271 H78272 Logic.eq_refl.
 have H78269 : field te s (78281%num) 1 [::o 17] := copy_field choices phase te s (78281%num) (78283%num) _ _ E78269 H78271 Logic.eq_refl.
 have H78266 : field te s (78278%num) 2 [::o 17;o 18] := glue choices phase te s (78278%num) (78282%num) (78281%num) _ _ _ _ E78266 H78270 H78269 Logic.eq_refl Logic.eq_refl.
 have H78268 : field te s (78280%num) 2 [::o 15;o 16] := cut_field choices phase te s (78280%num) (78330%num) _ _ 16 15 E78268 H78318.
 have H78267 : field te s (78279%num) 2 [::o 15;o 16] := copy_field choices phase te s (78279%num) (78280%num) _ _ E78267 H78268 Logic.eq_refl.
 have H78265 : field te s (78277%num) 2 [::o 15;o 16] := copy_field choices phase te s (78277%num) (78279%num) _ _ E78265 H78267 Logic.eq_refl.
 have H78253 : field te s (78265%num) 4 [::o 15;o 16;o 17;o 18] := glue choices phase te s (78265%num) (78278%num) (78277%num) _ _ _ _ E78253 H78266 H78265 Logic.eq_refl Logic.eq_refl.
 have H78229 : field te s (78241%num) 7 [::o 15;o 16;o 17;o 18;o 19;o 20;o 21] := glue choices phase te s (78241%num) (78266%num) (78265%num) _ _ _ _ E78229 H78254 H78253 Logic.eq_refl Logic.eq_refl.
 have H78228 : field te s (78240%num) 49 [::o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (78240%num) (78242%num) (78241%num) _ _ _ _ E78228 H78230 H78229 Logic.eq_refl Logic.eq_refl.
 have H78286 : field te s (78298%num) 2 [::o 13;o 14] := cut_field choices phase te s (78298%num) (78330%num) _ _ 14 13 E78286 H78318.
 have H78285 : field te s (78297%num) 2 [::o 13;o 14] := copy_field choices phase te s (78297%num) (78298%num) _ _ E78285 H78286 Logic.eq_refl.
 have H78284 : field te s (78296%num) 2 [::o 13;o 14] := copy_field choices phase te s (78296%num) (78297%num) _ _ E78284 H78285 Logic.eq_refl.
 have H78283 : field te s (78295%num) 2 [::false;false] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E78283 Logic.eq_refl.
 have H78280 : field te s (78292%num) 4 [::false;false;o 13;o 14] := glue choices phase te s (78292%num) (78296%num) (78295%num) _ _ _ _ E78280 H78284 H78283 Logic.eq_refl Logic.eq_refl.
 have H78282 : field te s (78294%num) 2 [::o 9;o 10] := cut_field choices phase te s (78294%num) (78330%num) _ _ 10 9 E78282 H78318.
 have H78281 : field te s (78293%num) 2 [::o 9;o 10] := copy_field choices phase te s (78293%num) (78294%num) _ _ E78281 H78282 Logic.eq_refl.
 have H78279 : field te s (78291%num) 2 [::o 9;o 10] := copy_field choices phase te s (78291%num) (78293%num) _ _ E78279 H78281 Logic.eq_refl.
 have H78278 : field te s (78290%num) 6 [::o 9;o 10;false;false;o 13;o 14] := glue choices phase te s (78290%num) (78292%num) (78291%num) _ _ _ _ E78278 H78280 H78279 Logic.eq_refl Logic.eq_refl.
 have H78294 : field te s (78306%num) 1 [::o 8] := cut_field choices phase te s (78306%num) (78330%num) _ _ 8 8 E78294 H78318.
 have H78293 : field te s (78305%num) 1 [::o 8] := copy_field choices phase te s (78305%num) (78306%num) _ _ E78293 H78294 Logic.eq_refl.
 have H78292 : field te s (78304%num) 1 [::o 8] := copy_field choices phase te s (78304%num) (78305%num) _ _ E78292 H78293 Logic.eq_refl.
 have H78291 : field te s (78303%num) 1 [::true] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E78291 Logic.eq_refl.
 have H78288 : field te s (78300%num) 2 [::true;o 8] := glue choices phase te s (78300%num) (78304%num) (78303%num) _ _ _ _ E78288 H78292 H78291 Logic.eq_refl Logic.eq_refl.
 have H78290 : field te s (78302%num) 1 [::o 6] := cut_field choices phase te s (78302%num) (78330%num) _ _ 6 6 E78290 H78318.
 have H78289 : field te s (78301%num) 1 [::o 6] := copy_field choices phase te s (78301%num) (78302%num) _ _ E78289 H78290 Logic.eq_refl.
 have H78287 : field te s (78299%num) 1 [::o 6] := copy_field choices phase te s (78299%num) (78301%num) _ _ E78287 H78289 Logic.eq_refl.
 have H78277 : field te s (78289%num) 3 [::o 6;true;o 8] := glue choices phase te s (78289%num) (78300%num) (78299%num) _ _ _ _ E78277 H78288 H78287 Logic.eq_refl Logic.eq_refl.
 have H78276 : field te s (78288%num) 9 [::o 6;true;o 8;o 9;o 10;false;false;o 13;o 14] := glue choices phase te s (78288%num) (78290%num) (78289%num) _ _ _ _ E78276 H78278 H78277 Logic.eq_refl Logic.eq_refl.
 have H78307 : field te s (78319%num) 1 [::o 5] := cut_field choices phase te s (78319%num) (78330%num) _ _ 5 5 E78307 H78318.
 have H78306 : field te s (78318%num) 1 [::o 5] := copy_field choices phase te s (78318%num) (78319%num) _ _ E78306 H78307 Logic.eq_refl.
 have H78303 : field te s (78315%num) 1 [::o 5] := copy_field choices phase te s (78315%num) (78318%num) _ _ E78303 H78306 Logic.eq_refl.
 have H78305 : field te s (78317%num) 1 [::o 4] := cut_field choices phase te s (78317%num) (78330%num) _ _ 4 4 E78305 H78318.
 have H78304 : field te s (78316%num) 1 [::o 4] := copy_field choices phase te s (78316%num) (78317%num) _ _ E78304 H78305 Logic.eq_refl.
 have H78302 : field te s (78314%num) 1 [::o 4] := copy_field choices phase te s (78314%num) (78316%num) _ _ E78302 H78304 Logic.eq_refl.
 have H78298 : field te s (78310%num) 2 [::o 4;o 5] := glue choices phase te s (78310%num) (78315%num) (78314%num) _ _ _ _ E78298 H78303 H78302 Logic.eq_refl Logic.eq_refl.
 have H78319 : field te s (78331%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (78331%num) (76599%num) _ _ E78319 H76587 Logic.eq_refl.
 have H78301 : field te s (78313%num) 1 [::o 7] := cut_field choices phase te s (78313%num) (78331%num) _ _ 7 7 E78301 H78319.
 have H78300 : field te s (78312%num) 1 [::o 7] := copy_field choices phase te s (78312%num) (78313%num) _ _ E78300 H78301 Logic.eq_refl.
 have H78299 : field te s (78311%num) 1 [::o 7] := copy_field choices phase te s (78311%num) (78312%num) _ _ E78299 H78300 Logic.eq_refl.
 have H78297 : field te s (78309%num) 1 [::o 7] := copy_field choices phase te s (78309%num) (78311%num) _ _ E78297 H78299 Logic.eq_refl.
 have H78296 : field te s (78308%num) 3 [::o 7;o 4;o 5] := glue choices phase te s (78308%num) (78310%num) (78309%num) _ _ _ _ E78296 H78298 H78297 Logic.eq_refl Logic.eq_refl.
 have H78317 : field te s (78329%num) 1 [::o 2] := cut_field choices phase te s (78329%num) (78330%num) _ _ 2 2 E78317 H78318.
 have H78316 : field te s (78328%num) 1 [::o 2] := copy_field choices phase te s (78328%num) (78329%num) _ _ E78316 H78317 Logic.eq_refl.
 have H78313 : field te s (78325%num) 1 [::o 2] := copy_field choices phase te s (78325%num) (78328%num) _ _ E78313 H78316 Logic.eq_refl.
 have H78315 : field te s (78327%num) 1 [::o 1] := cut_field choices phase te s (78327%num) (78330%num) _ _ 1 1 E78315 H78318.
 have H78314 : field te s (78326%num) 1 [::o 1] := copy_field choices phase te s (78326%num) (78327%num) _ _ E78314 H78315 Logic.eq_refl.
 have H78312 : field te s (78324%num) 1 [::o 1] := copy_field choices phase te s (78324%num) (78326%num) _ _ E78312 H78314 Logic.eq_refl.
 have H78309 : field te s (78321%num) 2 [::o 1;o 2] := glue choices phase te s (78321%num) (78325%num) (78324%num) _ _ _ _ E78309 H78313 H78312 Logic.eq_refl Logic.eq_refl.
 have H78311 : field te s (78323%num) 1 [::o 0] := cut_field choices phase te s (78323%num) (78330%num) _ _ 0 0 E78311 H78318.
 have H78310 : field te s (78322%num) 1 [::o 0] := copy_field choices phase te s (78322%num) (78323%num) _ _ E78310 H78311 Logic.eq_refl.
 have H78308 : field te s (78320%num) 1 [::o 0] := copy_field choices phase te s (78320%num) (78322%num) _ _ E78308 H78310 Logic.eq_refl.
 have H78295 : field te s (78307%num) 3 [::o 0;o 1;o 2] := glue choices phase te s (78307%num) (78321%num) (78320%num) _ _ _ _ E78295 H78309 H78308 Logic.eq_refl Logic.eq_refl.
 have H78275 : field te s (78287%num) 6 [::o 0;o 1;o 2;o 7;o 4;o 5] := glue choices phase te s (78287%num) (78308%num) (78307%num) _ _ _ _ E78275 H78296 H78295 Logic.eq_refl Logic.eq_refl.
 have H78227 : field te s (78239%num) 15 [::o 0;o 1;o 2;o 7;o 4;o 5;o 6;true;o 8;o 9;o 10;false;false;o 13;o 14] := glue choices phase te s (78239%num) (78288%num) (78287%num) _ _ _ _ E78227 H78276 H78275 Logic.eq_refl Logic.eq_refl.
 have H78223 : field te s (78235%num) 64 [::o 0;o 1;o 2;o 7;o 4;o 5;o 6;true;o 8;o 9;o 10;false;false;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (78235%num) (78240%num) (78239%num) _ _ _ _ E78223 H78228 H78227 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H78223).
Qed.
Definition nodes79148 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_20056;
 lo_module_0_stmt_20057;
 lo_module_0_stmt_20058;
 lo_module_0_stmt_20059;
 lo_module_0_stmt_20060;
 lo_module_0_stmt_20072;
 lo_module_0_stmt_20085;
 lo_module_0_stmt_20086;
 lo_module_0_stmt_20087;
 lo_module_0_stmt_20088;
 lo_module_0_stmt_20089].
Lemma eval79148 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes79148 ->
 (Store.acc (79160%num) s) = recompute (writeS (Store.acc (76599%num) s) (Store.acc (78921%num) s)).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E79158 E].
 destruct E as [E79159 E].
 destruct E as [E79157 E].
 destruct E as [E79152 E].
 destruct E as [E79156 E].
 destruct E as [E79155 E].
 destruct E as [E79154 E].
 destruct E as [E79153 E].
 destruct E as [E79151 E].
 destruct E as [E79150 E].
 destruct E as [E79148 E].
 have [T79159 V79159] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E79159 Logic.eq_refl.
 have A79157 := band_wire choices phase te s (79169%num) (76599%num) (79171%num) 20 _ E79157 T76587 T79159 V79159 Logic.eq_refl.
 have A79158 := band_literal choices phase te s (79170%num) (78921%num) 20 _ E79158 T78909 Logic.eq_refl.
 have A79152 := join choices phase te s (79164%num) (79170%num) (79169%num) _ _ E79152 A79158 A79157.
 pose merged := writeS (Store.acc (76599%num) s) (Store.acc (78921%num) s).
 have M : field te s (79164%num) 64 merged := A79152.
 have H79152 := expand_field te s (79164%num) 64 merged M (size_union _ _).
 pose o := nth false merged.
 have H79156 : field te s (79168%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (79168%num) (79164%num) _ _ E79156 H79152 Logic.eq_refl.
 have H79155 : field te s (79167%num) 2 [::o 13;o 14] := cut_field choices phase te s (79167%num) (79168%num) _ _ 14 13 E79155 H79156.
 have H79154 : field te s (79166%num) 2 [::o 13;o 14] := copy_field choices phase te s (79166%num) (79167%num) _ _ E79154 H79155 Logic.eq_refl.
 have H79153 : field te s (79165%num) 2 [::o 13;o 14] := copy_field choices phase te s (79165%num) (79166%num) _ _ E79153 H79154 Logic.eq_refl.
 have H79151 : field te s (79163%num) 1 [::sd o].
 { have A := CSRPortDecode.CSRPortDecode.right choices phase te s (79163%num) (79165%num) 2 2 [::true;true] (Bcomp Beq) E79151 (proj1 H79153).
   rewrite (proj2 H79153) in A. split; first exact (proj1 E79151). exact A. }
 have H79150 : field te s (79162%num) 63 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (79162%num) (79164%num) _ _ 62 0 E79150 H79152.
 have H79148 : field te s (79160%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;sd o] := glue choices phase te s (79160%num) (79163%num) (79162%num) _ _ _ _ E79148 H79151 H79150 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H79148).
Qed.
Print Assumptions eval79148.
End CSRPortStatusReturns.
