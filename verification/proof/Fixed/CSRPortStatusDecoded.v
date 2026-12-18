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
Module CSRPortStatusDecoded.
Definition nodes41720 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_61846;
 lo_module_0_stmt_61847;
 lo_module_0_stmt_61848;
 lo_module_0_stmt_61849;
 lo_module_0_stmt_61850;
 lo_module_0_stmt_61851;
 lo_module_0_stmt_61852;
 lo_module_0_stmt_61853;
 lo_module_0_stmt_61854;
 lo_module_0_stmt_61855;
 lo_module_0_stmt_61856;
 lo_module_0_stmt_61857;
 lo_module_0_stmt_61858;
 lo_module_0_stmt_61859;
 lo_module_0_stmt_61860;
 lo_module_0_stmt_61861;
 lo_module_0_stmt_61862;
 lo_module_0_stmt_61863;
 lo_module_0_stmt_61864;
 lo_module_0_stmt_61865;
 lo_module_0_stmt_61866;
 lo_module_0_stmt_61867;
 lo_module_0_stmt_61868;
 lo_module_0_stmt_61869;
 lo_module_0_stmt_61870;
 lo_module_0_stmt_61871;
 lo_module_0_stmt_61872;
 lo_module_0_stmt_61873;
 lo_module_0_stmt_61874;
 lo_module_0_stmt_61875;
 lo_module_0_stmt_61876;
 lo_module_0_stmt_61877;
 lo_module_0_stmt_61878;
 lo_module_0_stmt_61879;
 lo_module_0_stmt_61880;
 lo_module_0_stmt_61881;
 lo_module_0_stmt_61882;
 lo_module_0_stmt_61883;
 lo_module_0_stmt_61884;
 lo_module_0_stmt_61885;
 lo_module_0_stmt_61886;
 lo_module_0_stmt_61887;
 lo_module_0_stmt_61888;
 lo_module_0_stmt_61889;
 lo_module_0_stmt_61890;
 lo_module_0_stmt_61891;
 lo_module_0_stmt_61892;
 lo_module_0_stmt_61893;
 lo_module_0_stmt_61894;
 lo_module_0_stmt_61895;
 lo_module_0_stmt_61896;
 lo_module_0_stmt_61897;
 lo_module_0_stmt_61898;
 lo_module_0_stmt_61899;
 lo_module_0_stmt_61900;
 lo_module_0_stmt_61901;
 lo_module_0_stmt_61902;
 lo_module_0_stmt_61903;
 lo_module_0_stmt_61904;
 lo_module_0_stmt_61905;
 lo_module_0_stmt_61906;
 lo_module_0_stmt_61907;
 lo_module_0_stmt_61908;
 lo_module_0_stmt_61909;
 lo_module_0_stmt_61910;
 lo_module_0_stmt_61911;
 lo_module_0_stmt_61912;
 lo_module_0_stmt_61913;
 lo_module_0_stmt_61914;
 lo_module_0_stmt_61915;
 lo_module_0_stmt_61916;
 lo_module_0_stmt_61917;
 lo_module_0_stmt_61918;
 lo_module_0_stmt_61919;
 lo_module_0_stmt_61920;
 lo_module_0_stmt_61921;
 lo_module_0_stmt_61922;
 lo_module_0_stmt_61923;
 lo_module_0_stmt_61924;
 lo_module_0_stmt_61925;
 lo_module_0_stmt_61926;
 lo_module_0_stmt_61927;
 lo_module_0_stmt_61928;
 lo_module_0_stmt_61929;
 lo_module_0_stmt_61930;
 lo_module_0_stmt_61931;
 lo_module_0_stmt_61932;
 lo_module_0_stmt_61933;
 lo_module_0_stmt_61934;
 lo_module_0_stmt_61935;
 lo_module_0_stmt_61936;
 lo_module_0_stmt_61937;
 lo_module_0_stmt_61938;
 lo_module_0_stmt_61939;
 lo_module_0_stmt_61940;
 lo_module_0_stmt_61941;
 lo_module_0_stmt_61942;
 lo_module_0_stmt_61943;
 lo_module_0_stmt_61944;
 lo_module_0_stmt_61945;
 lo_module_0_stmt_61946;
 lo_module_0_stmt_61947;
 lo_module_0_stmt_61948;
 lo_module_0_stmt_61949;
 lo_module_0_stmt_61950;
 lo_module_0_stmt_61951;
 lo_module_0_stmt_61952;
 lo_module_0_stmt_61953;
 lo_module_0_stmt_61954;
 lo_module_0_stmt_61955;
 lo_module_0_stmt_61956;
 lo_module_0_stmt_61957;
 lo_module_0_stmt_61958;
 lo_module_0_stmt_61959;
 lo_module_0_stmt_61960;
 lo_module_0_stmt_61961;
 lo_module_0_stmt_61962;
 lo_module_0_stmt_61963;
 lo_module_0_stmt_61964;
 lo_module_0_stmt_61965;
 lo_module_0_stmt_61966;
 lo_module_0_stmt_61967;
 lo_module_0_stmt_61968;
 lo_module_0_stmt_61969;
 lo_module_0_stmt_61970;
 lo_module_0_stmt_61971;
 lo_module_0_stmt_61972;
 lo_module_0_stmt_61973;
 lo_module_0_stmt_61974;
 lo_module_0_stmt_61975;
 lo_module_0_stmt_61976;
 lo_module_0_stmt_61977;
 lo_module_0_stmt_61978;
 lo_module_0_stmt_61979;
 lo_module_0_stmt_61980;
 lo_module_0_stmt_61981;
 lo_module_0_stmt_61982;
 lo_module_0_stmt_61983;
 lo_module_0_stmt_61984].
Lemma eval41720 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes41720 ->
 (Store.acc (41720%num) s) = recompute (referenceM (Store.acc (21061%num) s) (Store.acc (30765%num) s)).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E43138 E].
 destruct E as [E43137 E].
 destruct E as [E43136 E].
 destruct E as [E43135 E].
 destruct E as [E43016 E].
 destruct E as [E43134 E].
 destruct E as [E43133 E].
 destruct E as [E43050 E].
 destruct E as [E43002 E].
 destruct E as [E43132 E].
 destruct E as [E43131 E].
 destruct E as [E43128 E].
 destruct E as [E43130 E].
 destruct E as [E43129 E].
 destruct E as [E43127 E].
 destruct E as [E43124 E].
 destruct E as [E43126 E].
 destruct E as [E43125 E].
 destruct E as [E43123 E].
 destruct E as [E43116 E].
 destruct E as [E43122 E].
 destruct E as [E43121 E].
 destruct E as [E43118 E].
 destruct E as [E43120 E].
 destruct E as [E43119 E].
 destruct E as [E43117 E].
 destruct E as [E43115 E].
 destruct E as [E43100 E].
 destruct E as [E43114 E].
 destruct E as [E43113 E].
 destruct E as [E43110 E].
 destruct E as [E43112 E].
 destruct E as [E43111 E].
 destruct E as [E43109 E].
 destruct E as [E43102 E].
 destruct E as [E43108 E].
 destruct E as [E43107 E].
 destruct E as [E43104 E].
 destruct E as [E43106 E].
 destruct E as [E43105 E].
 destruct E as [E43103 E].
 destruct E as [E43101 E].
 destruct E as [E43099 E].
 destruct E as [E43068 E].
 destruct E as [E43098 E].
 destruct E as [E43097 E].
 destruct E as [E43094 E].
 destruct E as [E43096 E].
 destruct E as [E43095 E].
 destruct E as [E43093 E].
 destruct E as [E43086 E].
 destruct E as [E43092 E].
 destruct E as [E43091 E].
 destruct E as [E43088 E].
 destruct E as [E43090 E].
 destruct E as [E43089 E].
 destruct E as [E43087 E].
 destruct E as [E43085 E].
 destruct E as [E43070 E].
 destruct E as [E43084 E].
 destruct E as [E43083 E].
 destruct E as [E43080 E].
 destruct E as [E43082 E].
 destruct E as [E43081 E].
 destruct E as [E43079 E].
 destruct E as [E43072 E].
 destruct E as [E43078 E].
 destruct E as [E43077 E].
 destruct E as [E43074 E].
 destruct E as [E43076 E].
 destruct E as [E43075 E].
 destruct E as [E43073 E].
 destruct E as [E43071 E].
 destruct E as [E43069 E].
 destruct E as [E43067 E].
 destruct E as [E43005 E].
 destruct E as [E43066 E].
 destruct E as [E43065 E].
 destruct E as [E43062 E].
 destruct E as [E43064 E].
 destruct E as [E43063 E].
 destruct E as [E43061 E].
 destruct E as [E43054 E].
 destruct E as [E43060 E].
 destruct E as [E43059 E].
 destruct E as [E43056 E].
 destruct E as [E43058 E].
 destruct E as [E43057 E].
 destruct E as [E43055 E].
 destruct E as [E43053 E].
 destruct E as [E43040 E].
 destruct E as [E43052 E].
 destruct E as [E43051 E].
 destruct E as [E43049 E].
 destruct E as [E43042 E].
 destruct E as [E43048 E].
 destruct E as [E43047 E].
 destruct E as [E43044 E].
 destruct E as [E43046 E].
 destruct E as [E43045 E].
 destruct E as [E43043 E].
 destruct E as [E43041 E].
 destruct E as [E43039 E].
 destruct E as [E43007 E].
 destruct E as [E43038 E].
 destruct E as [E43037 E].
 destruct E as [E43034 E].
 destruct E as [E43036 E].
 destruct E as [E43035 E].
 destruct E as [E43033 E].
 destruct E as [E43026 E].
 destruct E as [E43032 E].
 destruct E as [E43031 E].
 destruct E as [E43028 E].
 destruct E as [E43030 E].
 destruct E as [E43029 E].
 destruct E as [E43027 E].
 destruct E as [E43025 E].
 destruct E as [E43009 E].
 destruct E as [E43024 E].
 destruct E as [E43023 E].
 destruct E as [E43020 E].
 destruct E as [E43022 E].
 destruct E as [E43021 E].
 destruct E as [E43019 E].
 destruct E as [E43011 E].
 destruct E as [E43018 E].
 destruct E as [E43017 E].
 destruct E as [E43013 E].
 destruct E as [E43015 E].
 destruct E as [E43014 E].
 destruct E as [E43012 E].
 destruct E as [E43010 E].
 destruct E as [E43008 E].
 destruct E as [E43006 E].
 destruct E as [E43004 E].
 destruct E as [E43003 E].
 destruct E as [E43001 E].
 destruct E as [E41720 E].
 have [T43138 V43138] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43138 Logic.eq_refl.
 have A43137 := band_wire choices phase te s (43137%num) (21061%num) (43138%num) 64 _ E43137 T21061 T43138 V43138 Logic.eq_refl.
 have A43136 := band_literal choices phase te s (43136%num) (30765%num) 64 _ E43136 T30765 Logic.eq_refl.
 have A43135 := join choices phase te s (43135%num) (43137%num) (43136%num) _ _ E43135 A43137 A43136.
 pose merged := referenceM (Store.acc (21061%num) s) (Store.acc (30765%num) s).
 have M : field te s (43135%num) 64 merged := A43135.
 have H43135 := expand_field te s (43135%num) 64 merged M (size_union _ _).
 pose o := nth false merged.
 have H43016 : field te s (43016%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (43016%num) (43135%num) _ _ E43016 H43135 Logic.eq_refl.
 have H43134 : field te s (43134%num) 2 [::o 13;o 14] := cut_field choices phase te s (43134%num) (43016%num) _ _ 14 13 E43134 H43016.
 have H43133 : field te s (43133%num) 2 [::o 13;o 14] := copy_field choices phase te s (43133%num) (43134%num) _ _ E43133 H43134 Logic.eq_refl.
 have H43050 : field te s (43050%num) 2 [::o 13;o 14] := copy_field choices phase te s (43050%num) (43133%num) _ _ E43050 H43133 Logic.eq_refl.
 have H43002 : field te s (43002%num) 1 [::sd o].
 { have A := CSRPortDecode.CSRPortDecode.right choices phase te s (43002%num) (43050%num) 2 2 [::true;true] (Bcomp Beq) E43002 (proj1 H43050).
   rewrite (proj2 H43050) in A. split; first exact (proj1 E43002). exact A. }
 have H43132 : field te s (43132%num) 1 [::o 63] := cut_field choices phase te s (43132%num) (43016%num) _ _ 63 63 E43132 H43016.
 have H43131 : field te s (43131%num) 1 [::o 63] := copy_field choices phase te s (43131%num) (43132%num) _ _ E43131 H43132 Logic.eq_refl.
 have H43128 : field te s (43128%num) 1 [::o 63] := copy_field choices phase te s (43128%num) (43131%num) _ _ E43128 H43131 Logic.eq_refl.
 have H43130 : field te s (43130%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (43130%num) (43016%num) _ _ 62 43 E43130 H43016.
 have H43129 : field te s (43129%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (43129%num) (43130%num) _ _ E43129 H43130 Logic.eq_refl.
 have H43127 : field te s (43127%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (43127%num) (43129%num) _ _ E43127 H43129 Logic.eq_refl.
 have H43124 : field te s (43124%num) 21 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43124%num) (43128%num) (43127%num) _ _ _ _ E43124 H43128 H43127 Logic.eq_refl Logic.eq_refl.
 have H43126 : field te s (43126%num) 1 [::o 42] := cut_field choices phase te s (43126%num) (43016%num) _ _ 42 42 E43126 H43016.
 have H43125 : field te s (43125%num) 1 [::o 42] := copy_field choices phase te s (43125%num) (43126%num) _ _ E43125 H43126 Logic.eq_refl.
 have H43123 : field te s (43123%num) 1 [::o 42] := copy_field choices phase te s (43123%num) (43125%num) _ _ E43123 H43125 Logic.eq_refl.
 have H43116 : field te s (43116%num) 22 [::o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43116%num) (43124%num) (43123%num) _ _ _ _ E43116 H43124 H43123 Logic.eq_refl Logic.eq_refl.
 have H43122 : field te s (43122%num) 1 [::o 41] := cut_field choices phase te s (43122%num) (43016%num) _ _ 41 41 E43122 H43016.
 have H43121 : field te s (43121%num) 1 [::o 41] := copy_field choices phase te s (43121%num) (43122%num) _ _ E43121 H43122 Logic.eq_refl.
 have H43118 : field te s (43118%num) 1 [::o 41] := copy_field choices phase te s (43118%num) (43121%num) _ _ E43118 H43121 Logic.eq_refl.
 have H43120 : field te s (43120%num) 1 [::o 40] := cut_field choices phase te s (43120%num) (43016%num) _ _ 40 40 E43120 H43016.
 have H43119 : field te s (43119%num) 1 [::o 40] := copy_field choices phase te s (43119%num) (43120%num) _ _ E43119 H43120 Logic.eq_refl.
 have H43117 : field te s (43117%num) 1 [::o 40] := copy_field choices phase te s (43117%num) (43119%num) _ _ E43117 H43119 Logic.eq_refl.
 have H43115 : field te s (43115%num) 2 [::o 40;o 41] := glue choices phase te s (43115%num) (43118%num) (43117%num) _ _ _ _ E43115 H43118 H43117 Logic.eq_refl Logic.eq_refl.
 have H43100 : field te s (43100%num) 24 [::o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43100%num) (43116%num) (43115%num) _ _ _ _ E43100 H43116 H43115 Logic.eq_refl Logic.eq_refl.
 have H43114 : field te s (43114%num) 1 [::o 39] := cut_field choices phase te s (43114%num) (43016%num) _ _ 39 39 E43114 H43016.
 have H43113 : field te s (43113%num) 1 [::o 39] := copy_field choices phase te s (43113%num) (43114%num) _ _ E43113 H43114 Logic.eq_refl.
 have H43110 : field te s (43110%num) 1 [::o 39] := copy_field choices phase te s (43110%num) (43113%num) _ _ E43110 H43113 Logic.eq_refl.
 have H43112 : field te s (43112%num) 1 [::o 38] := cut_field choices phase te s (43112%num) (43016%num) _ _ 38 38 E43112 H43016.
 have H43111 : field te s (43111%num) 1 [::o 38] := copy_field choices phase te s (43111%num) (43112%num) _ _ E43111 H43112 Logic.eq_refl.
 have H43109 : field te s (43109%num) 1 [::o 38] := copy_field choices phase te s (43109%num) (43111%num) _ _ E43109 H43111 Logic.eq_refl.
 have H43102 : field te s (43102%num) 2 [::o 38;o 39] := glue choices phase te s (43102%num) (43110%num) (43109%num) _ _ _ _ E43102 H43110 H43109 Logic.eq_refl Logic.eq_refl.
 have H43108 : field te s (43108%num) 1 [::o 37] := cut_field choices phase te s (43108%num) (43016%num) _ _ 37 37 E43108 H43016.
 have H43107 : field te s (43107%num) 1 [::o 37] := copy_field choices phase te s (43107%num) (43108%num) _ _ E43107 H43108 Logic.eq_refl.
 have H43104 : field te s (43104%num) 1 [::o 37] := copy_field choices phase te s (43104%num) (43107%num) _ _ E43104 H43107 Logic.eq_refl.
 have H43106 : field te s (43106%num) 1 [::o 36] := cut_field choices phase te s (43106%num) (43016%num) _ _ 36 36 E43106 H43016.
 have H43105 : field te s (43105%num) 1 [::o 36] := copy_field choices phase te s (43105%num) (43106%num) _ _ E43105 H43106 Logic.eq_refl.
 have H43103 : field te s (43103%num) 1 [::o 36] := copy_field choices phase te s (43103%num) (43105%num) _ _ E43103 H43105 Logic.eq_refl.
 have H43101 : field te s (43101%num) 2 [::o 36;o 37] := glue choices phase te s (43101%num) (43104%num) (43103%num) _ _ _ _ E43101 H43104 H43103 Logic.eq_refl Logic.eq_refl.
 have H43099 : field te s (43099%num) 4 [::o 36;o 37;o 38;o 39] := glue choices phase te s (43099%num) (43102%num) (43101%num) _ _ _ _ E43099 H43102 H43101 Logic.eq_refl Logic.eq_refl.
 have H43068 : field te s (43068%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43068%num) (43100%num) (43099%num) _ _ _ _ E43068 H43100 H43099 Logic.eq_refl Logic.eq_refl.
 have H43098 : field te s (43098%num) 2 [::o 34;o 35] := cut_field choices phase te s (43098%num) (43016%num) _ _ 35 34 E43098 H43016.
 have H43097 : field te s (43097%num) 2 [::o 34;o 35] := copy_field choices phase te s (43097%num) (43098%num) _ _ E43097 H43098 Logic.eq_refl.
 have H43094 : field te s (43094%num) 2 [::o 34;o 35] := copy_field choices phase te s (43094%num) (43097%num) _ _ E43094 H43097 Logic.eq_refl.
 have H43096 : field te s (43096%num) 2 [::o 32;o 33] := cut_field choices phase te s (43096%num) (43016%num) _ _ 33 32 E43096 H43016.
 have H43095 : field te s (43095%num) 2 [::o 32;o 33] := copy_field choices phase te s (43095%num) (43096%num) _ _ E43095 H43096 Logic.eq_refl.
 have H43093 : field te s (43093%num) 2 [::o 32;o 33] := copy_field choices phase te s (43093%num) (43095%num) _ _ E43093 H43095 Logic.eq_refl.
 have H43086 : field te s (43086%num) 4 [::o 32;o 33;o 34;o 35] := glue choices phase te s (43086%num) (43094%num) (43093%num) _ _ _ _ E43086 H43094 H43093 Logic.eq_refl Logic.eq_refl.
 have H43092 : field te s (43092%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (43092%num) (43016%num) _ _ 31 25 E43092 H43016.
 have H43091 : field te s (43091%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (43091%num) (43092%num) _ _ E43091 H43092 Logic.eq_refl.
 have H43088 : field te s (43088%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (43088%num) (43091%num) _ _ E43088 H43091 Logic.eq_refl.
 have H43090 : field te s (43090%num) 1 [::o 24] := cut_field choices phase te s (43090%num) (43016%num) _ _ 24 24 E43090 H43016.
 have H43089 : field te s (43089%num) 1 [::o 24] := copy_field choices phase te s (43089%num) (43090%num) _ _ E43089 H43090 Logic.eq_refl.
 have H43087 : field te s (43087%num) 1 [::o 24] := copy_field choices phase te s (43087%num) (43089%num) _ _ E43087 H43089 Logic.eq_refl.
 have H43085 : field te s (43085%num) 8 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := glue choices phase te s (43085%num) (43088%num) (43087%num) _ _ _ _ E43085 H43088 H43087 Logic.eq_refl Logic.eq_refl.
 have H43070 : field te s (43070%num) 12 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (43070%num) (43086%num) (43085%num) _ _ _ _ E43070 H43086 H43085 Logic.eq_refl Logic.eq_refl.
 have H43084 : field te s (43084%num) 1 [::o 23] := cut_field choices phase te s (43084%num) (43016%num) _ _ 23 23 E43084 H43016.
 have H43083 : field te s (43083%num) 1 [::o 23] := copy_field choices phase te s (43083%num) (43084%num) _ _ E43083 H43084 Logic.eq_refl.
 have H43080 : field te s (43080%num) 1 [::o 23] := copy_field choices phase te s (43080%num) (43083%num) _ _ E43080 H43083 Logic.eq_refl.
 have H43082 : field te s (43082%num) 1 [::o 22] := cut_field choices phase te s (43082%num) (43016%num) _ _ 22 22 E43082 H43016.
 have H43081 : field te s (43081%num) 1 [::o 22] := copy_field choices phase te s (43081%num) (43082%num) _ _ E43081 H43082 Logic.eq_refl.
 have H43079 : field te s (43079%num) 1 [::o 22] := copy_field choices phase te s (43079%num) (43081%num) _ _ E43079 H43081 Logic.eq_refl.
 have H43072 : field te s (43072%num) 2 [::o 22;o 23] := glue choices phase te s (43072%num) (43080%num) (43079%num) _ _ _ _ E43072 H43080 H43079 Logic.eq_refl Logic.eq_refl.
 have H43078 : field te s (43078%num) 1 [::o 21] := cut_field choices phase te s (43078%num) (43016%num) _ _ 21 21 E43078 H43016.
 have H43077 : field te s (43077%num) 1 [::o 21] := copy_field choices phase te s (43077%num) (43078%num) _ _ E43077 H43078 Logic.eq_refl.
 have H43074 : field te s (43074%num) 1 [::o 21] := copy_field choices phase te s (43074%num) (43077%num) _ _ E43074 H43077 Logic.eq_refl.
 have H43076 : field te s (43076%num) 1 [::o 20] := cut_field choices phase te s (43076%num) (43016%num) _ _ 20 20 E43076 H43016.
 have H43075 : field te s (43075%num) 1 [::o 20] := copy_field choices phase te s (43075%num) (43076%num) _ _ E43075 H43076 Logic.eq_refl.
 have H43073 : field te s (43073%num) 1 [::o 20] := copy_field choices phase te s (43073%num) (43075%num) _ _ E43073 H43075 Logic.eq_refl.
 have H43071 : field te s (43071%num) 2 [::o 20;o 21] := glue choices phase te s (43071%num) (43074%num) (43073%num) _ _ _ _ E43071 H43074 H43073 Logic.eq_refl Logic.eq_refl.
 have H43069 : field te s (43069%num) 4 [::o 20;o 21;o 22;o 23] := glue choices phase te s (43069%num) (43072%num) (43071%num) _ _ _ _ E43069 H43072 H43071 Logic.eq_refl Logic.eq_refl.
 have H43067 : field te s (43067%num) 16 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (43067%num) (43070%num) (43069%num) _ _ _ _ E43067 H43070 H43069 Logic.eq_refl Logic.eq_refl.
 have H43005 : field te s (43005%num) 44 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43005%num) (43068%num) (43067%num) _ _ _ _ E43005 H43068 H43067 Logic.eq_refl Logic.eq_refl.
 have H43066 : field te s (43066%num) 1 [::o 19] := cut_field choices phase te s (43066%num) (43016%num) _ _ 19 19 E43066 H43016.
 have H43065 : field te s (43065%num) 1 [::o 19] := copy_field choices phase te s (43065%num) (43066%num) _ _ E43065 H43066 Logic.eq_refl.
 have H43062 : field te s (43062%num) 1 [::o 19] := copy_field choices phase te s (43062%num) (43065%num) _ _ E43062 H43065 Logic.eq_refl.
 have H43064 : field te s (43064%num) 1 [::o 18] := cut_field choices phase te s (43064%num) (43016%num) _ _ 18 18 E43064 H43016.
 have H43063 : field te s (43063%num) 1 [::o 18] := copy_field choices phase te s (43063%num) (43064%num) _ _ E43063 H43064 Logic.eq_refl.
 have H43061 : field te s (43061%num) 1 [::o 18] := copy_field choices phase te s (43061%num) (43063%num) _ _ E43061 H43063 Logic.eq_refl.
 have H43054 : field te s (43054%num) 2 [::o 18;o 19] := glue choices phase te s (43054%num) (43062%num) (43061%num) _ _ _ _ E43054 H43062 H43061 Logic.eq_refl Logic.eq_refl.
 have H43060 : field te s (43060%num) 1 [::o 17] := cut_field choices phase te s (43060%num) (43016%num) _ _ 17 17 E43060 H43016.
 have H43059 : field te s (43059%num) 1 [::o 17] := copy_field choices phase te s (43059%num) (43060%num) _ _ E43059 H43060 Logic.eq_refl.
 have H43056 : field te s (43056%num) 1 [::o 17] := copy_field choices phase te s (43056%num) (43059%num) _ _ E43056 H43059 Logic.eq_refl.
 have H43058 : field te s (43058%num) 2 [::o 15;o 16] := cut_field choices phase te s (43058%num) (43016%num) _ _ 16 15 E43058 H43016.
 have H43057 : field te s (43057%num) 2 [::o 15;o 16] := copy_field choices phase te s (43057%num) (43058%num) _ _ E43057 H43058 Logic.eq_refl.
 have H43055 : field te s (43055%num) 2 [::o 15;o 16] := copy_field choices phase te s (43055%num) (43057%num) _ _ E43055 H43057 Logic.eq_refl.
 have H43053 : field te s (43053%num) 3 [::o 15;o 16;o 17] := glue choices phase te s (43053%num) (43056%num) (43055%num) _ _ _ _ E43053 H43056 H43055 Logic.eq_refl Logic.eq_refl.
 have H43040 : field te s (43040%num) 5 [::o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (43040%num) (43054%num) (43053%num) _ _ _ _ E43040 H43054 H43053 Logic.eq_refl Logic.eq_refl.
 have H43052 : field te s (43052%num) 2 [::o 11;o 12] := cut_field choices phase te s (43052%num) (43016%num) _ _ 12 11 E43052 H43016.
 have H43051 : field te s (43051%num) 2 [::o 11;o 12] := copy_field choices phase te s (43051%num) (43052%num) _ _ E43051 H43052 Logic.eq_refl.
 have H43049 : field te s (43049%num) 2 [::o 11;o 12] := copy_field choices phase te s (43049%num) (43051%num) _ _ E43049 H43051 Logic.eq_refl.
 have H43042 : field te s (43042%num) 4 [::o 11;o 12;o 13;o 14] := glue choices phase te s (43042%num) (43050%num) (43049%num) _ _ _ _ E43042 H43050 H43049 Logic.eq_refl Logic.eq_refl.
 have H43048 : field te s (43048%num) 2 [::o 9;o 10] := cut_field choices phase te s (43048%num) (43016%num) _ _ 10 9 E43048 H43016.
 have H43047 : field te s (43047%num) 2 [::o 9;o 10] := copy_field choices phase te s (43047%num) (43048%num) _ _ E43047 H43048 Logic.eq_refl.
 have H43044 : field te s (43044%num) 2 [::o 9;o 10] := copy_field choices phase te s (43044%num) (43047%num) _ _ E43044 H43047 Logic.eq_refl.
 have H43046 : field te s (43046%num) 1 [::o 8] := cut_field choices phase te s (43046%num) (43016%num) _ _ 8 8 E43046 H43016.
 have H43045 : field te s (43045%num) 1 [::o 8] := copy_field choices phase te s (43045%num) (43046%num) _ _ E43045 H43046 Logic.eq_refl.
 have H43043 : field te s (43043%num) 1 [::o 8] := copy_field choices phase te s (43043%num) (43045%num) _ _ E43043 H43045 Logic.eq_refl.
 have H43041 : field te s (43041%num) 3 [::o 8;o 9;o 10] := glue choices phase te s (43041%num) (43044%num) (43043%num) _ _ _ _ E43041 H43044 H43043 Logic.eq_refl Logic.eq_refl.
 have H43039 : field te s (43039%num) 7 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (43039%num) (43042%num) (43041%num) _ _ _ _ E43039 H43042 H43041 Logic.eq_refl Logic.eq_refl.
 have H43007 : field te s (43007%num) 12 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (43007%num) (43040%num) (43039%num) _ _ _ _ E43007 H43040 H43039 Logic.eq_refl Logic.eq_refl.
 have H43038 : field te s (43038%num) 1 [::o 7] := cut_field choices phase te s (43038%num) (43016%num) _ _ 7 7 E43038 H43016.
 have H43037 : field te s (43037%num) 1 [::o 7] := copy_field choices phase te s (43037%num) (43038%num) _ _ E43037 H43038 Logic.eq_refl.
 have H43034 : field te s (43034%num) 1 [::o 7] := copy_field choices phase te s (43034%num) (43037%num) _ _ E43034 H43037 Logic.eq_refl.
 have H43036 : field te s (43036%num) 1 [::o 6] := cut_field choices phase te s (43036%num) (43016%num) _ _ 6 6 E43036 H43016.
 have H43035 : field te s (43035%num) 1 [::o 6] := copy_field choices phase te s (43035%num) (43036%num) _ _ E43035 H43036 Logic.eq_refl.
 have H43033 : field te s (43033%num) 1 [::o 6] := copy_field choices phase te s (43033%num) (43035%num) _ _ E43033 H43035 Logic.eq_refl.
 have H43026 : field te s (43026%num) 2 [::o 6;o 7] := glue choices phase te s (43026%num) (43034%num) (43033%num) _ _ _ _ E43026 H43034 H43033 Logic.eq_refl Logic.eq_refl.
 have H43032 : field te s (43032%num) 1 [::o 5] := cut_field choices phase te s (43032%num) (43016%num) _ _ 5 5 E43032 H43016.
 have H43031 : field te s (43031%num) 1 [::o 5] := copy_field choices phase te s (43031%num) (43032%num) _ _ E43031 H43032 Logic.eq_refl.
 have H43028 : field te s (43028%num) 1 [::o 5] := copy_field choices phase te s (43028%num) (43031%num) _ _ E43028 H43031 Logic.eq_refl.
 have H43030 : field te s (43030%num) 1 [::o 4] := cut_field choices phase te s (43030%num) (43016%num) _ _ 4 4 E43030 H43016.
 have H43029 : field te s (43029%num) 1 [::o 4] := copy_field choices phase te s (43029%num) (43030%num) _ _ E43029 H43030 Logic.eq_refl.
 have H43027 : field te s (43027%num) 1 [::o 4] := copy_field choices phase te s (43027%num) (43029%num) _ _ E43027 H43029 Logic.eq_refl.
 have H43025 : field te s (43025%num) 2 [::o 4;o 5] := glue choices phase te s (43025%num) (43028%num) (43027%num) _ _ _ _ E43025 H43028 H43027 Logic.eq_refl Logic.eq_refl.
 have H43009 : field te s (43009%num) 4 [::o 4;o 5;o 6;o 7] := glue choices phase te s (43009%num) (43026%num) (43025%num) _ _ _ _ E43009 H43026 H43025 Logic.eq_refl Logic.eq_refl.
 have H43024 : field te s (43024%num) 1 [::o 3] := cut_field choices phase te s (43024%num) (43016%num) _ _ 3 3 E43024 H43016.
 have H43023 : field te s (43023%num) 1 [::o 3] := copy_field choices phase te s (43023%num) (43024%num) _ _ E43023 H43024 Logic.eq_refl.
 have H43020 : field te s (43020%num) 1 [::o 3] := copy_field choices phase te s (43020%num) (43023%num) _ _ E43020 H43023 Logic.eq_refl.
 have H43022 : field te s (43022%num) 1 [::o 2] := cut_field choices phase te s (43022%num) (43016%num) _ _ 2 2 E43022 H43016.
 have H43021 : field te s (43021%num) 1 [::o 2] := copy_field choices phase te s (43021%num) (43022%num) _ _ E43021 H43022 Logic.eq_refl.
 have H43019 : field te s (43019%num) 1 [::o 2] := copy_field choices phase te s (43019%num) (43021%num) _ _ E43019 H43021 Logic.eq_refl.
 have H43011 : field te s (43011%num) 2 [::o 2;o 3] := glue choices phase te s (43011%num) (43020%num) (43019%num) _ _ _ _ E43011 H43020 H43019 Logic.eq_refl Logic.eq_refl.
 have H43018 : field te s (43018%num) 1 [::o 1] := cut_field choices phase te s (43018%num) (43016%num) _ _ 1 1 E43018 H43016.
 have H43017 : field te s (43017%num) 1 [::o 1] := copy_field choices phase te s (43017%num) (43018%num) _ _ E43017 H43018 Logic.eq_refl.
 have H43013 : field te s (43013%num) 1 [::o 1] := copy_field choices phase te s (43013%num) (43017%num) _ _ E43013 H43017 Logic.eq_refl.
 have H43015 : field te s (43015%num) 1 [::o 0] := cut_field choices phase te s (43015%num) (43016%num) _ _ 0 0 E43015 H43016.
 have H43014 : field te s (43014%num) 1 [::o 0] := copy_field choices phase te s (43014%num) (43015%num) _ _ E43014 H43015 Logic.eq_refl.
 have H43012 : field te s (43012%num) 1 [::o 0] := copy_field choices phase te s (43012%num) (43014%num) _ _ E43012 H43014 Logic.eq_refl.
 have H43010 : field te s (43010%num) 2 [::o 0;o 1] := glue choices phase te s (43010%num) (43013%num) (43012%num) _ _ _ _ E43010 H43013 H43012 Logic.eq_refl Logic.eq_refl.
 have H43008 : field te s (43008%num) 4 [::o 0;o 1;o 2;o 3] := glue choices phase te s (43008%num) (43011%num) (43010%num) _ _ _ _ E43008 H43011 H43010 Logic.eq_refl Logic.eq_refl.
 have H43006 : field te s (43006%num) 8 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7] := glue choices phase te s (43006%num) (43009%num) (43008%num) _ _ _ _ E43006 H43009 H43008 Logic.eq_refl Logic.eq_refl.
 have H43004 : field te s (43004%num) 20 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (43004%num) (43007%num) (43006%num) _ _ _ _ E43004 H43007 H43006 Logic.eq_refl Logic.eq_refl.
 have H43003 : field te s (43003%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (43003%num) (43005%num) (43004%num) _ _ _ _ E43003 H43005 H43004 Logic.eq_refl Logic.eq_refl.
 have H43001 : field te s (43001%num) 63 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (43001%num) (43003%num) _ _ 62 0 E43001 H43003.
 have H41720 : field te s (41720%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;sd o] := glue choices phase te s (41720%num) (43002%num) (43001%num) _ _ _ _ E41720 H43002 H43001 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H41720).
Qed.
Definition nodes41727 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_61986;
 lo_module_0_stmt_61987;
 lo_module_0_stmt_61988;
 lo_module_0_stmt_61989;
 lo_module_0_stmt_61990;
 lo_module_0_stmt_61991;
 lo_module_0_stmt_61992;
 lo_module_0_stmt_61993;
 lo_module_0_stmt_61994;
 lo_module_0_stmt_61995;
 lo_module_0_stmt_61996;
 lo_module_0_stmt_61997;
 lo_module_0_stmt_61998;
 lo_module_0_stmt_61999;
 lo_module_0_stmt_62000;
 lo_module_0_stmt_62001;
 lo_module_0_stmt_62002;
 lo_module_0_stmt_62003;
 lo_module_0_stmt_62004;
 lo_module_0_stmt_62005;
 lo_module_0_stmt_62006;
 lo_module_0_stmt_62007;
 lo_module_0_stmt_62008;
 lo_module_0_stmt_62009;
 lo_module_0_stmt_62010;
 lo_module_0_stmt_62011;
 lo_module_0_stmt_62012;
 lo_module_0_stmt_62013;
 lo_module_0_stmt_62014;
 lo_module_0_stmt_62015;
 lo_module_0_stmt_62016;
 lo_module_0_stmt_62017;
 lo_module_0_stmt_62018;
 lo_module_0_stmt_62019;
 lo_module_0_stmt_62020;
 lo_module_0_stmt_62021;
 lo_module_0_stmt_62022;
 lo_module_0_stmt_62023;
 lo_module_0_stmt_62024;
 lo_module_0_stmt_62025;
 lo_module_0_stmt_62026;
 lo_module_0_stmt_62027;
 lo_module_0_stmt_62028;
 lo_module_0_stmt_62029;
 lo_module_0_stmt_62030;
 lo_module_0_stmt_62031;
 lo_module_0_stmt_62032;
 lo_module_0_stmt_62033;
 lo_module_0_stmt_62034;
 lo_module_0_stmt_62035;
 lo_module_0_stmt_62036;
 lo_module_0_stmt_62037;
 lo_module_0_stmt_62038;
 lo_module_0_stmt_62039;
 lo_module_0_stmt_62040;
 lo_module_0_stmt_62041;
 lo_module_0_stmt_62042;
 lo_module_0_stmt_62043;
 lo_module_0_stmt_62044;
 lo_module_0_stmt_62045;
 lo_module_0_stmt_62046;
 lo_module_0_stmt_62047;
 lo_module_0_stmt_62048;
 lo_module_0_stmt_62049;
 lo_module_0_stmt_62050;
 lo_module_0_stmt_62051;
 lo_module_0_stmt_62052;
 lo_module_0_stmt_62053;
 lo_module_0_stmt_62054;
 lo_module_0_stmt_62055;
 lo_module_0_stmt_62056;
 lo_module_0_stmt_62057;
 lo_module_0_stmt_62058;
 lo_module_0_stmt_62059;
 lo_module_0_stmt_62060;
 lo_module_0_stmt_62061;
 lo_module_0_stmt_62062;
 lo_module_0_stmt_62063;
 lo_module_0_stmt_62064;
 lo_module_0_stmt_62065;
 lo_module_0_stmt_62066;
 lo_module_0_stmt_62067;
 lo_module_0_stmt_62068;
 lo_module_0_stmt_62069;
 lo_module_0_stmt_62070;
 lo_module_0_stmt_62071;
 lo_module_0_stmt_62072;
 lo_module_0_stmt_62073;
 lo_module_0_stmt_62074;
 lo_module_0_stmt_62075;
 lo_module_0_stmt_62076;
 lo_module_0_stmt_62077;
 lo_module_0_stmt_62078;
 lo_module_0_stmt_62079;
 lo_module_0_stmt_62080;
 lo_module_0_stmt_62081;
 lo_module_0_stmt_62082;
 lo_module_0_stmt_62083;
 lo_module_0_stmt_62084;
 lo_module_0_stmt_62085;
 lo_module_0_stmt_62086;
 lo_module_0_stmt_62087;
 lo_module_0_stmt_62088;
 lo_module_0_stmt_62089;
 lo_module_0_stmt_62090;
 lo_module_0_stmt_62091;
 lo_module_0_stmt_62092;
 lo_module_0_stmt_62093;
 lo_module_0_stmt_62094;
 lo_module_0_stmt_62095;
 lo_module_0_stmt_62096;
 lo_module_0_stmt_62097;
 lo_module_0_stmt_62098;
 lo_module_0_stmt_62099;
 lo_module_0_stmt_62100;
 lo_module_0_stmt_62101;
 lo_module_0_stmt_62102;
 lo_module_0_stmt_62103;
 lo_module_0_stmt_62104;
 lo_module_0_stmt_62105;
 lo_module_0_stmt_62106;
 lo_module_0_stmt_62107;
 lo_module_0_stmt_62108;
 lo_module_0_stmt_62109;
 lo_module_0_stmt_62110;
 lo_module_0_stmt_62111;
 lo_module_0_stmt_62112;
 lo_module_0_stmt_62113;
 lo_module_0_stmt_62114;
 lo_module_0_stmt_62115;
 lo_module_0_stmt_62116;
 lo_module_0_stmt_62117;
 lo_module_0_stmt_62118;
 lo_module_0_stmt_62119;
 lo_module_0_stmt_62120;
 lo_module_0_stmt_62121;
 lo_module_0_stmt_62122;
 lo_module_0_stmt_62123;
 lo_module_0_stmt_62124].
Lemma eval41727 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes41727 ->
 (Store.acc (41727%num) s) = recompute (referenceS (Store.acc (21061%num) s) (Store.acc (30761%num) s)).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E43000 E].
 destruct E as [E42999 E].
 destruct E as [E42998 E].
 destruct E as [E42997 E].
 destruct E as [E42878 E].
 destruct E as [E42996 E].
 destruct E as [E42995 E].
 destruct E as [E42912 E].
 destruct E as [E42864 E].
 destruct E as [E42994 E].
 destruct E as [E42993 E].
 destruct E as [E42990 E].
 destruct E as [E42992 E].
 destruct E as [E42991 E].
 destruct E as [E42989 E].
 destruct E as [E42986 E].
 destruct E as [E42988 E].
 destruct E as [E42987 E].
 destruct E as [E42985 E].
 destruct E as [E42978 E].
 destruct E as [E42984 E].
 destruct E as [E42983 E].
 destruct E as [E42980 E].
 destruct E as [E42982 E].
 destruct E as [E42981 E].
 destruct E as [E42979 E].
 destruct E as [E42977 E].
 destruct E as [E42962 E].
 destruct E as [E42976 E].
 destruct E as [E42975 E].
 destruct E as [E42972 E].
 destruct E as [E42974 E].
 destruct E as [E42973 E].
 destruct E as [E42971 E].
 destruct E as [E42964 E].
 destruct E as [E42970 E].
 destruct E as [E42969 E].
 destruct E as [E42966 E].
 destruct E as [E42968 E].
 destruct E as [E42967 E].
 destruct E as [E42965 E].
 destruct E as [E42963 E].
 destruct E as [E42961 E].
 destruct E as [E42930 E].
 destruct E as [E42960 E].
 destruct E as [E42959 E].
 destruct E as [E42956 E].
 destruct E as [E42958 E].
 destruct E as [E42957 E].
 destruct E as [E42955 E].
 destruct E as [E42948 E].
 destruct E as [E42954 E].
 destruct E as [E42953 E].
 destruct E as [E42950 E].
 destruct E as [E42952 E].
 destruct E as [E42951 E].
 destruct E as [E42949 E].
 destruct E as [E42947 E].
 destruct E as [E42932 E].
 destruct E as [E42946 E].
 destruct E as [E42945 E].
 destruct E as [E42942 E].
 destruct E as [E42944 E].
 destruct E as [E42943 E].
 destruct E as [E42941 E].
 destruct E as [E42934 E].
 destruct E as [E42940 E].
 destruct E as [E42939 E].
 destruct E as [E42936 E].
 destruct E as [E42938 E].
 destruct E as [E42937 E].
 destruct E as [E42935 E].
 destruct E as [E42933 E].
 destruct E as [E42931 E].
 destruct E as [E42929 E].
 destruct E as [E42867 E].
 destruct E as [E42928 E].
 destruct E as [E42927 E].
 destruct E as [E42924 E].
 destruct E as [E42926 E].
 destruct E as [E42925 E].
 destruct E as [E42923 E].
 destruct E as [E42916 E].
 destruct E as [E42922 E].
 destruct E as [E42921 E].
 destruct E as [E42918 E].
 destruct E as [E42920 E].
 destruct E as [E42919 E].
 destruct E as [E42917 E].
 destruct E as [E42915 E].
 destruct E as [E42902 E].
 destruct E as [E42914 E].
 destruct E as [E42913 E].
 destruct E as [E42911 E].
 destruct E as [E42904 E].
 destruct E as [E42910 E].
 destruct E as [E42909 E].
 destruct E as [E42906 E].
 destruct E as [E42908 E].
 destruct E as [E42907 E].
 destruct E as [E42905 E].
 destruct E as [E42903 E].
 destruct E as [E42901 E].
 destruct E as [E42869 E].
 destruct E as [E42900 E].
 destruct E as [E42899 E].
 destruct E as [E42896 E].
 destruct E as [E42898 E].
 destruct E as [E42897 E].
 destruct E as [E42895 E].
 destruct E as [E42888 E].
 destruct E as [E42894 E].
 destruct E as [E42893 E].
 destruct E as [E42890 E].
 destruct E as [E42892 E].
 destruct E as [E42891 E].
 destruct E as [E42889 E].
 destruct E as [E42887 E].
 destruct E as [E42871 E].
 destruct E as [E42886 E].
 destruct E as [E42885 E].
 destruct E as [E42882 E].
 destruct E as [E42884 E].
 destruct E as [E42883 E].
 destruct E as [E42881 E].
 destruct E as [E42873 E].
 destruct E as [E42880 E].
 destruct E as [E42879 E].
 destruct E as [E42875 E].
 destruct E as [E42877 E].
 destruct E as [E42876 E].
 destruct E as [E42874 E].
 destruct E as [E42872 E].
 destruct E as [E42870 E].
 destruct E as [E42868 E].
 destruct E as [E42866 E].
 destruct E as [E42865 E].
 destruct E as [E42863 E].
 destruct E as [E41727 E].
 have [T43000 V43000] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E43000 Logic.eq_refl.
 have A42999 := band_wire choices phase te s (42999%num) (21061%num) (43000%num) 64 _ E42999 T21061 T43000 V43000 Logic.eq_refl.
 have A42998 := band_literal choices phase te s (42998%num) (30761%num) 64 _ E42998 T30761 Logic.eq_refl.
 have A42997 := join choices phase te s (42997%num) (42999%num) (42998%num) _ _ E42997 A42999 A42998.
 pose merged := referenceS (Store.acc (21061%num) s) (Store.acc (30761%num) s).
 have M : field te s (42997%num) 64 merged := A42997.
 have H42997 := expand_field te s (42997%num) 64 merged M (size_union _ _).
 pose o := nth false merged.
 have H42878 : field te s (42878%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (42878%num) (42997%num) _ _ E42878 H42997 Logic.eq_refl.
 have H42996 : field te s (42996%num) 2 [::o 13;o 14] := cut_field choices phase te s (42996%num) (42878%num) _ _ 14 13 E42996 H42878.
 have H42995 : field te s (42995%num) 2 [::o 13;o 14] := copy_field choices phase te s (42995%num) (42996%num) _ _ E42995 H42996 Logic.eq_refl.
 have H42912 : field te s (42912%num) 2 [::o 13;o 14] := copy_field choices phase te s (42912%num) (42995%num) _ _ E42912 H42995 Logic.eq_refl.
 have H42864 : field te s (42864%num) 1 [::sd o].
 { have A := CSRPortDecode.CSRPortDecode.right choices phase te s (42864%num) (42912%num) 2 2 [::true;true] (Bcomp Beq) E42864 (proj1 H42912).
   rewrite (proj2 H42912) in A. split; first exact (proj1 E42864). exact A. }
 have H42994 : field te s (42994%num) 1 [::o 63] := cut_field choices phase te s (42994%num) (42878%num) _ _ 63 63 E42994 H42878.
 have H42993 : field te s (42993%num) 1 [::o 63] := copy_field choices phase te s (42993%num) (42994%num) _ _ E42993 H42994 Logic.eq_refl.
 have H42990 : field te s (42990%num) 1 [::o 63] := copy_field choices phase te s (42990%num) (42993%num) _ _ E42990 H42993 Logic.eq_refl.
 have H42992 : field te s (42992%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (42992%num) (42878%num) _ _ 62 43 E42992 H42878.
 have H42991 : field te s (42991%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (42991%num) (42992%num) _ _ E42991 H42992 Logic.eq_refl.
 have H42989 : field te s (42989%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (42989%num) (42991%num) _ _ E42989 H42991 Logic.eq_refl.
 have H42986 : field te s (42986%num) 21 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42986%num) (42990%num) (42989%num) _ _ _ _ E42986 H42990 H42989 Logic.eq_refl Logic.eq_refl.
 have H42988 : field te s (42988%num) 1 [::o 42] := cut_field choices phase te s (42988%num) (42878%num) _ _ 42 42 E42988 H42878.
 have H42987 : field te s (42987%num) 1 [::o 42] := copy_field choices phase te s (42987%num) (42988%num) _ _ E42987 H42988 Logic.eq_refl.
 have H42985 : field te s (42985%num) 1 [::o 42] := copy_field choices phase te s (42985%num) (42987%num) _ _ E42985 H42987 Logic.eq_refl.
 have H42978 : field te s (42978%num) 22 [::o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42978%num) (42986%num) (42985%num) _ _ _ _ E42978 H42986 H42985 Logic.eq_refl Logic.eq_refl.
 have H42984 : field te s (42984%num) 1 [::o 41] := cut_field choices phase te s (42984%num) (42878%num) _ _ 41 41 E42984 H42878.
 have H42983 : field te s (42983%num) 1 [::o 41] := copy_field choices phase te s (42983%num) (42984%num) _ _ E42983 H42984 Logic.eq_refl.
 have H42980 : field te s (42980%num) 1 [::o 41] := copy_field choices phase te s (42980%num) (42983%num) _ _ E42980 H42983 Logic.eq_refl.
 have H42982 : field te s (42982%num) 1 [::o 40] := cut_field choices phase te s (42982%num) (42878%num) _ _ 40 40 E42982 H42878.
 have H42981 : field te s (42981%num) 1 [::o 40] := copy_field choices phase te s (42981%num) (42982%num) _ _ E42981 H42982 Logic.eq_refl.
 have H42979 : field te s (42979%num) 1 [::o 40] := copy_field choices phase te s (42979%num) (42981%num) _ _ E42979 H42981 Logic.eq_refl.
 have H42977 : field te s (42977%num) 2 [::o 40;o 41] := glue choices phase te s (42977%num) (42980%num) (42979%num) _ _ _ _ E42977 H42980 H42979 Logic.eq_refl Logic.eq_refl.
 have H42962 : field te s (42962%num) 24 [::o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42962%num) (42978%num) (42977%num) _ _ _ _ E42962 H42978 H42977 Logic.eq_refl Logic.eq_refl.
 have H42976 : field te s (42976%num) 1 [::o 39] := cut_field choices phase te s (42976%num) (42878%num) _ _ 39 39 E42976 H42878.
 have H42975 : field te s (42975%num) 1 [::o 39] := copy_field choices phase te s (42975%num) (42976%num) _ _ E42975 H42976 Logic.eq_refl.
 have H42972 : field te s (42972%num) 1 [::o 39] := copy_field choices phase te s (42972%num) (42975%num) _ _ E42972 H42975 Logic.eq_refl.
 have H42974 : field te s (42974%num) 1 [::o 38] := cut_field choices phase te s (42974%num) (42878%num) _ _ 38 38 E42974 H42878.
 have H42973 : field te s (42973%num) 1 [::o 38] := copy_field choices phase te s (42973%num) (42974%num) _ _ E42973 H42974 Logic.eq_refl.
 have H42971 : field te s (42971%num) 1 [::o 38] := copy_field choices phase te s (42971%num) (42973%num) _ _ E42971 H42973 Logic.eq_refl.
 have H42964 : field te s (42964%num) 2 [::o 38;o 39] := glue choices phase te s (42964%num) (42972%num) (42971%num) _ _ _ _ E42964 H42972 H42971 Logic.eq_refl Logic.eq_refl.
 have H42970 : field te s (42970%num) 1 [::o 37] := cut_field choices phase te s (42970%num) (42878%num) _ _ 37 37 E42970 H42878.
 have H42969 : field te s (42969%num) 1 [::o 37] := copy_field choices phase te s (42969%num) (42970%num) _ _ E42969 H42970 Logic.eq_refl.
 have H42966 : field te s (42966%num) 1 [::o 37] := copy_field choices phase te s (42966%num) (42969%num) _ _ E42966 H42969 Logic.eq_refl.
 have H42968 : field te s (42968%num) 1 [::o 36] := cut_field choices phase te s (42968%num) (42878%num) _ _ 36 36 E42968 H42878.
 have H42967 : field te s (42967%num) 1 [::o 36] := copy_field choices phase te s (42967%num) (42968%num) _ _ E42967 H42968 Logic.eq_refl.
 have H42965 : field te s (42965%num) 1 [::o 36] := copy_field choices phase te s (42965%num) (42967%num) _ _ E42965 H42967 Logic.eq_refl.
 have H42963 : field te s (42963%num) 2 [::o 36;o 37] := glue choices phase te s (42963%num) (42966%num) (42965%num) _ _ _ _ E42963 H42966 H42965 Logic.eq_refl Logic.eq_refl.
 have H42961 : field te s (42961%num) 4 [::o 36;o 37;o 38;o 39] := glue choices phase te s (42961%num) (42964%num) (42963%num) _ _ _ _ E42961 H42964 H42963 Logic.eq_refl Logic.eq_refl.
 have H42930 : field te s (42930%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42930%num) (42962%num) (42961%num) _ _ _ _ E42930 H42962 H42961 Logic.eq_refl Logic.eq_refl.
 have H42960 : field te s (42960%num) 2 [::o 34;o 35] := cut_field choices phase te s (42960%num) (42878%num) _ _ 35 34 E42960 H42878.
 have H42959 : field te s (42959%num) 2 [::o 34;o 35] := copy_field choices phase te s (42959%num) (42960%num) _ _ E42959 H42960 Logic.eq_refl.
 have H42956 : field te s (42956%num) 2 [::o 34;o 35] := copy_field choices phase te s (42956%num) (42959%num) _ _ E42956 H42959 Logic.eq_refl.
 have H42958 : field te s (42958%num) 2 [::o 32;o 33] := cut_field choices phase te s (42958%num) (42878%num) _ _ 33 32 E42958 H42878.
 have H42957 : field te s (42957%num) 2 [::o 32;o 33] := copy_field choices phase te s (42957%num) (42958%num) _ _ E42957 H42958 Logic.eq_refl.
 have H42955 : field te s (42955%num) 2 [::o 32;o 33] := copy_field choices phase te s (42955%num) (42957%num) _ _ E42955 H42957 Logic.eq_refl.
 have H42948 : field te s (42948%num) 4 [::o 32;o 33;o 34;o 35] := glue choices phase te s (42948%num) (42956%num) (42955%num) _ _ _ _ E42948 H42956 H42955 Logic.eq_refl Logic.eq_refl.
 have H42954 : field te s (42954%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (42954%num) (42878%num) _ _ 31 25 E42954 H42878.
 have H42953 : field te s (42953%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (42953%num) (42954%num) _ _ E42953 H42954 Logic.eq_refl.
 have H42950 : field te s (42950%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (42950%num) (42953%num) _ _ E42950 H42953 Logic.eq_refl.
 have H42952 : field te s (42952%num) 1 [::o 24] := cut_field choices phase te s (42952%num) (42878%num) _ _ 24 24 E42952 H42878.
 have H42951 : field te s (42951%num) 1 [::o 24] := copy_field choices phase te s (42951%num) (42952%num) _ _ E42951 H42952 Logic.eq_refl.
 have H42949 : field te s (42949%num) 1 [::o 24] := copy_field choices phase te s (42949%num) (42951%num) _ _ E42949 H42951 Logic.eq_refl.
 have H42947 : field te s (42947%num) 8 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := glue choices phase te s (42947%num) (42950%num) (42949%num) _ _ _ _ E42947 H42950 H42949 Logic.eq_refl Logic.eq_refl.
 have H42932 : field te s (42932%num) 12 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (42932%num) (42948%num) (42947%num) _ _ _ _ E42932 H42948 H42947 Logic.eq_refl Logic.eq_refl.
 have H42946 : field te s (42946%num) 1 [::o 23] := cut_field choices phase te s (42946%num) (42878%num) _ _ 23 23 E42946 H42878.
 have H42945 : field te s (42945%num) 1 [::o 23] := copy_field choices phase te s (42945%num) (42946%num) _ _ E42945 H42946 Logic.eq_refl.
 have H42942 : field te s (42942%num) 1 [::o 23] := copy_field choices phase te s (42942%num) (42945%num) _ _ E42942 H42945 Logic.eq_refl.
 have H42944 : field te s (42944%num) 1 [::o 22] := cut_field choices phase te s (42944%num) (42878%num) _ _ 22 22 E42944 H42878.
 have H42943 : field te s (42943%num) 1 [::o 22] := copy_field choices phase te s (42943%num) (42944%num) _ _ E42943 H42944 Logic.eq_refl.
 have H42941 : field te s (42941%num) 1 [::o 22] := copy_field choices phase te s (42941%num) (42943%num) _ _ E42941 H42943 Logic.eq_refl.
 have H42934 : field te s (42934%num) 2 [::o 22;o 23] := glue choices phase te s (42934%num) (42942%num) (42941%num) _ _ _ _ E42934 H42942 H42941 Logic.eq_refl Logic.eq_refl.
 have H42940 : field te s (42940%num) 1 [::o 21] := cut_field choices phase te s (42940%num) (42878%num) _ _ 21 21 E42940 H42878.
 have H42939 : field te s (42939%num) 1 [::o 21] := copy_field choices phase te s (42939%num) (42940%num) _ _ E42939 H42940 Logic.eq_refl.
 have H42936 : field te s (42936%num) 1 [::o 21] := copy_field choices phase te s (42936%num) (42939%num) _ _ E42936 H42939 Logic.eq_refl.
 have H42938 : field te s (42938%num) 1 [::o 20] := cut_field choices phase te s (42938%num) (42878%num) _ _ 20 20 E42938 H42878.
 have H42937 : field te s (42937%num) 1 [::o 20] := copy_field choices phase te s (42937%num) (42938%num) _ _ E42937 H42938 Logic.eq_refl.
 have H42935 : field te s (42935%num) 1 [::o 20] := copy_field choices phase te s (42935%num) (42937%num) _ _ E42935 H42937 Logic.eq_refl.
 have H42933 : field te s (42933%num) 2 [::o 20;o 21] := glue choices phase te s (42933%num) (42936%num) (42935%num) _ _ _ _ E42933 H42936 H42935 Logic.eq_refl Logic.eq_refl.
 have H42931 : field te s (42931%num) 4 [::o 20;o 21;o 22;o 23] := glue choices phase te s (42931%num) (42934%num) (42933%num) _ _ _ _ E42931 H42934 H42933 Logic.eq_refl Logic.eq_refl.
 have H42929 : field te s (42929%num) 16 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (42929%num) (42932%num) (42931%num) _ _ _ _ E42929 H42932 H42931 Logic.eq_refl Logic.eq_refl.
 have H42867 : field te s (42867%num) 44 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42867%num) (42930%num) (42929%num) _ _ _ _ E42867 H42930 H42929 Logic.eq_refl Logic.eq_refl.
 have H42928 : field te s (42928%num) 1 [::o 19] := cut_field choices phase te s (42928%num) (42878%num) _ _ 19 19 E42928 H42878.
 have H42927 : field te s (42927%num) 1 [::o 19] := copy_field choices phase te s (42927%num) (42928%num) _ _ E42927 H42928 Logic.eq_refl.
 have H42924 : field te s (42924%num) 1 [::o 19] := copy_field choices phase te s (42924%num) (42927%num) _ _ E42924 H42927 Logic.eq_refl.
 have H42926 : field te s (42926%num) 1 [::o 18] := cut_field choices phase te s (42926%num) (42878%num) _ _ 18 18 E42926 H42878.
 have H42925 : field te s (42925%num) 1 [::o 18] := copy_field choices phase te s (42925%num) (42926%num) _ _ E42925 H42926 Logic.eq_refl.
 have H42923 : field te s (42923%num) 1 [::o 18] := copy_field choices phase te s (42923%num) (42925%num) _ _ E42923 H42925 Logic.eq_refl.
 have H42916 : field te s (42916%num) 2 [::o 18;o 19] := glue choices phase te s (42916%num) (42924%num) (42923%num) _ _ _ _ E42916 H42924 H42923 Logic.eq_refl Logic.eq_refl.
 have H42922 : field te s (42922%num) 1 [::o 17] := cut_field choices phase te s (42922%num) (42878%num) _ _ 17 17 E42922 H42878.
 have H42921 : field te s (42921%num) 1 [::o 17] := copy_field choices phase te s (42921%num) (42922%num) _ _ E42921 H42922 Logic.eq_refl.
 have H42918 : field te s (42918%num) 1 [::o 17] := copy_field choices phase te s (42918%num) (42921%num) _ _ E42918 H42921 Logic.eq_refl.
 have H42920 : field te s (42920%num) 2 [::o 15;o 16] := cut_field choices phase te s (42920%num) (42878%num) _ _ 16 15 E42920 H42878.
 have H42919 : field te s (42919%num) 2 [::o 15;o 16] := copy_field choices phase te s (42919%num) (42920%num) _ _ E42919 H42920 Logic.eq_refl.
 have H42917 : field te s (42917%num) 2 [::o 15;o 16] := copy_field choices phase te s (42917%num) (42919%num) _ _ E42917 H42919 Logic.eq_refl.
 have H42915 : field te s (42915%num) 3 [::o 15;o 16;o 17] := glue choices phase te s (42915%num) (42918%num) (42917%num) _ _ _ _ E42915 H42918 H42917 Logic.eq_refl Logic.eq_refl.
 have H42902 : field te s (42902%num) 5 [::o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42902%num) (42916%num) (42915%num) _ _ _ _ E42902 H42916 H42915 Logic.eq_refl Logic.eq_refl.
 have H42914 : field te s (42914%num) 2 [::o 11;o 12] := cut_field choices phase te s (42914%num) (42878%num) _ _ 12 11 E42914 H42878.
 have H42913 : field te s (42913%num) 2 [::o 11;o 12] := copy_field choices phase te s (42913%num) (42914%num) _ _ E42913 H42914 Logic.eq_refl.
 have H42911 : field te s (42911%num) 2 [::o 11;o 12] := copy_field choices phase te s (42911%num) (42913%num) _ _ E42911 H42913 Logic.eq_refl.
 have H42904 : field te s (42904%num) 4 [::o 11;o 12;o 13;o 14] := glue choices phase te s (42904%num) (42912%num) (42911%num) _ _ _ _ E42904 H42912 H42911 Logic.eq_refl Logic.eq_refl.
 have H42910 : field te s (42910%num) 2 [::o 9;o 10] := cut_field choices phase te s (42910%num) (42878%num) _ _ 10 9 E42910 H42878.
 have H42909 : field te s (42909%num) 2 [::o 9;o 10] := copy_field choices phase te s (42909%num) (42910%num) _ _ E42909 H42910 Logic.eq_refl.
 have H42906 : field te s (42906%num) 2 [::o 9;o 10] := copy_field choices phase te s (42906%num) (42909%num) _ _ E42906 H42909 Logic.eq_refl.
 have H42908 : field te s (42908%num) 1 [::o 8] := cut_field choices phase te s (42908%num) (42878%num) _ _ 8 8 E42908 H42878.
 have H42907 : field te s (42907%num) 1 [::o 8] := copy_field choices phase te s (42907%num) (42908%num) _ _ E42907 H42908 Logic.eq_refl.
 have H42905 : field te s (42905%num) 1 [::o 8] := copy_field choices phase te s (42905%num) (42907%num) _ _ E42905 H42907 Logic.eq_refl.
 have H42903 : field te s (42903%num) 3 [::o 8;o 9;o 10] := glue choices phase te s (42903%num) (42906%num) (42905%num) _ _ _ _ E42903 H42906 H42905 Logic.eq_refl Logic.eq_refl.
 have H42901 : field te s (42901%num) 7 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (42901%num) (42904%num) (42903%num) _ _ _ _ E42901 H42904 H42903 Logic.eq_refl Logic.eq_refl.
 have H42869 : field te s (42869%num) 12 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42869%num) (42902%num) (42901%num) _ _ _ _ E42869 H42902 H42901 Logic.eq_refl Logic.eq_refl.
 have H42900 : field te s (42900%num) 1 [::o 7] := cut_field choices phase te s (42900%num) (42878%num) _ _ 7 7 E42900 H42878.
 have H42899 : field te s (42899%num) 1 [::o 7] := copy_field choices phase te s (42899%num) (42900%num) _ _ E42899 H42900 Logic.eq_refl.
 have H42896 : field te s (42896%num) 1 [::o 7] := copy_field choices phase te s (42896%num) (42899%num) _ _ E42896 H42899 Logic.eq_refl.
 have H42898 : field te s (42898%num) 1 [::o 6] := cut_field choices phase te s (42898%num) (42878%num) _ _ 6 6 E42898 H42878.
 have H42897 : field te s (42897%num) 1 [::o 6] := copy_field choices phase te s (42897%num) (42898%num) _ _ E42897 H42898 Logic.eq_refl.
 have H42895 : field te s (42895%num) 1 [::o 6] := copy_field choices phase te s (42895%num) (42897%num) _ _ E42895 H42897 Logic.eq_refl.
 have H42888 : field te s (42888%num) 2 [::o 6;o 7] := glue choices phase te s (42888%num) (42896%num) (42895%num) _ _ _ _ E42888 H42896 H42895 Logic.eq_refl Logic.eq_refl.
 have H42894 : field te s (42894%num) 1 [::o 5] := cut_field choices phase te s (42894%num) (42878%num) _ _ 5 5 E42894 H42878.
 have H42893 : field te s (42893%num) 1 [::o 5] := copy_field choices phase te s (42893%num) (42894%num) _ _ E42893 H42894 Logic.eq_refl.
 have H42890 : field te s (42890%num) 1 [::o 5] := copy_field choices phase te s (42890%num) (42893%num) _ _ E42890 H42893 Logic.eq_refl.
 have H42892 : field te s (42892%num) 1 [::o 4] := cut_field choices phase te s (42892%num) (42878%num) _ _ 4 4 E42892 H42878.
 have H42891 : field te s (42891%num) 1 [::o 4] := copy_field choices phase te s (42891%num) (42892%num) _ _ E42891 H42892 Logic.eq_refl.
 have H42889 : field te s (42889%num) 1 [::o 4] := copy_field choices phase te s (42889%num) (42891%num) _ _ E42889 H42891 Logic.eq_refl.
 have H42887 : field te s (42887%num) 2 [::o 4;o 5] := glue choices phase te s (42887%num) (42890%num) (42889%num) _ _ _ _ E42887 H42890 H42889 Logic.eq_refl Logic.eq_refl.
 have H42871 : field te s (42871%num) 4 [::o 4;o 5;o 6;o 7] := glue choices phase te s (42871%num) (42888%num) (42887%num) _ _ _ _ E42871 H42888 H42887 Logic.eq_refl Logic.eq_refl.
 have H42886 : field te s (42886%num) 1 [::o 3] := cut_field choices phase te s (42886%num) (42878%num) _ _ 3 3 E42886 H42878.
 have H42885 : field te s (42885%num) 1 [::o 3] := copy_field choices phase te s (42885%num) (42886%num) _ _ E42885 H42886 Logic.eq_refl.
 have H42882 : field te s (42882%num) 1 [::o 3] := copy_field choices phase te s (42882%num) (42885%num) _ _ E42882 H42885 Logic.eq_refl.
 have H42884 : field te s (42884%num) 1 [::o 2] := cut_field choices phase te s (42884%num) (42878%num) _ _ 2 2 E42884 H42878.
 have H42883 : field te s (42883%num) 1 [::o 2] := copy_field choices phase te s (42883%num) (42884%num) _ _ E42883 H42884 Logic.eq_refl.
 have H42881 : field te s (42881%num) 1 [::o 2] := copy_field choices phase te s (42881%num) (42883%num) _ _ E42881 H42883 Logic.eq_refl.
 have H42873 : field te s (42873%num) 2 [::o 2;o 3] := glue choices phase te s (42873%num) (42882%num) (42881%num) _ _ _ _ E42873 H42882 H42881 Logic.eq_refl Logic.eq_refl.
 have H42880 : field te s (42880%num) 1 [::o 1] := cut_field choices phase te s (42880%num) (42878%num) _ _ 1 1 E42880 H42878.
 have H42879 : field te s (42879%num) 1 [::o 1] := copy_field choices phase te s (42879%num) (42880%num) _ _ E42879 H42880 Logic.eq_refl.
 have H42875 : field te s (42875%num) 1 [::o 1] := copy_field choices phase te s (42875%num) (42879%num) _ _ E42875 H42879 Logic.eq_refl.
 have H42877 : field te s (42877%num) 1 [::o 0] := cut_field choices phase te s (42877%num) (42878%num) _ _ 0 0 E42877 H42878.
 have H42876 : field te s (42876%num) 1 [::o 0] := copy_field choices phase te s (42876%num) (42877%num) _ _ E42876 H42877 Logic.eq_refl.
 have H42874 : field te s (42874%num) 1 [::o 0] := copy_field choices phase te s (42874%num) (42876%num) _ _ E42874 H42876 Logic.eq_refl.
 have H42872 : field te s (42872%num) 2 [::o 0;o 1] := glue choices phase te s (42872%num) (42875%num) (42874%num) _ _ _ _ E42872 H42875 H42874 Logic.eq_refl Logic.eq_refl.
 have H42870 : field te s (42870%num) 4 [::o 0;o 1;o 2;o 3] := glue choices phase te s (42870%num) (42873%num) (42872%num) _ _ _ _ E42870 H42873 H42872 Logic.eq_refl Logic.eq_refl.
 have H42868 : field te s (42868%num) 8 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7] := glue choices phase te s (42868%num) (42871%num) (42870%num) _ _ _ _ E42868 H42871 H42870 Logic.eq_refl Logic.eq_refl.
 have H42866 : field te s (42866%num) 20 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42866%num) (42869%num) (42868%num) _ _ _ _ E42866 H42869 H42868 Logic.eq_refl Logic.eq_refl.
 have H42865 : field te s (42865%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42865%num) (42867%num) (42866%num) _ _ _ _ E42865 H42867 H42866 Logic.eq_refl Logic.eq_refl.
 have H42863 : field te s (42863%num) 63 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (42863%num) (42865%num) _ _ 62 0 E42863 H42865.
 have H41727 : field te s (41727%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;sd o] := glue choices phase te s (41727%num) (42864%num) (42863%num) _ _ _ _ E41727 H42864 H42863 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H41727).
Qed.
Definition nodes41728 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_62126;
 lo_module_0_stmt_62127;
 lo_module_0_stmt_62128;
 lo_module_0_stmt_62129;
 lo_module_0_stmt_62130;
 lo_module_0_stmt_62131;
 lo_module_0_stmt_62132;
 lo_module_0_stmt_62133;
 lo_module_0_stmt_62134;
 lo_module_0_stmt_62135;
 lo_module_0_stmt_62136;
 lo_module_0_stmt_62137;
 lo_module_0_stmt_62138;
 lo_module_0_stmt_62139;
 lo_module_0_stmt_62140;
 lo_module_0_stmt_62141;
 lo_module_0_stmt_62142;
 lo_module_0_stmt_62143;
 lo_module_0_stmt_62144;
 lo_module_0_stmt_62145;
 lo_module_0_stmt_62146;
 lo_module_0_stmt_62147;
 lo_module_0_stmt_62148;
 lo_module_0_stmt_62149;
 lo_module_0_stmt_62150;
 lo_module_0_stmt_62151;
 lo_module_0_stmt_62152;
 lo_module_0_stmt_62153;
 lo_module_0_stmt_62154;
 lo_module_0_stmt_62155;
 lo_module_0_stmt_62156;
 lo_module_0_stmt_62157;
 lo_module_0_stmt_62158;
 lo_module_0_stmt_62159;
 lo_module_0_stmt_62160;
 lo_module_0_stmt_62161;
 lo_module_0_stmt_62162;
 lo_module_0_stmt_62163;
 lo_module_0_stmt_62164;
 lo_module_0_stmt_62165;
 lo_module_0_stmt_62166;
 lo_module_0_stmt_62167;
 lo_module_0_stmt_62168;
 lo_module_0_stmt_62169;
 lo_module_0_stmt_62170;
 lo_module_0_stmt_62171;
 lo_module_0_stmt_62172;
 lo_module_0_stmt_62173;
 lo_module_0_stmt_62174;
 lo_module_0_stmt_62175;
 lo_module_0_stmt_62176;
 lo_module_0_stmt_62177;
 lo_module_0_stmt_62178;
 lo_module_0_stmt_62179;
 lo_module_0_stmt_62180;
 lo_module_0_stmt_62181;
 lo_module_0_stmt_62182;
 lo_module_0_stmt_62183;
 lo_module_0_stmt_62184;
 lo_module_0_stmt_62185;
 lo_module_0_stmt_62186;
 lo_module_0_stmt_62187;
 lo_module_0_stmt_62188;
 lo_module_0_stmt_62189;
 lo_module_0_stmt_62190;
 lo_module_0_stmt_62191;
 lo_module_0_stmt_62192;
 lo_module_0_stmt_62193;
 lo_module_0_stmt_62194;
 lo_module_0_stmt_62195;
 lo_module_0_stmt_62196;
 lo_module_0_stmt_62197;
 lo_module_0_stmt_62198;
 lo_module_0_stmt_62199;
 lo_module_0_stmt_62200;
 lo_module_0_stmt_62201;
 lo_module_0_stmt_62202;
 lo_module_0_stmt_62203;
 lo_module_0_stmt_62204;
 lo_module_0_stmt_62205;
 lo_module_0_stmt_62206;
 lo_module_0_stmt_62207;
 lo_module_0_stmt_62208;
 lo_module_0_stmt_62209;
 lo_module_0_stmt_62210;
 lo_module_0_stmt_62211;
 lo_module_0_stmt_62212;
 lo_module_0_stmt_62213;
 lo_module_0_stmt_62214;
 lo_module_0_stmt_62215;
 lo_module_0_stmt_62216;
 lo_module_0_stmt_62217;
 lo_module_0_stmt_62218;
 lo_module_0_stmt_62219;
 lo_module_0_stmt_62220;
 lo_module_0_stmt_62221;
 lo_module_0_stmt_62222;
 lo_module_0_stmt_62223;
 lo_module_0_stmt_62224;
 lo_module_0_stmt_62225;
 lo_module_0_stmt_62226;
 lo_module_0_stmt_62227;
 lo_module_0_stmt_62228;
 lo_module_0_stmt_62229;
 lo_module_0_stmt_62230;
 lo_module_0_stmt_62231;
 lo_module_0_stmt_62232;
 lo_module_0_stmt_62233;
 lo_module_0_stmt_62234;
 lo_module_0_stmt_62235;
 lo_module_0_stmt_62236;
 lo_module_0_stmt_62237;
 lo_module_0_stmt_62238;
 lo_module_0_stmt_62239;
 lo_module_0_stmt_62240;
 lo_module_0_stmt_62241;
 lo_module_0_stmt_62242;
 lo_module_0_stmt_62243;
 lo_module_0_stmt_62244;
 lo_module_0_stmt_62245;
 lo_module_0_stmt_62246;
 lo_module_0_stmt_62247;
 lo_module_0_stmt_62248;
 lo_module_0_stmt_62249;
 lo_module_0_stmt_62250;
 lo_module_0_stmt_62251;
 lo_module_0_stmt_62252;
 lo_module_0_stmt_62253;
 lo_module_0_stmt_62254;
 lo_module_0_stmt_62255;
 lo_module_0_stmt_62256;
 lo_module_0_stmt_62257;
 lo_module_0_stmt_62258;
 lo_module_0_stmt_62259;
 lo_module_0_stmt_62260;
 lo_module_0_stmt_62261;
 lo_module_0_stmt_62262;
 lo_module_0_stmt_62263;
 lo_module_0_stmt_62264].
Lemma eval41728 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes41728 ->
 (Store.acc (41728%num) s) = recompute (referenceM (Store.acc (21061%num) s) (Store.acc (30761%num) s)).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E42862 E].
 destruct E as [E42861 E].
 destruct E as [E42860 E].
 destruct E as [E42859 E].
 destruct E as [E42740 E].
 destruct E as [E42858 E].
 destruct E as [E42857 E].
 destruct E as [E42774 E].
 destruct E as [E42726 E].
 destruct E as [E42856 E].
 destruct E as [E42855 E].
 destruct E as [E42852 E].
 destruct E as [E42854 E].
 destruct E as [E42853 E].
 destruct E as [E42851 E].
 destruct E as [E42848 E].
 destruct E as [E42850 E].
 destruct E as [E42849 E].
 destruct E as [E42847 E].
 destruct E as [E42840 E].
 destruct E as [E42846 E].
 destruct E as [E42845 E].
 destruct E as [E42842 E].
 destruct E as [E42844 E].
 destruct E as [E42843 E].
 destruct E as [E42841 E].
 destruct E as [E42839 E].
 destruct E as [E42824 E].
 destruct E as [E42838 E].
 destruct E as [E42837 E].
 destruct E as [E42834 E].
 destruct E as [E42836 E].
 destruct E as [E42835 E].
 destruct E as [E42833 E].
 destruct E as [E42826 E].
 destruct E as [E42832 E].
 destruct E as [E42831 E].
 destruct E as [E42828 E].
 destruct E as [E42830 E].
 destruct E as [E42829 E].
 destruct E as [E42827 E].
 destruct E as [E42825 E].
 destruct E as [E42823 E].
 destruct E as [E42792 E].
 destruct E as [E42822 E].
 destruct E as [E42821 E].
 destruct E as [E42818 E].
 destruct E as [E42820 E].
 destruct E as [E42819 E].
 destruct E as [E42817 E].
 destruct E as [E42810 E].
 destruct E as [E42816 E].
 destruct E as [E42815 E].
 destruct E as [E42812 E].
 destruct E as [E42814 E].
 destruct E as [E42813 E].
 destruct E as [E42811 E].
 destruct E as [E42809 E].
 destruct E as [E42794 E].
 destruct E as [E42808 E].
 destruct E as [E42807 E].
 destruct E as [E42804 E].
 destruct E as [E42806 E].
 destruct E as [E42805 E].
 destruct E as [E42803 E].
 destruct E as [E42796 E].
 destruct E as [E42802 E].
 destruct E as [E42801 E].
 destruct E as [E42798 E].
 destruct E as [E42800 E].
 destruct E as [E42799 E].
 destruct E as [E42797 E].
 destruct E as [E42795 E].
 destruct E as [E42793 E].
 destruct E as [E42791 E].
 destruct E as [E42729 E].
 destruct E as [E42790 E].
 destruct E as [E42789 E].
 destruct E as [E42786 E].
 destruct E as [E42788 E].
 destruct E as [E42787 E].
 destruct E as [E42785 E].
 destruct E as [E42778 E].
 destruct E as [E42784 E].
 destruct E as [E42783 E].
 destruct E as [E42780 E].
 destruct E as [E42782 E].
 destruct E as [E42781 E].
 destruct E as [E42779 E].
 destruct E as [E42777 E].
 destruct E as [E42764 E].
 destruct E as [E42776 E].
 destruct E as [E42775 E].
 destruct E as [E42773 E].
 destruct E as [E42766 E].
 destruct E as [E42772 E].
 destruct E as [E42771 E].
 destruct E as [E42768 E].
 destruct E as [E42770 E].
 destruct E as [E42769 E].
 destruct E as [E42767 E].
 destruct E as [E42765 E].
 destruct E as [E42763 E].
 destruct E as [E42731 E].
 destruct E as [E42762 E].
 destruct E as [E42761 E].
 destruct E as [E42758 E].
 destruct E as [E42760 E].
 destruct E as [E42759 E].
 destruct E as [E42757 E].
 destruct E as [E42750 E].
 destruct E as [E42756 E].
 destruct E as [E42755 E].
 destruct E as [E42752 E].
 destruct E as [E42754 E].
 destruct E as [E42753 E].
 destruct E as [E42751 E].
 destruct E as [E42749 E].
 destruct E as [E42733 E].
 destruct E as [E42748 E].
 destruct E as [E42747 E].
 destruct E as [E42744 E].
 destruct E as [E42746 E].
 destruct E as [E42745 E].
 destruct E as [E42743 E].
 destruct E as [E42735 E].
 destruct E as [E42742 E].
 destruct E as [E42741 E].
 destruct E as [E42737 E].
 destruct E as [E42739 E].
 destruct E as [E42738 E].
 destruct E as [E42736 E].
 destruct E as [E42734 E].
 destruct E as [E42732 E].
 destruct E as [E42730 E].
 destruct E as [E42728 E].
 destruct E as [E42727 E].
 destruct E as [E42725 E].
 destruct E as [E41728 E].
 have [T42862 V42862] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E42862 Logic.eq_refl.
 have A42861 := band_wire choices phase te s (42861%num) (21061%num) (42862%num) 64 _ E42861 T21061 T42862 V42862 Logic.eq_refl.
 have A42860 := band_literal choices phase te s (42860%num) (30761%num) 64 _ E42860 T30761 Logic.eq_refl.
 have A42859 := join choices phase te s (42859%num) (42861%num) (42860%num) _ _ E42859 A42861 A42860.
 pose merged := referenceM (Store.acc (21061%num) s) (Store.acc (30761%num) s).
 have M : field te s (42859%num) 64 merged := A42859.
 have H42859 := expand_field te s (42859%num) 64 merged M (size_union _ _).
 pose o := nth false merged.
 have H42740 : field te s (42740%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (42740%num) (42859%num) _ _ E42740 H42859 Logic.eq_refl.
 have H42858 : field te s (42858%num) 2 [::o 13;o 14] := cut_field choices phase te s (42858%num) (42740%num) _ _ 14 13 E42858 H42740.
 have H42857 : field te s (42857%num) 2 [::o 13;o 14] := copy_field choices phase te s (42857%num) (42858%num) _ _ E42857 H42858 Logic.eq_refl.
 have H42774 : field te s (42774%num) 2 [::o 13;o 14] := copy_field choices phase te s (42774%num) (42857%num) _ _ E42774 H42857 Logic.eq_refl.
 have H42726 : field te s (42726%num) 1 [::sd o].
 { have A := CSRPortDecode.CSRPortDecode.right choices phase te s (42726%num) (42774%num) 2 2 [::true;true] (Bcomp Beq) E42726 (proj1 H42774).
   rewrite (proj2 H42774) in A. split; first exact (proj1 E42726). exact A. }
 have H42856 : field te s (42856%num) 1 [::o 63] := cut_field choices phase te s (42856%num) (42740%num) _ _ 63 63 E42856 H42740.
 have H42855 : field te s (42855%num) 1 [::o 63] := copy_field choices phase te s (42855%num) (42856%num) _ _ E42855 H42856 Logic.eq_refl.
 have H42852 : field te s (42852%num) 1 [::o 63] := copy_field choices phase te s (42852%num) (42855%num) _ _ E42852 H42855 Logic.eq_refl.
 have H42854 : field te s (42854%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (42854%num) (42740%num) _ _ 62 43 E42854 H42740.
 have H42853 : field te s (42853%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (42853%num) (42854%num) _ _ E42853 H42854 Logic.eq_refl.
 have H42851 : field te s (42851%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (42851%num) (42853%num) _ _ E42851 H42853 Logic.eq_refl.
 have H42848 : field te s (42848%num) 21 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42848%num) (42852%num) (42851%num) _ _ _ _ E42848 H42852 H42851 Logic.eq_refl Logic.eq_refl.
 have H42850 : field te s (42850%num) 1 [::o 42] := cut_field choices phase te s (42850%num) (42740%num) _ _ 42 42 E42850 H42740.
 have H42849 : field te s (42849%num) 1 [::o 42] := copy_field choices phase te s (42849%num) (42850%num) _ _ E42849 H42850 Logic.eq_refl.
 have H42847 : field te s (42847%num) 1 [::o 42] := copy_field choices phase te s (42847%num) (42849%num) _ _ E42847 H42849 Logic.eq_refl.
 have H42840 : field te s (42840%num) 22 [::o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42840%num) (42848%num) (42847%num) _ _ _ _ E42840 H42848 H42847 Logic.eq_refl Logic.eq_refl.
 have H42846 : field te s (42846%num) 1 [::o 41] := cut_field choices phase te s (42846%num) (42740%num) _ _ 41 41 E42846 H42740.
 have H42845 : field te s (42845%num) 1 [::o 41] := copy_field choices phase te s (42845%num) (42846%num) _ _ E42845 H42846 Logic.eq_refl.
 have H42842 : field te s (42842%num) 1 [::o 41] := copy_field choices phase te s (42842%num) (42845%num) _ _ E42842 H42845 Logic.eq_refl.
 have H42844 : field te s (42844%num) 1 [::o 40] := cut_field choices phase te s (42844%num) (42740%num) _ _ 40 40 E42844 H42740.
 have H42843 : field te s (42843%num) 1 [::o 40] := copy_field choices phase te s (42843%num) (42844%num) _ _ E42843 H42844 Logic.eq_refl.
 have H42841 : field te s (42841%num) 1 [::o 40] := copy_field choices phase te s (42841%num) (42843%num) _ _ E42841 H42843 Logic.eq_refl.
 have H42839 : field te s (42839%num) 2 [::o 40;o 41] := glue choices phase te s (42839%num) (42842%num) (42841%num) _ _ _ _ E42839 H42842 H42841 Logic.eq_refl Logic.eq_refl.
 have H42824 : field te s (42824%num) 24 [::o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42824%num) (42840%num) (42839%num) _ _ _ _ E42824 H42840 H42839 Logic.eq_refl Logic.eq_refl.
 have H42838 : field te s (42838%num) 1 [::o 39] := cut_field choices phase te s (42838%num) (42740%num) _ _ 39 39 E42838 H42740.
 have H42837 : field te s (42837%num) 1 [::o 39] := copy_field choices phase te s (42837%num) (42838%num) _ _ E42837 H42838 Logic.eq_refl.
 have H42834 : field te s (42834%num) 1 [::o 39] := copy_field choices phase te s (42834%num) (42837%num) _ _ E42834 H42837 Logic.eq_refl.
 have H42836 : field te s (42836%num) 1 [::o 38] := cut_field choices phase te s (42836%num) (42740%num) _ _ 38 38 E42836 H42740.
 have H42835 : field te s (42835%num) 1 [::o 38] := copy_field choices phase te s (42835%num) (42836%num) _ _ E42835 H42836 Logic.eq_refl.
 have H42833 : field te s (42833%num) 1 [::o 38] := copy_field choices phase te s (42833%num) (42835%num) _ _ E42833 H42835 Logic.eq_refl.
 have H42826 : field te s (42826%num) 2 [::o 38;o 39] := glue choices phase te s (42826%num) (42834%num) (42833%num) _ _ _ _ E42826 H42834 H42833 Logic.eq_refl Logic.eq_refl.
 have H42832 : field te s (42832%num) 1 [::o 37] := cut_field choices phase te s (42832%num) (42740%num) _ _ 37 37 E42832 H42740.
 have H42831 : field te s (42831%num) 1 [::o 37] := copy_field choices phase te s (42831%num) (42832%num) _ _ E42831 H42832 Logic.eq_refl.
 have H42828 : field te s (42828%num) 1 [::o 37] := copy_field choices phase te s (42828%num) (42831%num) _ _ E42828 H42831 Logic.eq_refl.
 have H42830 : field te s (42830%num) 1 [::o 36] := cut_field choices phase te s (42830%num) (42740%num) _ _ 36 36 E42830 H42740.
 have H42829 : field te s (42829%num) 1 [::o 36] := copy_field choices phase te s (42829%num) (42830%num) _ _ E42829 H42830 Logic.eq_refl.
 have H42827 : field te s (42827%num) 1 [::o 36] := copy_field choices phase te s (42827%num) (42829%num) _ _ E42827 H42829 Logic.eq_refl.
 have H42825 : field te s (42825%num) 2 [::o 36;o 37] := glue choices phase te s (42825%num) (42828%num) (42827%num) _ _ _ _ E42825 H42828 H42827 Logic.eq_refl Logic.eq_refl.
 have H42823 : field te s (42823%num) 4 [::o 36;o 37;o 38;o 39] := glue choices phase te s (42823%num) (42826%num) (42825%num) _ _ _ _ E42823 H42826 H42825 Logic.eq_refl Logic.eq_refl.
 have H42792 : field te s (42792%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42792%num) (42824%num) (42823%num) _ _ _ _ E42792 H42824 H42823 Logic.eq_refl Logic.eq_refl.
 have H42822 : field te s (42822%num) 2 [::o 34;o 35] := cut_field choices phase te s (42822%num) (42740%num) _ _ 35 34 E42822 H42740.
 have H42821 : field te s (42821%num) 2 [::o 34;o 35] := copy_field choices phase te s (42821%num) (42822%num) _ _ E42821 H42822 Logic.eq_refl.
 have H42818 : field te s (42818%num) 2 [::o 34;o 35] := copy_field choices phase te s (42818%num) (42821%num) _ _ E42818 H42821 Logic.eq_refl.
 have H42820 : field te s (42820%num) 2 [::o 32;o 33] := cut_field choices phase te s (42820%num) (42740%num) _ _ 33 32 E42820 H42740.
 have H42819 : field te s (42819%num) 2 [::o 32;o 33] := copy_field choices phase te s (42819%num) (42820%num) _ _ E42819 H42820 Logic.eq_refl.
 have H42817 : field te s (42817%num) 2 [::o 32;o 33] := copy_field choices phase te s (42817%num) (42819%num) _ _ E42817 H42819 Logic.eq_refl.
 have H42810 : field te s (42810%num) 4 [::o 32;o 33;o 34;o 35] := glue choices phase te s (42810%num) (42818%num) (42817%num) _ _ _ _ E42810 H42818 H42817 Logic.eq_refl Logic.eq_refl.
 have H42816 : field te s (42816%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (42816%num) (42740%num) _ _ 31 25 E42816 H42740.
 have H42815 : field te s (42815%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (42815%num) (42816%num) _ _ E42815 H42816 Logic.eq_refl.
 have H42812 : field te s (42812%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (42812%num) (42815%num) _ _ E42812 H42815 Logic.eq_refl.
 have H42814 : field te s (42814%num) 1 [::o 24] := cut_field choices phase te s (42814%num) (42740%num) _ _ 24 24 E42814 H42740.
 have H42813 : field te s (42813%num) 1 [::o 24] := copy_field choices phase te s (42813%num) (42814%num) _ _ E42813 H42814 Logic.eq_refl.
 have H42811 : field te s (42811%num) 1 [::o 24] := copy_field choices phase te s (42811%num) (42813%num) _ _ E42811 H42813 Logic.eq_refl.
 have H42809 : field te s (42809%num) 8 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := glue choices phase te s (42809%num) (42812%num) (42811%num) _ _ _ _ E42809 H42812 H42811 Logic.eq_refl Logic.eq_refl.
 have H42794 : field te s (42794%num) 12 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (42794%num) (42810%num) (42809%num) _ _ _ _ E42794 H42810 H42809 Logic.eq_refl Logic.eq_refl.
 have H42808 : field te s (42808%num) 1 [::o 23] := cut_field choices phase te s (42808%num) (42740%num) _ _ 23 23 E42808 H42740.
 have H42807 : field te s (42807%num) 1 [::o 23] := copy_field choices phase te s (42807%num) (42808%num) _ _ E42807 H42808 Logic.eq_refl.
 have H42804 : field te s (42804%num) 1 [::o 23] := copy_field choices phase te s (42804%num) (42807%num) _ _ E42804 H42807 Logic.eq_refl.
 have H42806 : field te s (42806%num) 1 [::o 22] := cut_field choices phase te s (42806%num) (42740%num) _ _ 22 22 E42806 H42740.
 have H42805 : field te s (42805%num) 1 [::o 22] := copy_field choices phase te s (42805%num) (42806%num) _ _ E42805 H42806 Logic.eq_refl.
 have H42803 : field te s (42803%num) 1 [::o 22] := copy_field choices phase te s (42803%num) (42805%num) _ _ E42803 H42805 Logic.eq_refl.
 have H42796 : field te s (42796%num) 2 [::o 22;o 23] := glue choices phase te s (42796%num) (42804%num) (42803%num) _ _ _ _ E42796 H42804 H42803 Logic.eq_refl Logic.eq_refl.
 have H42802 : field te s (42802%num) 1 [::o 21] := cut_field choices phase te s (42802%num) (42740%num) _ _ 21 21 E42802 H42740.
 have H42801 : field te s (42801%num) 1 [::o 21] := copy_field choices phase te s (42801%num) (42802%num) _ _ E42801 H42802 Logic.eq_refl.
 have H42798 : field te s (42798%num) 1 [::o 21] := copy_field choices phase te s (42798%num) (42801%num) _ _ E42798 H42801 Logic.eq_refl.
 have H42800 : field te s (42800%num) 1 [::o 20] := cut_field choices phase te s (42800%num) (42740%num) _ _ 20 20 E42800 H42740.
 have H42799 : field te s (42799%num) 1 [::o 20] := copy_field choices phase te s (42799%num) (42800%num) _ _ E42799 H42800 Logic.eq_refl.
 have H42797 : field te s (42797%num) 1 [::o 20] := copy_field choices phase te s (42797%num) (42799%num) _ _ E42797 H42799 Logic.eq_refl.
 have H42795 : field te s (42795%num) 2 [::o 20;o 21] := glue choices phase te s (42795%num) (42798%num) (42797%num) _ _ _ _ E42795 H42798 H42797 Logic.eq_refl Logic.eq_refl.
 have H42793 : field te s (42793%num) 4 [::o 20;o 21;o 22;o 23] := glue choices phase te s (42793%num) (42796%num) (42795%num) _ _ _ _ E42793 H42796 H42795 Logic.eq_refl Logic.eq_refl.
 have H42791 : field te s (42791%num) 16 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (42791%num) (42794%num) (42793%num) _ _ _ _ E42791 H42794 H42793 Logic.eq_refl Logic.eq_refl.
 have H42729 : field te s (42729%num) 44 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42729%num) (42792%num) (42791%num) _ _ _ _ E42729 H42792 H42791 Logic.eq_refl Logic.eq_refl.
 have H42790 : field te s (42790%num) 1 [::o 19] := cut_field choices phase te s (42790%num) (42740%num) _ _ 19 19 E42790 H42740.
 have H42789 : field te s (42789%num) 1 [::o 19] := copy_field choices phase te s (42789%num) (42790%num) _ _ E42789 H42790 Logic.eq_refl.
 have H42786 : field te s (42786%num) 1 [::o 19] := copy_field choices phase te s (42786%num) (42789%num) _ _ E42786 H42789 Logic.eq_refl.
 have H42788 : field te s (42788%num) 1 [::o 18] := cut_field choices phase te s (42788%num) (42740%num) _ _ 18 18 E42788 H42740.
 have H42787 : field te s (42787%num) 1 [::o 18] := copy_field choices phase te s (42787%num) (42788%num) _ _ E42787 H42788 Logic.eq_refl.
 have H42785 : field te s (42785%num) 1 [::o 18] := copy_field choices phase te s (42785%num) (42787%num) _ _ E42785 H42787 Logic.eq_refl.
 have H42778 : field te s (42778%num) 2 [::o 18;o 19] := glue choices phase te s (42778%num) (42786%num) (42785%num) _ _ _ _ E42778 H42786 H42785 Logic.eq_refl Logic.eq_refl.
 have H42784 : field te s (42784%num) 1 [::o 17] := cut_field choices phase te s (42784%num) (42740%num) _ _ 17 17 E42784 H42740.
 have H42783 : field te s (42783%num) 1 [::o 17] := copy_field choices phase te s (42783%num) (42784%num) _ _ E42783 H42784 Logic.eq_refl.
 have H42780 : field te s (42780%num) 1 [::o 17] := copy_field choices phase te s (42780%num) (42783%num) _ _ E42780 H42783 Logic.eq_refl.
 have H42782 : field te s (42782%num) 2 [::o 15;o 16] := cut_field choices phase te s (42782%num) (42740%num) _ _ 16 15 E42782 H42740.
 have H42781 : field te s (42781%num) 2 [::o 15;o 16] := copy_field choices phase te s (42781%num) (42782%num) _ _ E42781 H42782 Logic.eq_refl.
 have H42779 : field te s (42779%num) 2 [::o 15;o 16] := copy_field choices phase te s (42779%num) (42781%num) _ _ E42779 H42781 Logic.eq_refl.
 have H42777 : field te s (42777%num) 3 [::o 15;o 16;o 17] := glue choices phase te s (42777%num) (42780%num) (42779%num) _ _ _ _ E42777 H42780 H42779 Logic.eq_refl Logic.eq_refl.
 have H42764 : field te s (42764%num) 5 [::o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42764%num) (42778%num) (42777%num) _ _ _ _ E42764 H42778 H42777 Logic.eq_refl Logic.eq_refl.
 have H42776 : field te s (42776%num) 2 [::o 11;o 12] := cut_field choices phase te s (42776%num) (42740%num) _ _ 12 11 E42776 H42740.
 have H42775 : field te s (42775%num) 2 [::o 11;o 12] := copy_field choices phase te s (42775%num) (42776%num) _ _ E42775 H42776 Logic.eq_refl.
 have H42773 : field te s (42773%num) 2 [::o 11;o 12] := copy_field choices phase te s (42773%num) (42775%num) _ _ E42773 H42775 Logic.eq_refl.
 have H42766 : field te s (42766%num) 4 [::o 11;o 12;o 13;o 14] := glue choices phase te s (42766%num) (42774%num) (42773%num) _ _ _ _ E42766 H42774 H42773 Logic.eq_refl Logic.eq_refl.
 have H42772 : field te s (42772%num) 2 [::o 9;o 10] := cut_field choices phase te s (42772%num) (42740%num) _ _ 10 9 E42772 H42740.
 have H42771 : field te s (42771%num) 2 [::o 9;o 10] := copy_field choices phase te s (42771%num) (42772%num) _ _ E42771 H42772 Logic.eq_refl.
 have H42768 : field te s (42768%num) 2 [::o 9;o 10] := copy_field choices phase te s (42768%num) (42771%num) _ _ E42768 H42771 Logic.eq_refl.
 have H42770 : field te s (42770%num) 1 [::o 8] := cut_field choices phase te s (42770%num) (42740%num) _ _ 8 8 E42770 H42740.
 have H42769 : field te s (42769%num) 1 [::o 8] := copy_field choices phase te s (42769%num) (42770%num) _ _ E42769 H42770 Logic.eq_refl.
 have H42767 : field te s (42767%num) 1 [::o 8] := copy_field choices phase te s (42767%num) (42769%num) _ _ E42767 H42769 Logic.eq_refl.
 have H42765 : field te s (42765%num) 3 [::o 8;o 9;o 10] := glue choices phase te s (42765%num) (42768%num) (42767%num) _ _ _ _ E42765 H42768 H42767 Logic.eq_refl Logic.eq_refl.
 have H42763 : field te s (42763%num) 7 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (42763%num) (42766%num) (42765%num) _ _ _ _ E42763 H42766 H42765 Logic.eq_refl Logic.eq_refl.
 have H42731 : field te s (42731%num) 12 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42731%num) (42764%num) (42763%num) _ _ _ _ E42731 H42764 H42763 Logic.eq_refl Logic.eq_refl.
 have H42762 : field te s (42762%num) 1 [::o 7] := cut_field choices phase te s (42762%num) (42740%num) _ _ 7 7 E42762 H42740.
 have H42761 : field te s (42761%num) 1 [::o 7] := copy_field choices phase te s (42761%num) (42762%num) _ _ E42761 H42762 Logic.eq_refl.
 have H42758 : field te s (42758%num) 1 [::o 7] := copy_field choices phase te s (42758%num) (42761%num) _ _ E42758 H42761 Logic.eq_refl.
 have H42760 : field te s (42760%num) 1 [::o 6] := cut_field choices phase te s (42760%num) (42740%num) _ _ 6 6 E42760 H42740.
 have H42759 : field te s (42759%num) 1 [::o 6] := copy_field choices phase te s (42759%num) (42760%num) _ _ E42759 H42760 Logic.eq_refl.
 have H42757 : field te s (42757%num) 1 [::o 6] := copy_field choices phase te s (42757%num) (42759%num) _ _ E42757 H42759 Logic.eq_refl.
 have H42750 : field te s (42750%num) 2 [::o 6;o 7] := glue choices phase te s (42750%num) (42758%num) (42757%num) _ _ _ _ E42750 H42758 H42757 Logic.eq_refl Logic.eq_refl.
 have H42756 : field te s (42756%num) 1 [::o 5] := cut_field choices phase te s (42756%num) (42740%num) _ _ 5 5 E42756 H42740.
 have H42755 : field te s (42755%num) 1 [::o 5] := copy_field choices phase te s (42755%num) (42756%num) _ _ E42755 H42756 Logic.eq_refl.
 have H42752 : field te s (42752%num) 1 [::o 5] := copy_field choices phase te s (42752%num) (42755%num) _ _ E42752 H42755 Logic.eq_refl.
 have H42754 : field te s (42754%num) 1 [::o 4] := cut_field choices phase te s (42754%num) (42740%num) _ _ 4 4 E42754 H42740.
 have H42753 : field te s (42753%num) 1 [::o 4] := copy_field choices phase te s (42753%num) (42754%num) _ _ E42753 H42754 Logic.eq_refl.
 have H42751 : field te s (42751%num) 1 [::o 4] := copy_field choices phase te s (42751%num) (42753%num) _ _ E42751 H42753 Logic.eq_refl.
 have H42749 : field te s (42749%num) 2 [::o 4;o 5] := glue choices phase te s (42749%num) (42752%num) (42751%num) _ _ _ _ E42749 H42752 H42751 Logic.eq_refl Logic.eq_refl.
 have H42733 : field te s (42733%num) 4 [::o 4;o 5;o 6;o 7] := glue choices phase te s (42733%num) (42750%num) (42749%num) _ _ _ _ E42733 H42750 H42749 Logic.eq_refl Logic.eq_refl.
 have H42748 : field te s (42748%num) 1 [::o 3] := cut_field choices phase te s (42748%num) (42740%num) _ _ 3 3 E42748 H42740.
 have H42747 : field te s (42747%num) 1 [::o 3] := copy_field choices phase te s (42747%num) (42748%num) _ _ E42747 H42748 Logic.eq_refl.
 have H42744 : field te s (42744%num) 1 [::o 3] := copy_field choices phase te s (42744%num) (42747%num) _ _ E42744 H42747 Logic.eq_refl.
 have H42746 : field te s (42746%num) 1 [::o 2] := cut_field choices phase te s (42746%num) (42740%num) _ _ 2 2 E42746 H42740.
 have H42745 : field te s (42745%num) 1 [::o 2] := copy_field choices phase te s (42745%num) (42746%num) _ _ E42745 H42746 Logic.eq_refl.
 have H42743 : field te s (42743%num) 1 [::o 2] := copy_field choices phase te s (42743%num) (42745%num) _ _ E42743 H42745 Logic.eq_refl.
 have H42735 : field te s (42735%num) 2 [::o 2;o 3] := glue choices phase te s (42735%num) (42744%num) (42743%num) _ _ _ _ E42735 H42744 H42743 Logic.eq_refl Logic.eq_refl.
 have H42742 : field te s (42742%num) 1 [::o 1] := cut_field choices phase te s (42742%num) (42740%num) _ _ 1 1 E42742 H42740.
 have H42741 : field te s (42741%num) 1 [::o 1] := copy_field choices phase te s (42741%num) (42742%num) _ _ E42741 H42742 Logic.eq_refl.
 have H42737 : field te s (42737%num) 1 [::o 1] := copy_field choices phase te s (42737%num) (42741%num) _ _ E42737 H42741 Logic.eq_refl.
 have H42739 : field te s (42739%num) 1 [::o 0] := cut_field choices phase te s (42739%num) (42740%num) _ _ 0 0 E42739 H42740.
 have H42738 : field te s (42738%num) 1 [::o 0] := copy_field choices phase te s (42738%num) (42739%num) _ _ E42738 H42739 Logic.eq_refl.
 have H42736 : field te s (42736%num) 1 [::o 0] := copy_field choices phase te s (42736%num) (42738%num) _ _ E42736 H42738 Logic.eq_refl.
 have H42734 : field te s (42734%num) 2 [::o 0;o 1] := glue choices phase te s (42734%num) (42737%num) (42736%num) _ _ _ _ E42734 H42737 H42736 Logic.eq_refl Logic.eq_refl.
 have H42732 : field te s (42732%num) 4 [::o 0;o 1;o 2;o 3] := glue choices phase te s (42732%num) (42735%num) (42734%num) _ _ _ _ E42732 H42735 H42734 Logic.eq_refl Logic.eq_refl.
 have H42730 : field te s (42730%num) 8 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7] := glue choices phase te s (42730%num) (42733%num) (42732%num) _ _ _ _ E42730 H42733 H42732 Logic.eq_refl Logic.eq_refl.
 have H42728 : field te s (42728%num) 20 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42728%num) (42731%num) (42730%num) _ _ _ _ E42728 H42731 H42730 Logic.eq_refl Logic.eq_refl.
 have H42727 : field te s (42727%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42727%num) (42729%num) (42728%num) _ _ _ _ E42727 H42729 H42728 Logic.eq_refl Logic.eq_refl.
 have H42725 : field te s (42725%num) 63 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (42725%num) (42727%num) _ _ 62 0 E42725 H42727.
 have H41728 : field te s (41728%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;sd o] := glue choices phase te s (41728%num) (42726%num) (42725%num) _ _ _ _ E41728 H42726 H42725 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H41728).
Qed.
Definition nodes41734 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_62266;
 lo_module_0_stmt_62267;
 lo_module_0_stmt_62268;
 lo_module_0_stmt_62269;
 lo_module_0_stmt_62270;
 lo_module_0_stmt_62271;
 lo_module_0_stmt_62272;
 lo_module_0_stmt_62273;
 lo_module_0_stmt_62274;
 lo_module_0_stmt_62275;
 lo_module_0_stmt_62276;
 lo_module_0_stmt_62277;
 lo_module_0_stmt_62278;
 lo_module_0_stmt_62279;
 lo_module_0_stmt_62280;
 lo_module_0_stmt_62281;
 lo_module_0_stmt_62282;
 lo_module_0_stmt_62283;
 lo_module_0_stmt_62284;
 lo_module_0_stmt_62285;
 lo_module_0_stmt_62286;
 lo_module_0_stmt_62287;
 lo_module_0_stmt_62288;
 lo_module_0_stmt_62289;
 lo_module_0_stmt_62290;
 lo_module_0_stmt_62291;
 lo_module_0_stmt_62292;
 lo_module_0_stmt_62293;
 lo_module_0_stmt_62294;
 lo_module_0_stmt_62295;
 lo_module_0_stmt_62296;
 lo_module_0_stmt_62297;
 lo_module_0_stmt_62298;
 lo_module_0_stmt_62299;
 lo_module_0_stmt_62300;
 lo_module_0_stmt_62301;
 lo_module_0_stmt_62302;
 lo_module_0_stmt_62303;
 lo_module_0_stmt_62304;
 lo_module_0_stmt_62305;
 lo_module_0_stmt_62306;
 lo_module_0_stmt_62307;
 lo_module_0_stmt_62308;
 lo_module_0_stmt_62309;
 lo_module_0_stmt_62310;
 lo_module_0_stmt_62311;
 lo_module_0_stmt_62312;
 lo_module_0_stmt_62313;
 lo_module_0_stmt_62314;
 lo_module_0_stmt_62315;
 lo_module_0_stmt_62316;
 lo_module_0_stmt_62317;
 lo_module_0_stmt_62318;
 lo_module_0_stmt_62319;
 lo_module_0_stmt_62320;
 lo_module_0_stmt_62321;
 lo_module_0_stmt_62322;
 lo_module_0_stmt_62323;
 lo_module_0_stmt_62324;
 lo_module_0_stmt_62325;
 lo_module_0_stmt_62326;
 lo_module_0_stmt_62327;
 lo_module_0_stmt_62328;
 lo_module_0_stmt_62329;
 lo_module_0_stmt_62330;
 lo_module_0_stmt_62331;
 lo_module_0_stmt_62332;
 lo_module_0_stmt_62333;
 lo_module_0_stmt_62334;
 lo_module_0_stmt_62335;
 lo_module_0_stmt_62336;
 lo_module_0_stmt_62337;
 lo_module_0_stmt_62338;
 lo_module_0_stmt_62339;
 lo_module_0_stmt_62340;
 lo_module_0_stmt_62341;
 lo_module_0_stmt_62342;
 lo_module_0_stmt_62343;
 lo_module_0_stmt_62344;
 lo_module_0_stmt_62345;
 lo_module_0_stmt_62346;
 lo_module_0_stmt_62347;
 lo_module_0_stmt_62348;
 lo_module_0_stmt_62349;
 lo_module_0_stmt_62350;
 lo_module_0_stmt_62351;
 lo_module_0_stmt_62352;
 lo_module_0_stmt_62353;
 lo_module_0_stmt_62354;
 lo_module_0_stmt_62355;
 lo_module_0_stmt_62356;
 lo_module_0_stmt_62357;
 lo_module_0_stmt_62358;
 lo_module_0_stmt_62359;
 lo_module_0_stmt_62360;
 lo_module_0_stmt_62361;
 lo_module_0_stmt_62362;
 lo_module_0_stmt_62363;
 lo_module_0_stmt_62364;
 lo_module_0_stmt_62365;
 lo_module_0_stmt_62366;
 lo_module_0_stmt_62367;
 lo_module_0_stmt_62368;
 lo_module_0_stmt_62369;
 lo_module_0_stmt_62370;
 lo_module_0_stmt_62371;
 lo_module_0_stmt_62372;
 lo_module_0_stmt_62373;
 lo_module_0_stmt_62374;
 lo_module_0_stmt_62375;
 lo_module_0_stmt_62376;
 lo_module_0_stmt_62377;
 lo_module_0_stmt_62378;
 lo_module_0_stmt_62379;
 lo_module_0_stmt_62380;
 lo_module_0_stmt_62381;
 lo_module_0_stmt_62382;
 lo_module_0_stmt_62383;
 lo_module_0_stmt_62384;
 lo_module_0_stmt_62385;
 lo_module_0_stmt_62386;
 lo_module_0_stmt_62387;
 lo_module_0_stmt_62388;
 lo_module_0_stmt_62389;
 lo_module_0_stmt_62390;
 lo_module_0_stmt_62391;
 lo_module_0_stmt_62392;
 lo_module_0_stmt_62393;
 lo_module_0_stmt_62394;
 lo_module_0_stmt_62395;
 lo_module_0_stmt_62396;
 lo_module_0_stmt_62397;
 lo_module_0_stmt_62398;
 lo_module_0_stmt_62399;
 lo_module_0_stmt_62400;
 lo_module_0_stmt_62401;
 lo_module_0_stmt_62402;
 lo_module_0_stmt_62403;
 lo_module_0_stmt_62404].
Lemma eval41734 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes41734 ->
 (Store.acc (41734%num) s) = recompute (referenceS (Store.acc (21061%num) s) (Store.acc (30757%num) s)).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E42724 E].
 destruct E as [E42723 E].
 destruct E as [E42722 E].
 destruct E as [E42721 E].
 destruct E as [E42602 E].
 destruct E as [E42720 E].
 destruct E as [E42719 E].
 destruct E as [E42636 E].
 destruct E as [E42588 E].
 destruct E as [E42718 E].
 destruct E as [E42717 E].
 destruct E as [E42714 E].
 destruct E as [E42716 E].
 destruct E as [E42715 E].
 destruct E as [E42713 E].
 destruct E as [E42710 E].
 destruct E as [E42712 E].
 destruct E as [E42711 E].
 destruct E as [E42709 E].
 destruct E as [E42702 E].
 destruct E as [E42708 E].
 destruct E as [E42707 E].
 destruct E as [E42704 E].
 destruct E as [E42706 E].
 destruct E as [E42705 E].
 destruct E as [E42703 E].
 destruct E as [E42701 E].
 destruct E as [E42686 E].
 destruct E as [E42700 E].
 destruct E as [E42699 E].
 destruct E as [E42696 E].
 destruct E as [E42698 E].
 destruct E as [E42697 E].
 destruct E as [E42695 E].
 destruct E as [E42688 E].
 destruct E as [E42694 E].
 destruct E as [E42693 E].
 destruct E as [E42690 E].
 destruct E as [E42692 E].
 destruct E as [E42691 E].
 destruct E as [E42689 E].
 destruct E as [E42687 E].
 destruct E as [E42685 E].
 destruct E as [E42654 E].
 destruct E as [E42684 E].
 destruct E as [E42683 E].
 destruct E as [E42680 E].
 destruct E as [E42682 E].
 destruct E as [E42681 E].
 destruct E as [E42679 E].
 destruct E as [E42672 E].
 destruct E as [E42678 E].
 destruct E as [E42677 E].
 destruct E as [E42674 E].
 destruct E as [E42676 E].
 destruct E as [E42675 E].
 destruct E as [E42673 E].
 destruct E as [E42671 E].
 destruct E as [E42656 E].
 destruct E as [E42670 E].
 destruct E as [E42669 E].
 destruct E as [E42666 E].
 destruct E as [E42668 E].
 destruct E as [E42667 E].
 destruct E as [E42665 E].
 destruct E as [E42658 E].
 destruct E as [E42664 E].
 destruct E as [E42663 E].
 destruct E as [E42660 E].
 destruct E as [E42662 E].
 destruct E as [E42661 E].
 destruct E as [E42659 E].
 destruct E as [E42657 E].
 destruct E as [E42655 E].
 destruct E as [E42653 E].
 destruct E as [E42591 E].
 destruct E as [E42652 E].
 destruct E as [E42651 E].
 destruct E as [E42648 E].
 destruct E as [E42650 E].
 destruct E as [E42649 E].
 destruct E as [E42647 E].
 destruct E as [E42640 E].
 destruct E as [E42646 E].
 destruct E as [E42645 E].
 destruct E as [E42642 E].
 destruct E as [E42644 E].
 destruct E as [E42643 E].
 destruct E as [E42641 E].
 destruct E as [E42639 E].
 destruct E as [E42626 E].
 destruct E as [E42638 E].
 destruct E as [E42637 E].
 destruct E as [E42635 E].
 destruct E as [E42628 E].
 destruct E as [E42634 E].
 destruct E as [E42633 E].
 destruct E as [E42630 E].
 destruct E as [E42632 E].
 destruct E as [E42631 E].
 destruct E as [E42629 E].
 destruct E as [E42627 E].
 destruct E as [E42625 E].
 destruct E as [E42593 E].
 destruct E as [E42624 E].
 destruct E as [E42623 E].
 destruct E as [E42620 E].
 destruct E as [E42622 E].
 destruct E as [E42621 E].
 destruct E as [E42619 E].
 destruct E as [E42612 E].
 destruct E as [E42618 E].
 destruct E as [E42617 E].
 destruct E as [E42614 E].
 destruct E as [E42616 E].
 destruct E as [E42615 E].
 destruct E as [E42613 E].
 destruct E as [E42611 E].
 destruct E as [E42595 E].
 destruct E as [E42610 E].
 destruct E as [E42609 E].
 destruct E as [E42606 E].
 destruct E as [E42608 E].
 destruct E as [E42607 E].
 destruct E as [E42605 E].
 destruct E as [E42597 E].
 destruct E as [E42604 E].
 destruct E as [E42603 E].
 destruct E as [E42599 E].
 destruct E as [E42601 E].
 destruct E as [E42600 E].
 destruct E as [E42598 E].
 destruct E as [E42596 E].
 destruct E as [E42594 E].
 destruct E as [E42592 E].
 destruct E as [E42590 E].
 destruct E as [E42589 E].
 destruct E as [E42587 E].
 destruct E as [E41734 E].
 have [T42724 V42724] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E42724 Logic.eq_refl.
 have A42723 := band_wire choices phase te s (42723%num) (21061%num) (42724%num) 64 _ E42723 T21061 T42724 V42724 Logic.eq_refl.
 have A42722 := band_literal choices phase te s (42722%num) (30757%num) 64 _ E42722 T30757 Logic.eq_refl.
 have A42721 := join choices phase te s (42721%num) (42723%num) (42722%num) _ _ E42721 A42723 A42722.
 pose merged := referenceS (Store.acc (21061%num) s) (Store.acc (30757%num) s).
 have M : field te s (42721%num) 64 merged := A42721.
 have H42721 := expand_field te s (42721%num) 64 merged M (size_union _ _).
 pose o := nth false merged.
 have H42602 : field te s (42602%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (42602%num) (42721%num) _ _ E42602 H42721 Logic.eq_refl.
 have H42720 : field te s (42720%num) 2 [::o 13;o 14] := cut_field choices phase te s (42720%num) (42602%num) _ _ 14 13 E42720 H42602.
 have H42719 : field te s (42719%num) 2 [::o 13;o 14] := copy_field choices phase te s (42719%num) (42720%num) _ _ E42719 H42720 Logic.eq_refl.
 have H42636 : field te s (42636%num) 2 [::o 13;o 14] := copy_field choices phase te s (42636%num) (42719%num) _ _ E42636 H42719 Logic.eq_refl.
 have H42588 : field te s (42588%num) 1 [::sd o].
 { have A := CSRPortDecode.CSRPortDecode.right choices phase te s (42588%num) (42636%num) 2 2 [::true;true] (Bcomp Beq) E42588 (proj1 H42636).
   rewrite (proj2 H42636) in A. split; first exact (proj1 E42588). exact A. }
 have H42718 : field te s (42718%num) 1 [::o 63] := cut_field choices phase te s (42718%num) (42602%num) _ _ 63 63 E42718 H42602.
 have H42717 : field te s (42717%num) 1 [::o 63] := copy_field choices phase te s (42717%num) (42718%num) _ _ E42717 H42718 Logic.eq_refl.
 have H42714 : field te s (42714%num) 1 [::o 63] := copy_field choices phase te s (42714%num) (42717%num) _ _ E42714 H42717 Logic.eq_refl.
 have H42716 : field te s (42716%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (42716%num) (42602%num) _ _ 62 43 E42716 H42602.
 have H42715 : field te s (42715%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (42715%num) (42716%num) _ _ E42715 H42716 Logic.eq_refl.
 have H42713 : field te s (42713%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (42713%num) (42715%num) _ _ E42713 H42715 Logic.eq_refl.
 have H42710 : field te s (42710%num) 21 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42710%num) (42714%num) (42713%num) _ _ _ _ E42710 H42714 H42713 Logic.eq_refl Logic.eq_refl.
 have H42712 : field te s (42712%num) 1 [::o 42] := cut_field choices phase te s (42712%num) (42602%num) _ _ 42 42 E42712 H42602.
 have H42711 : field te s (42711%num) 1 [::o 42] := copy_field choices phase te s (42711%num) (42712%num) _ _ E42711 H42712 Logic.eq_refl.
 have H42709 : field te s (42709%num) 1 [::o 42] := copy_field choices phase te s (42709%num) (42711%num) _ _ E42709 H42711 Logic.eq_refl.
 have H42702 : field te s (42702%num) 22 [::o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42702%num) (42710%num) (42709%num) _ _ _ _ E42702 H42710 H42709 Logic.eq_refl Logic.eq_refl.
 have H42708 : field te s (42708%num) 1 [::o 41] := cut_field choices phase te s (42708%num) (42602%num) _ _ 41 41 E42708 H42602.
 have H42707 : field te s (42707%num) 1 [::o 41] := copy_field choices phase te s (42707%num) (42708%num) _ _ E42707 H42708 Logic.eq_refl.
 have H42704 : field te s (42704%num) 1 [::o 41] := copy_field choices phase te s (42704%num) (42707%num) _ _ E42704 H42707 Logic.eq_refl.
 have H42706 : field te s (42706%num) 1 [::o 40] := cut_field choices phase te s (42706%num) (42602%num) _ _ 40 40 E42706 H42602.
 have H42705 : field te s (42705%num) 1 [::o 40] := copy_field choices phase te s (42705%num) (42706%num) _ _ E42705 H42706 Logic.eq_refl.
 have H42703 : field te s (42703%num) 1 [::o 40] := copy_field choices phase te s (42703%num) (42705%num) _ _ E42703 H42705 Logic.eq_refl.
 have H42701 : field te s (42701%num) 2 [::o 40;o 41] := glue choices phase te s (42701%num) (42704%num) (42703%num) _ _ _ _ E42701 H42704 H42703 Logic.eq_refl Logic.eq_refl.
 have H42686 : field te s (42686%num) 24 [::o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42686%num) (42702%num) (42701%num) _ _ _ _ E42686 H42702 H42701 Logic.eq_refl Logic.eq_refl.
 have H42700 : field te s (42700%num) 1 [::o 39] := cut_field choices phase te s (42700%num) (42602%num) _ _ 39 39 E42700 H42602.
 have H42699 : field te s (42699%num) 1 [::o 39] := copy_field choices phase te s (42699%num) (42700%num) _ _ E42699 H42700 Logic.eq_refl.
 have H42696 : field te s (42696%num) 1 [::o 39] := copy_field choices phase te s (42696%num) (42699%num) _ _ E42696 H42699 Logic.eq_refl.
 have H42698 : field te s (42698%num) 1 [::o 38] := cut_field choices phase te s (42698%num) (42602%num) _ _ 38 38 E42698 H42602.
 have H42697 : field te s (42697%num) 1 [::o 38] := copy_field choices phase te s (42697%num) (42698%num) _ _ E42697 H42698 Logic.eq_refl.
 have H42695 : field te s (42695%num) 1 [::o 38] := copy_field choices phase te s (42695%num) (42697%num) _ _ E42695 H42697 Logic.eq_refl.
 have H42688 : field te s (42688%num) 2 [::o 38;o 39] := glue choices phase te s (42688%num) (42696%num) (42695%num) _ _ _ _ E42688 H42696 H42695 Logic.eq_refl Logic.eq_refl.
 have H42694 : field te s (42694%num) 1 [::o 37] := cut_field choices phase te s (42694%num) (42602%num) _ _ 37 37 E42694 H42602.
 have H42693 : field te s (42693%num) 1 [::o 37] := copy_field choices phase te s (42693%num) (42694%num) _ _ E42693 H42694 Logic.eq_refl.
 have H42690 : field te s (42690%num) 1 [::o 37] := copy_field choices phase te s (42690%num) (42693%num) _ _ E42690 H42693 Logic.eq_refl.
 have H42692 : field te s (42692%num) 1 [::o 36] := cut_field choices phase te s (42692%num) (42602%num) _ _ 36 36 E42692 H42602.
 have H42691 : field te s (42691%num) 1 [::o 36] := copy_field choices phase te s (42691%num) (42692%num) _ _ E42691 H42692 Logic.eq_refl.
 have H42689 : field te s (42689%num) 1 [::o 36] := copy_field choices phase te s (42689%num) (42691%num) _ _ E42689 H42691 Logic.eq_refl.
 have H42687 : field te s (42687%num) 2 [::o 36;o 37] := glue choices phase te s (42687%num) (42690%num) (42689%num) _ _ _ _ E42687 H42690 H42689 Logic.eq_refl Logic.eq_refl.
 have H42685 : field te s (42685%num) 4 [::o 36;o 37;o 38;o 39] := glue choices phase te s (42685%num) (42688%num) (42687%num) _ _ _ _ E42685 H42688 H42687 Logic.eq_refl Logic.eq_refl.
 have H42654 : field te s (42654%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42654%num) (42686%num) (42685%num) _ _ _ _ E42654 H42686 H42685 Logic.eq_refl Logic.eq_refl.
 have H42684 : field te s (42684%num) 2 [::o 34;o 35] := cut_field choices phase te s (42684%num) (42602%num) _ _ 35 34 E42684 H42602.
 have H42683 : field te s (42683%num) 2 [::o 34;o 35] := copy_field choices phase te s (42683%num) (42684%num) _ _ E42683 H42684 Logic.eq_refl.
 have H42680 : field te s (42680%num) 2 [::o 34;o 35] := copy_field choices phase te s (42680%num) (42683%num) _ _ E42680 H42683 Logic.eq_refl.
 have H42682 : field te s (42682%num) 2 [::o 32;o 33] := cut_field choices phase te s (42682%num) (42602%num) _ _ 33 32 E42682 H42602.
 have H42681 : field te s (42681%num) 2 [::o 32;o 33] := copy_field choices phase te s (42681%num) (42682%num) _ _ E42681 H42682 Logic.eq_refl.
 have H42679 : field te s (42679%num) 2 [::o 32;o 33] := copy_field choices phase te s (42679%num) (42681%num) _ _ E42679 H42681 Logic.eq_refl.
 have H42672 : field te s (42672%num) 4 [::o 32;o 33;o 34;o 35] := glue choices phase te s (42672%num) (42680%num) (42679%num) _ _ _ _ E42672 H42680 H42679 Logic.eq_refl Logic.eq_refl.
 have H42678 : field te s (42678%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (42678%num) (42602%num) _ _ 31 25 E42678 H42602.
 have H42677 : field te s (42677%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (42677%num) (42678%num) _ _ E42677 H42678 Logic.eq_refl.
 have H42674 : field te s (42674%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (42674%num) (42677%num) _ _ E42674 H42677 Logic.eq_refl.
 have H42676 : field te s (42676%num) 1 [::o 24] := cut_field choices phase te s (42676%num) (42602%num) _ _ 24 24 E42676 H42602.
 have H42675 : field te s (42675%num) 1 [::o 24] := copy_field choices phase te s (42675%num) (42676%num) _ _ E42675 H42676 Logic.eq_refl.
 have H42673 : field te s (42673%num) 1 [::o 24] := copy_field choices phase te s (42673%num) (42675%num) _ _ E42673 H42675 Logic.eq_refl.
 have H42671 : field te s (42671%num) 8 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := glue choices phase te s (42671%num) (42674%num) (42673%num) _ _ _ _ E42671 H42674 H42673 Logic.eq_refl Logic.eq_refl.
 have H42656 : field te s (42656%num) 12 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (42656%num) (42672%num) (42671%num) _ _ _ _ E42656 H42672 H42671 Logic.eq_refl Logic.eq_refl.
 have H42670 : field te s (42670%num) 1 [::o 23] := cut_field choices phase te s (42670%num) (42602%num) _ _ 23 23 E42670 H42602.
 have H42669 : field te s (42669%num) 1 [::o 23] := copy_field choices phase te s (42669%num) (42670%num) _ _ E42669 H42670 Logic.eq_refl.
 have H42666 : field te s (42666%num) 1 [::o 23] := copy_field choices phase te s (42666%num) (42669%num) _ _ E42666 H42669 Logic.eq_refl.
 have H42668 : field te s (42668%num) 1 [::o 22] := cut_field choices phase te s (42668%num) (42602%num) _ _ 22 22 E42668 H42602.
 have H42667 : field te s (42667%num) 1 [::o 22] := copy_field choices phase te s (42667%num) (42668%num) _ _ E42667 H42668 Logic.eq_refl.
 have H42665 : field te s (42665%num) 1 [::o 22] := copy_field choices phase te s (42665%num) (42667%num) _ _ E42665 H42667 Logic.eq_refl.
 have H42658 : field te s (42658%num) 2 [::o 22;o 23] := glue choices phase te s (42658%num) (42666%num) (42665%num) _ _ _ _ E42658 H42666 H42665 Logic.eq_refl Logic.eq_refl.
 have H42664 : field te s (42664%num) 1 [::o 21] := cut_field choices phase te s (42664%num) (42602%num) _ _ 21 21 E42664 H42602.
 have H42663 : field te s (42663%num) 1 [::o 21] := copy_field choices phase te s (42663%num) (42664%num) _ _ E42663 H42664 Logic.eq_refl.
 have H42660 : field te s (42660%num) 1 [::o 21] := copy_field choices phase te s (42660%num) (42663%num) _ _ E42660 H42663 Logic.eq_refl.
 have H42662 : field te s (42662%num) 1 [::o 20] := cut_field choices phase te s (42662%num) (42602%num) _ _ 20 20 E42662 H42602.
 have H42661 : field te s (42661%num) 1 [::o 20] := copy_field choices phase te s (42661%num) (42662%num) _ _ E42661 H42662 Logic.eq_refl.
 have H42659 : field te s (42659%num) 1 [::o 20] := copy_field choices phase te s (42659%num) (42661%num) _ _ E42659 H42661 Logic.eq_refl.
 have H42657 : field te s (42657%num) 2 [::o 20;o 21] := glue choices phase te s (42657%num) (42660%num) (42659%num) _ _ _ _ E42657 H42660 H42659 Logic.eq_refl Logic.eq_refl.
 have H42655 : field te s (42655%num) 4 [::o 20;o 21;o 22;o 23] := glue choices phase te s (42655%num) (42658%num) (42657%num) _ _ _ _ E42655 H42658 H42657 Logic.eq_refl Logic.eq_refl.
 have H42653 : field te s (42653%num) 16 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (42653%num) (42656%num) (42655%num) _ _ _ _ E42653 H42656 H42655 Logic.eq_refl Logic.eq_refl.
 have H42591 : field te s (42591%num) 44 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42591%num) (42654%num) (42653%num) _ _ _ _ E42591 H42654 H42653 Logic.eq_refl Logic.eq_refl.
 have H42652 : field te s (42652%num) 1 [::o 19] := cut_field choices phase te s (42652%num) (42602%num) _ _ 19 19 E42652 H42602.
 have H42651 : field te s (42651%num) 1 [::o 19] := copy_field choices phase te s (42651%num) (42652%num) _ _ E42651 H42652 Logic.eq_refl.
 have H42648 : field te s (42648%num) 1 [::o 19] := copy_field choices phase te s (42648%num) (42651%num) _ _ E42648 H42651 Logic.eq_refl.
 have H42650 : field te s (42650%num) 1 [::o 18] := cut_field choices phase te s (42650%num) (42602%num) _ _ 18 18 E42650 H42602.
 have H42649 : field te s (42649%num) 1 [::o 18] := copy_field choices phase te s (42649%num) (42650%num) _ _ E42649 H42650 Logic.eq_refl.
 have H42647 : field te s (42647%num) 1 [::o 18] := copy_field choices phase te s (42647%num) (42649%num) _ _ E42647 H42649 Logic.eq_refl.
 have H42640 : field te s (42640%num) 2 [::o 18;o 19] := glue choices phase te s (42640%num) (42648%num) (42647%num) _ _ _ _ E42640 H42648 H42647 Logic.eq_refl Logic.eq_refl.
 have H42646 : field te s (42646%num) 1 [::o 17] := cut_field choices phase te s (42646%num) (42602%num) _ _ 17 17 E42646 H42602.
 have H42645 : field te s (42645%num) 1 [::o 17] := copy_field choices phase te s (42645%num) (42646%num) _ _ E42645 H42646 Logic.eq_refl.
 have H42642 : field te s (42642%num) 1 [::o 17] := copy_field choices phase te s (42642%num) (42645%num) _ _ E42642 H42645 Logic.eq_refl.
 have H42644 : field te s (42644%num) 2 [::o 15;o 16] := cut_field choices phase te s (42644%num) (42602%num) _ _ 16 15 E42644 H42602.
 have H42643 : field te s (42643%num) 2 [::o 15;o 16] := copy_field choices phase te s (42643%num) (42644%num) _ _ E42643 H42644 Logic.eq_refl.
 have H42641 : field te s (42641%num) 2 [::o 15;o 16] := copy_field choices phase te s (42641%num) (42643%num) _ _ E42641 H42643 Logic.eq_refl.
 have H42639 : field te s (42639%num) 3 [::o 15;o 16;o 17] := glue choices phase te s (42639%num) (42642%num) (42641%num) _ _ _ _ E42639 H42642 H42641 Logic.eq_refl Logic.eq_refl.
 have H42626 : field te s (42626%num) 5 [::o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42626%num) (42640%num) (42639%num) _ _ _ _ E42626 H42640 H42639 Logic.eq_refl Logic.eq_refl.
 have H42638 : field te s (42638%num) 2 [::o 11;o 12] := cut_field choices phase te s (42638%num) (42602%num) _ _ 12 11 E42638 H42602.
 have H42637 : field te s (42637%num) 2 [::o 11;o 12] := copy_field choices phase te s (42637%num) (42638%num) _ _ E42637 H42638 Logic.eq_refl.
 have H42635 : field te s (42635%num) 2 [::o 11;o 12] := copy_field choices phase te s (42635%num) (42637%num) _ _ E42635 H42637 Logic.eq_refl.
 have H42628 : field te s (42628%num) 4 [::o 11;o 12;o 13;o 14] := glue choices phase te s (42628%num) (42636%num) (42635%num) _ _ _ _ E42628 H42636 H42635 Logic.eq_refl Logic.eq_refl.
 have H42634 : field te s (42634%num) 2 [::o 9;o 10] := cut_field choices phase te s (42634%num) (42602%num) _ _ 10 9 E42634 H42602.
 have H42633 : field te s (42633%num) 2 [::o 9;o 10] := copy_field choices phase te s (42633%num) (42634%num) _ _ E42633 H42634 Logic.eq_refl.
 have H42630 : field te s (42630%num) 2 [::o 9;o 10] := copy_field choices phase te s (42630%num) (42633%num) _ _ E42630 H42633 Logic.eq_refl.
 have H42632 : field te s (42632%num) 1 [::o 8] := cut_field choices phase te s (42632%num) (42602%num) _ _ 8 8 E42632 H42602.
 have H42631 : field te s (42631%num) 1 [::o 8] := copy_field choices phase te s (42631%num) (42632%num) _ _ E42631 H42632 Logic.eq_refl.
 have H42629 : field te s (42629%num) 1 [::o 8] := copy_field choices phase te s (42629%num) (42631%num) _ _ E42629 H42631 Logic.eq_refl.
 have H42627 : field te s (42627%num) 3 [::o 8;o 9;o 10] := glue choices phase te s (42627%num) (42630%num) (42629%num) _ _ _ _ E42627 H42630 H42629 Logic.eq_refl Logic.eq_refl.
 have H42625 : field te s (42625%num) 7 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (42625%num) (42628%num) (42627%num) _ _ _ _ E42625 H42628 H42627 Logic.eq_refl Logic.eq_refl.
 have H42593 : field te s (42593%num) 12 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42593%num) (42626%num) (42625%num) _ _ _ _ E42593 H42626 H42625 Logic.eq_refl Logic.eq_refl.
 have H42624 : field te s (42624%num) 1 [::o 7] := cut_field choices phase te s (42624%num) (42602%num) _ _ 7 7 E42624 H42602.
 have H42623 : field te s (42623%num) 1 [::o 7] := copy_field choices phase te s (42623%num) (42624%num) _ _ E42623 H42624 Logic.eq_refl.
 have H42620 : field te s (42620%num) 1 [::o 7] := copy_field choices phase te s (42620%num) (42623%num) _ _ E42620 H42623 Logic.eq_refl.
 have H42622 : field te s (42622%num) 1 [::o 6] := cut_field choices phase te s (42622%num) (42602%num) _ _ 6 6 E42622 H42602.
 have H42621 : field te s (42621%num) 1 [::o 6] := copy_field choices phase te s (42621%num) (42622%num) _ _ E42621 H42622 Logic.eq_refl.
 have H42619 : field te s (42619%num) 1 [::o 6] := copy_field choices phase te s (42619%num) (42621%num) _ _ E42619 H42621 Logic.eq_refl.
 have H42612 : field te s (42612%num) 2 [::o 6;o 7] := glue choices phase te s (42612%num) (42620%num) (42619%num) _ _ _ _ E42612 H42620 H42619 Logic.eq_refl Logic.eq_refl.
 have H42618 : field te s (42618%num) 1 [::o 5] := cut_field choices phase te s (42618%num) (42602%num) _ _ 5 5 E42618 H42602.
 have H42617 : field te s (42617%num) 1 [::o 5] := copy_field choices phase te s (42617%num) (42618%num) _ _ E42617 H42618 Logic.eq_refl.
 have H42614 : field te s (42614%num) 1 [::o 5] := copy_field choices phase te s (42614%num) (42617%num) _ _ E42614 H42617 Logic.eq_refl.
 have H42616 : field te s (42616%num) 1 [::o 4] := cut_field choices phase te s (42616%num) (42602%num) _ _ 4 4 E42616 H42602.
 have H42615 : field te s (42615%num) 1 [::o 4] := copy_field choices phase te s (42615%num) (42616%num) _ _ E42615 H42616 Logic.eq_refl.
 have H42613 : field te s (42613%num) 1 [::o 4] := copy_field choices phase te s (42613%num) (42615%num) _ _ E42613 H42615 Logic.eq_refl.
 have H42611 : field te s (42611%num) 2 [::o 4;o 5] := glue choices phase te s (42611%num) (42614%num) (42613%num) _ _ _ _ E42611 H42614 H42613 Logic.eq_refl Logic.eq_refl.
 have H42595 : field te s (42595%num) 4 [::o 4;o 5;o 6;o 7] := glue choices phase te s (42595%num) (42612%num) (42611%num) _ _ _ _ E42595 H42612 H42611 Logic.eq_refl Logic.eq_refl.
 have H42610 : field te s (42610%num) 1 [::o 3] := cut_field choices phase te s (42610%num) (42602%num) _ _ 3 3 E42610 H42602.
 have H42609 : field te s (42609%num) 1 [::o 3] := copy_field choices phase te s (42609%num) (42610%num) _ _ E42609 H42610 Logic.eq_refl.
 have H42606 : field te s (42606%num) 1 [::o 3] := copy_field choices phase te s (42606%num) (42609%num) _ _ E42606 H42609 Logic.eq_refl.
 have H42608 : field te s (42608%num) 1 [::o 2] := cut_field choices phase te s (42608%num) (42602%num) _ _ 2 2 E42608 H42602.
 have H42607 : field te s (42607%num) 1 [::o 2] := copy_field choices phase te s (42607%num) (42608%num) _ _ E42607 H42608 Logic.eq_refl.
 have H42605 : field te s (42605%num) 1 [::o 2] := copy_field choices phase te s (42605%num) (42607%num) _ _ E42605 H42607 Logic.eq_refl.
 have H42597 : field te s (42597%num) 2 [::o 2;o 3] := glue choices phase te s (42597%num) (42606%num) (42605%num) _ _ _ _ E42597 H42606 H42605 Logic.eq_refl Logic.eq_refl.
 have H42604 : field te s (42604%num) 1 [::o 1] := cut_field choices phase te s (42604%num) (42602%num) _ _ 1 1 E42604 H42602.
 have H42603 : field te s (42603%num) 1 [::o 1] := copy_field choices phase te s (42603%num) (42604%num) _ _ E42603 H42604 Logic.eq_refl.
 have H42599 : field te s (42599%num) 1 [::o 1] := copy_field choices phase te s (42599%num) (42603%num) _ _ E42599 H42603 Logic.eq_refl.
 have H42601 : field te s (42601%num) 1 [::o 0] := cut_field choices phase te s (42601%num) (42602%num) _ _ 0 0 E42601 H42602.
 have H42600 : field te s (42600%num) 1 [::o 0] := copy_field choices phase te s (42600%num) (42601%num) _ _ E42600 H42601 Logic.eq_refl.
 have H42598 : field te s (42598%num) 1 [::o 0] := copy_field choices phase te s (42598%num) (42600%num) _ _ E42598 H42600 Logic.eq_refl.
 have H42596 : field te s (42596%num) 2 [::o 0;o 1] := glue choices phase te s (42596%num) (42599%num) (42598%num) _ _ _ _ E42596 H42599 H42598 Logic.eq_refl Logic.eq_refl.
 have H42594 : field te s (42594%num) 4 [::o 0;o 1;o 2;o 3] := glue choices phase te s (42594%num) (42597%num) (42596%num) _ _ _ _ E42594 H42597 H42596 Logic.eq_refl Logic.eq_refl.
 have H42592 : field te s (42592%num) 8 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7] := glue choices phase te s (42592%num) (42595%num) (42594%num) _ _ _ _ E42592 H42595 H42594 Logic.eq_refl Logic.eq_refl.
 have H42590 : field te s (42590%num) 20 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42590%num) (42593%num) (42592%num) _ _ _ _ E42590 H42593 H42592 Logic.eq_refl Logic.eq_refl.
 have H42589 : field te s (42589%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42589%num) (42591%num) (42590%num) _ _ _ _ E42589 H42591 H42590 Logic.eq_refl Logic.eq_refl.
 have H42587 : field te s (42587%num) 63 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (42587%num) (42589%num) _ _ 62 0 E42587 H42589.
 have H41734 : field te s (41734%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;sd o] := glue choices phase te s (41734%num) (42588%num) (42587%num) _ _ _ _ E41734 H42588 H42587 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H41734).
Qed.
Definition nodes41735 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_62406;
 lo_module_0_stmt_62407;
 lo_module_0_stmt_62408;
 lo_module_0_stmt_62409;
 lo_module_0_stmt_62410;
 lo_module_0_stmt_62411;
 lo_module_0_stmt_62412;
 lo_module_0_stmt_62413;
 lo_module_0_stmt_62414;
 lo_module_0_stmt_62415;
 lo_module_0_stmt_62416;
 lo_module_0_stmt_62417;
 lo_module_0_stmt_62418;
 lo_module_0_stmt_62419;
 lo_module_0_stmt_62420;
 lo_module_0_stmt_62421;
 lo_module_0_stmt_62422;
 lo_module_0_stmt_62423;
 lo_module_0_stmt_62424;
 lo_module_0_stmt_62425;
 lo_module_0_stmt_62426;
 lo_module_0_stmt_62427;
 lo_module_0_stmt_62428;
 lo_module_0_stmt_62429;
 lo_module_0_stmt_62430;
 lo_module_0_stmt_62431;
 lo_module_0_stmt_62432;
 lo_module_0_stmt_62433;
 lo_module_0_stmt_62434;
 lo_module_0_stmt_62435;
 lo_module_0_stmt_62436;
 lo_module_0_stmt_62437;
 lo_module_0_stmt_62438;
 lo_module_0_stmt_62439;
 lo_module_0_stmt_62440;
 lo_module_0_stmt_62441;
 lo_module_0_stmt_62442;
 lo_module_0_stmt_62443;
 lo_module_0_stmt_62444;
 lo_module_0_stmt_62445;
 lo_module_0_stmt_62446;
 lo_module_0_stmt_62447;
 lo_module_0_stmt_62448;
 lo_module_0_stmt_62449;
 lo_module_0_stmt_62450;
 lo_module_0_stmt_62451;
 lo_module_0_stmt_62452;
 lo_module_0_stmt_62453;
 lo_module_0_stmt_62454;
 lo_module_0_stmt_62455;
 lo_module_0_stmt_62456;
 lo_module_0_stmt_62457;
 lo_module_0_stmt_62458;
 lo_module_0_stmt_62459;
 lo_module_0_stmt_62460;
 lo_module_0_stmt_62461;
 lo_module_0_stmt_62462;
 lo_module_0_stmt_62463;
 lo_module_0_stmt_62464;
 lo_module_0_stmt_62465;
 lo_module_0_stmt_62466;
 lo_module_0_stmt_62467;
 lo_module_0_stmt_62468;
 lo_module_0_stmt_62469;
 lo_module_0_stmt_62470;
 lo_module_0_stmt_62471;
 lo_module_0_stmt_62472;
 lo_module_0_stmt_62473;
 lo_module_0_stmt_62474;
 lo_module_0_stmt_62475;
 lo_module_0_stmt_62476;
 lo_module_0_stmt_62477;
 lo_module_0_stmt_62478;
 lo_module_0_stmt_62479;
 lo_module_0_stmt_62480;
 lo_module_0_stmt_62481;
 lo_module_0_stmt_62482;
 lo_module_0_stmt_62483;
 lo_module_0_stmt_62484;
 lo_module_0_stmt_62485;
 lo_module_0_stmt_62486;
 lo_module_0_stmt_62487;
 lo_module_0_stmt_62488;
 lo_module_0_stmt_62489;
 lo_module_0_stmt_62490;
 lo_module_0_stmt_62491;
 lo_module_0_stmt_62492;
 lo_module_0_stmt_62493;
 lo_module_0_stmt_62494;
 lo_module_0_stmt_62495;
 lo_module_0_stmt_62496;
 lo_module_0_stmt_62497;
 lo_module_0_stmt_62498;
 lo_module_0_stmt_62499;
 lo_module_0_stmt_62500;
 lo_module_0_stmt_62501;
 lo_module_0_stmt_62502;
 lo_module_0_stmt_62503;
 lo_module_0_stmt_62504;
 lo_module_0_stmt_62505;
 lo_module_0_stmt_62506;
 lo_module_0_stmt_62507;
 lo_module_0_stmt_62508;
 lo_module_0_stmt_62509;
 lo_module_0_stmt_62510;
 lo_module_0_stmt_62511;
 lo_module_0_stmt_62512;
 lo_module_0_stmt_62513;
 lo_module_0_stmt_62514;
 lo_module_0_stmt_62515;
 lo_module_0_stmt_62516;
 lo_module_0_stmt_62517;
 lo_module_0_stmt_62518;
 lo_module_0_stmt_62519;
 lo_module_0_stmt_62520;
 lo_module_0_stmt_62521;
 lo_module_0_stmt_62522;
 lo_module_0_stmt_62523;
 lo_module_0_stmt_62524;
 lo_module_0_stmt_62525;
 lo_module_0_stmt_62526;
 lo_module_0_stmt_62527;
 lo_module_0_stmt_62528;
 lo_module_0_stmt_62529;
 lo_module_0_stmt_62530;
 lo_module_0_stmt_62531;
 lo_module_0_stmt_62532;
 lo_module_0_stmt_62533;
 lo_module_0_stmt_62534;
 lo_module_0_stmt_62535;
 lo_module_0_stmt_62536;
 lo_module_0_stmt_62537;
 lo_module_0_stmt_62538;
 lo_module_0_stmt_62539;
 lo_module_0_stmt_62540;
 lo_module_0_stmt_62541;
 lo_module_0_stmt_62542;
 lo_module_0_stmt_62543;
 lo_module_0_stmt_62544].
Lemma eval41735 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes41735 ->
 (Store.acc (41735%num) s) = recompute (referenceM (Store.acc (21061%num) s) (Store.acc (30757%num) s)).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E42586 E].
 destruct E as [E42585 E].
 destruct E as [E42584 E].
 destruct E as [E42583 E].
 destruct E as [E42464 E].
 destruct E as [E42582 E].
 destruct E as [E42581 E].
 destruct E as [E42498 E].
 destruct E as [E42450 E].
 destruct E as [E42580 E].
 destruct E as [E42579 E].
 destruct E as [E42576 E].
 destruct E as [E42578 E].
 destruct E as [E42577 E].
 destruct E as [E42575 E].
 destruct E as [E42572 E].
 destruct E as [E42574 E].
 destruct E as [E42573 E].
 destruct E as [E42571 E].
 destruct E as [E42564 E].
 destruct E as [E42570 E].
 destruct E as [E42569 E].
 destruct E as [E42566 E].
 destruct E as [E42568 E].
 destruct E as [E42567 E].
 destruct E as [E42565 E].
 destruct E as [E42563 E].
 destruct E as [E42548 E].
 destruct E as [E42562 E].
 destruct E as [E42561 E].
 destruct E as [E42558 E].
 destruct E as [E42560 E].
 destruct E as [E42559 E].
 destruct E as [E42557 E].
 destruct E as [E42550 E].
 destruct E as [E42556 E].
 destruct E as [E42555 E].
 destruct E as [E42552 E].
 destruct E as [E42554 E].
 destruct E as [E42553 E].
 destruct E as [E42551 E].
 destruct E as [E42549 E].
 destruct E as [E42547 E].
 destruct E as [E42516 E].
 destruct E as [E42546 E].
 destruct E as [E42545 E].
 destruct E as [E42542 E].
 destruct E as [E42544 E].
 destruct E as [E42543 E].
 destruct E as [E42541 E].
 destruct E as [E42534 E].
 destruct E as [E42540 E].
 destruct E as [E42539 E].
 destruct E as [E42536 E].
 destruct E as [E42538 E].
 destruct E as [E42537 E].
 destruct E as [E42535 E].
 destruct E as [E42533 E].
 destruct E as [E42518 E].
 destruct E as [E42532 E].
 destruct E as [E42531 E].
 destruct E as [E42528 E].
 destruct E as [E42530 E].
 destruct E as [E42529 E].
 destruct E as [E42527 E].
 destruct E as [E42520 E].
 destruct E as [E42526 E].
 destruct E as [E42525 E].
 destruct E as [E42522 E].
 destruct E as [E42524 E].
 destruct E as [E42523 E].
 destruct E as [E42521 E].
 destruct E as [E42519 E].
 destruct E as [E42517 E].
 destruct E as [E42515 E].
 destruct E as [E42453 E].
 destruct E as [E42514 E].
 destruct E as [E42513 E].
 destruct E as [E42510 E].
 destruct E as [E42512 E].
 destruct E as [E42511 E].
 destruct E as [E42509 E].
 destruct E as [E42502 E].
 destruct E as [E42508 E].
 destruct E as [E42507 E].
 destruct E as [E42504 E].
 destruct E as [E42506 E].
 destruct E as [E42505 E].
 destruct E as [E42503 E].
 destruct E as [E42501 E].
 destruct E as [E42488 E].
 destruct E as [E42500 E].
 destruct E as [E42499 E].
 destruct E as [E42497 E].
 destruct E as [E42490 E].
 destruct E as [E42496 E].
 destruct E as [E42495 E].
 destruct E as [E42492 E].
 destruct E as [E42494 E].
 destruct E as [E42493 E].
 destruct E as [E42491 E].
 destruct E as [E42489 E].
 destruct E as [E42487 E].
 destruct E as [E42455 E].
 destruct E as [E42486 E].
 destruct E as [E42485 E].
 destruct E as [E42482 E].
 destruct E as [E42484 E].
 destruct E as [E42483 E].
 destruct E as [E42481 E].
 destruct E as [E42474 E].
 destruct E as [E42480 E].
 destruct E as [E42479 E].
 destruct E as [E42476 E].
 destruct E as [E42478 E].
 destruct E as [E42477 E].
 destruct E as [E42475 E].
 destruct E as [E42473 E].
 destruct E as [E42457 E].
 destruct E as [E42472 E].
 destruct E as [E42471 E].
 destruct E as [E42468 E].
 destruct E as [E42470 E].
 destruct E as [E42469 E].
 destruct E as [E42467 E].
 destruct E as [E42459 E].
 destruct E as [E42466 E].
 destruct E as [E42465 E].
 destruct E as [E42461 E].
 destruct E as [E42463 E].
 destruct E as [E42462 E].
 destruct E as [E42460 E].
 destruct E as [E42458 E].
 destruct E as [E42456 E].
 destruct E as [E42454 E].
 destruct E as [E42452 E].
 destruct E as [E42451 E].
 destruct E as [E42449 E].
 destruct E as [E41735 E].
 have [T42586 V42586] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E42586 Logic.eq_refl.
 have A42585 := band_wire choices phase te s (42585%num) (21061%num) (42586%num) 64 _ E42585 T21061 T42586 V42586 Logic.eq_refl.
 have A42584 := band_literal choices phase te s (42584%num) (30757%num) 64 _ E42584 T30757 Logic.eq_refl.
 have A42583 := join choices phase te s (42583%num) (42585%num) (42584%num) _ _ E42583 A42585 A42584.
 pose merged := referenceM (Store.acc (21061%num) s) (Store.acc (30757%num) s).
 have M : field te s (42583%num) 64 merged := A42583.
 have H42583 := expand_field te s (42583%num) 64 merged M (size_union _ _).
 pose o := nth false merged.
 have H42464 : field te s (42464%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (42464%num) (42583%num) _ _ E42464 H42583 Logic.eq_refl.
 have H42582 : field te s (42582%num) 2 [::o 13;o 14] := cut_field choices phase te s (42582%num) (42464%num) _ _ 14 13 E42582 H42464.
 have H42581 : field te s (42581%num) 2 [::o 13;o 14] := copy_field choices phase te s (42581%num) (42582%num) _ _ E42581 H42582 Logic.eq_refl.
 have H42498 : field te s (42498%num) 2 [::o 13;o 14] := copy_field choices phase te s (42498%num) (42581%num) _ _ E42498 H42581 Logic.eq_refl.
 have H42450 : field te s (42450%num) 1 [::sd o].
 { have A := CSRPortDecode.CSRPortDecode.right choices phase te s (42450%num) (42498%num) 2 2 [::true;true] (Bcomp Beq) E42450 (proj1 H42498).
   rewrite (proj2 H42498) in A. split; first exact (proj1 E42450). exact A. }
 have H42580 : field te s (42580%num) 1 [::o 63] := cut_field choices phase te s (42580%num) (42464%num) _ _ 63 63 E42580 H42464.
 have H42579 : field te s (42579%num) 1 [::o 63] := copy_field choices phase te s (42579%num) (42580%num) _ _ E42579 H42580 Logic.eq_refl.
 have H42576 : field te s (42576%num) 1 [::o 63] := copy_field choices phase te s (42576%num) (42579%num) _ _ E42576 H42579 Logic.eq_refl.
 have H42578 : field te s (42578%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (42578%num) (42464%num) _ _ 62 43 E42578 H42464.
 have H42577 : field te s (42577%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (42577%num) (42578%num) _ _ E42577 H42578 Logic.eq_refl.
 have H42575 : field te s (42575%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (42575%num) (42577%num) _ _ E42575 H42577 Logic.eq_refl.
 have H42572 : field te s (42572%num) 21 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42572%num) (42576%num) (42575%num) _ _ _ _ E42572 H42576 H42575 Logic.eq_refl Logic.eq_refl.
 have H42574 : field te s (42574%num) 1 [::o 42] := cut_field choices phase te s (42574%num) (42464%num) _ _ 42 42 E42574 H42464.
 have H42573 : field te s (42573%num) 1 [::o 42] := copy_field choices phase te s (42573%num) (42574%num) _ _ E42573 H42574 Logic.eq_refl.
 have H42571 : field te s (42571%num) 1 [::o 42] := copy_field choices phase te s (42571%num) (42573%num) _ _ E42571 H42573 Logic.eq_refl.
 have H42564 : field te s (42564%num) 22 [::o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42564%num) (42572%num) (42571%num) _ _ _ _ E42564 H42572 H42571 Logic.eq_refl Logic.eq_refl.
 have H42570 : field te s (42570%num) 1 [::o 41] := cut_field choices phase te s (42570%num) (42464%num) _ _ 41 41 E42570 H42464.
 have H42569 : field te s (42569%num) 1 [::o 41] := copy_field choices phase te s (42569%num) (42570%num) _ _ E42569 H42570 Logic.eq_refl.
 have H42566 : field te s (42566%num) 1 [::o 41] := copy_field choices phase te s (42566%num) (42569%num) _ _ E42566 H42569 Logic.eq_refl.
 have H42568 : field te s (42568%num) 1 [::o 40] := cut_field choices phase te s (42568%num) (42464%num) _ _ 40 40 E42568 H42464.
 have H42567 : field te s (42567%num) 1 [::o 40] := copy_field choices phase te s (42567%num) (42568%num) _ _ E42567 H42568 Logic.eq_refl.
 have H42565 : field te s (42565%num) 1 [::o 40] := copy_field choices phase te s (42565%num) (42567%num) _ _ E42565 H42567 Logic.eq_refl.
 have H42563 : field te s (42563%num) 2 [::o 40;o 41] := glue choices phase te s (42563%num) (42566%num) (42565%num) _ _ _ _ E42563 H42566 H42565 Logic.eq_refl Logic.eq_refl.
 have H42548 : field te s (42548%num) 24 [::o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42548%num) (42564%num) (42563%num) _ _ _ _ E42548 H42564 H42563 Logic.eq_refl Logic.eq_refl.
 have H42562 : field te s (42562%num) 1 [::o 39] := cut_field choices phase te s (42562%num) (42464%num) _ _ 39 39 E42562 H42464.
 have H42561 : field te s (42561%num) 1 [::o 39] := copy_field choices phase te s (42561%num) (42562%num) _ _ E42561 H42562 Logic.eq_refl.
 have H42558 : field te s (42558%num) 1 [::o 39] := copy_field choices phase te s (42558%num) (42561%num) _ _ E42558 H42561 Logic.eq_refl.
 have H42560 : field te s (42560%num) 1 [::o 38] := cut_field choices phase te s (42560%num) (42464%num) _ _ 38 38 E42560 H42464.
 have H42559 : field te s (42559%num) 1 [::o 38] := copy_field choices phase te s (42559%num) (42560%num) _ _ E42559 H42560 Logic.eq_refl.
 have H42557 : field te s (42557%num) 1 [::o 38] := copy_field choices phase te s (42557%num) (42559%num) _ _ E42557 H42559 Logic.eq_refl.
 have H42550 : field te s (42550%num) 2 [::o 38;o 39] := glue choices phase te s (42550%num) (42558%num) (42557%num) _ _ _ _ E42550 H42558 H42557 Logic.eq_refl Logic.eq_refl.
 have H42556 : field te s (42556%num) 1 [::o 37] := cut_field choices phase te s (42556%num) (42464%num) _ _ 37 37 E42556 H42464.
 have H42555 : field te s (42555%num) 1 [::o 37] := copy_field choices phase te s (42555%num) (42556%num) _ _ E42555 H42556 Logic.eq_refl.
 have H42552 : field te s (42552%num) 1 [::o 37] := copy_field choices phase te s (42552%num) (42555%num) _ _ E42552 H42555 Logic.eq_refl.
 have H42554 : field te s (42554%num) 1 [::o 36] := cut_field choices phase te s (42554%num) (42464%num) _ _ 36 36 E42554 H42464.
 have H42553 : field te s (42553%num) 1 [::o 36] := copy_field choices phase te s (42553%num) (42554%num) _ _ E42553 H42554 Logic.eq_refl.
 have H42551 : field te s (42551%num) 1 [::o 36] := copy_field choices phase te s (42551%num) (42553%num) _ _ E42551 H42553 Logic.eq_refl.
 have H42549 : field te s (42549%num) 2 [::o 36;o 37] := glue choices phase te s (42549%num) (42552%num) (42551%num) _ _ _ _ E42549 H42552 H42551 Logic.eq_refl Logic.eq_refl.
 have H42547 : field te s (42547%num) 4 [::o 36;o 37;o 38;o 39] := glue choices phase te s (42547%num) (42550%num) (42549%num) _ _ _ _ E42547 H42550 H42549 Logic.eq_refl Logic.eq_refl.
 have H42516 : field te s (42516%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42516%num) (42548%num) (42547%num) _ _ _ _ E42516 H42548 H42547 Logic.eq_refl Logic.eq_refl.
 have H42546 : field te s (42546%num) 2 [::o 34;o 35] := cut_field choices phase te s (42546%num) (42464%num) _ _ 35 34 E42546 H42464.
 have H42545 : field te s (42545%num) 2 [::o 34;o 35] := copy_field choices phase te s (42545%num) (42546%num) _ _ E42545 H42546 Logic.eq_refl.
 have H42542 : field te s (42542%num) 2 [::o 34;o 35] := copy_field choices phase te s (42542%num) (42545%num) _ _ E42542 H42545 Logic.eq_refl.
 have H42544 : field te s (42544%num) 2 [::o 32;o 33] := cut_field choices phase te s (42544%num) (42464%num) _ _ 33 32 E42544 H42464.
 have H42543 : field te s (42543%num) 2 [::o 32;o 33] := copy_field choices phase te s (42543%num) (42544%num) _ _ E42543 H42544 Logic.eq_refl.
 have H42541 : field te s (42541%num) 2 [::o 32;o 33] := copy_field choices phase te s (42541%num) (42543%num) _ _ E42541 H42543 Logic.eq_refl.
 have H42534 : field te s (42534%num) 4 [::o 32;o 33;o 34;o 35] := glue choices phase te s (42534%num) (42542%num) (42541%num) _ _ _ _ E42534 H42542 H42541 Logic.eq_refl Logic.eq_refl.
 have H42540 : field te s (42540%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (42540%num) (42464%num) _ _ 31 25 E42540 H42464.
 have H42539 : field te s (42539%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (42539%num) (42540%num) _ _ E42539 H42540 Logic.eq_refl.
 have H42536 : field te s (42536%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (42536%num) (42539%num) _ _ E42536 H42539 Logic.eq_refl.
 have H42538 : field te s (42538%num) 1 [::o 24] := cut_field choices phase te s (42538%num) (42464%num) _ _ 24 24 E42538 H42464.
 have H42537 : field te s (42537%num) 1 [::o 24] := copy_field choices phase te s (42537%num) (42538%num) _ _ E42537 H42538 Logic.eq_refl.
 have H42535 : field te s (42535%num) 1 [::o 24] := copy_field choices phase te s (42535%num) (42537%num) _ _ E42535 H42537 Logic.eq_refl.
 have H42533 : field te s (42533%num) 8 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := glue choices phase te s (42533%num) (42536%num) (42535%num) _ _ _ _ E42533 H42536 H42535 Logic.eq_refl Logic.eq_refl.
 have H42518 : field te s (42518%num) 12 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (42518%num) (42534%num) (42533%num) _ _ _ _ E42518 H42534 H42533 Logic.eq_refl Logic.eq_refl.
 have H42532 : field te s (42532%num) 1 [::o 23] := cut_field choices phase te s (42532%num) (42464%num) _ _ 23 23 E42532 H42464.
 have H42531 : field te s (42531%num) 1 [::o 23] := copy_field choices phase te s (42531%num) (42532%num) _ _ E42531 H42532 Logic.eq_refl.
 have H42528 : field te s (42528%num) 1 [::o 23] := copy_field choices phase te s (42528%num) (42531%num) _ _ E42528 H42531 Logic.eq_refl.
 have H42530 : field te s (42530%num) 1 [::o 22] := cut_field choices phase te s (42530%num) (42464%num) _ _ 22 22 E42530 H42464.
 have H42529 : field te s (42529%num) 1 [::o 22] := copy_field choices phase te s (42529%num) (42530%num) _ _ E42529 H42530 Logic.eq_refl.
 have H42527 : field te s (42527%num) 1 [::o 22] := copy_field choices phase te s (42527%num) (42529%num) _ _ E42527 H42529 Logic.eq_refl.
 have H42520 : field te s (42520%num) 2 [::o 22;o 23] := glue choices phase te s (42520%num) (42528%num) (42527%num) _ _ _ _ E42520 H42528 H42527 Logic.eq_refl Logic.eq_refl.
 have H42526 : field te s (42526%num) 1 [::o 21] := cut_field choices phase te s (42526%num) (42464%num) _ _ 21 21 E42526 H42464.
 have H42525 : field te s (42525%num) 1 [::o 21] := copy_field choices phase te s (42525%num) (42526%num) _ _ E42525 H42526 Logic.eq_refl.
 have H42522 : field te s (42522%num) 1 [::o 21] := copy_field choices phase te s (42522%num) (42525%num) _ _ E42522 H42525 Logic.eq_refl.
 have H42524 : field te s (42524%num) 1 [::o 20] := cut_field choices phase te s (42524%num) (42464%num) _ _ 20 20 E42524 H42464.
 have H42523 : field te s (42523%num) 1 [::o 20] := copy_field choices phase te s (42523%num) (42524%num) _ _ E42523 H42524 Logic.eq_refl.
 have H42521 : field te s (42521%num) 1 [::o 20] := copy_field choices phase te s (42521%num) (42523%num) _ _ E42521 H42523 Logic.eq_refl.
 have H42519 : field te s (42519%num) 2 [::o 20;o 21] := glue choices phase te s (42519%num) (42522%num) (42521%num) _ _ _ _ E42519 H42522 H42521 Logic.eq_refl Logic.eq_refl.
 have H42517 : field te s (42517%num) 4 [::o 20;o 21;o 22;o 23] := glue choices phase te s (42517%num) (42520%num) (42519%num) _ _ _ _ E42517 H42520 H42519 Logic.eq_refl Logic.eq_refl.
 have H42515 : field te s (42515%num) 16 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (42515%num) (42518%num) (42517%num) _ _ _ _ E42515 H42518 H42517 Logic.eq_refl Logic.eq_refl.
 have H42453 : field te s (42453%num) 44 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42453%num) (42516%num) (42515%num) _ _ _ _ E42453 H42516 H42515 Logic.eq_refl Logic.eq_refl.
 have H42514 : field te s (42514%num) 1 [::o 19] := cut_field choices phase te s (42514%num) (42464%num) _ _ 19 19 E42514 H42464.
 have H42513 : field te s (42513%num) 1 [::o 19] := copy_field choices phase te s (42513%num) (42514%num) _ _ E42513 H42514 Logic.eq_refl.
 have H42510 : field te s (42510%num) 1 [::o 19] := copy_field choices phase te s (42510%num) (42513%num) _ _ E42510 H42513 Logic.eq_refl.
 have H42512 : field te s (42512%num) 1 [::o 18] := cut_field choices phase te s (42512%num) (42464%num) _ _ 18 18 E42512 H42464.
 have H42511 : field te s (42511%num) 1 [::o 18] := copy_field choices phase te s (42511%num) (42512%num) _ _ E42511 H42512 Logic.eq_refl.
 have H42509 : field te s (42509%num) 1 [::o 18] := copy_field choices phase te s (42509%num) (42511%num) _ _ E42509 H42511 Logic.eq_refl.
 have H42502 : field te s (42502%num) 2 [::o 18;o 19] := glue choices phase te s (42502%num) (42510%num) (42509%num) _ _ _ _ E42502 H42510 H42509 Logic.eq_refl Logic.eq_refl.
 have H42508 : field te s (42508%num) 1 [::o 17] := cut_field choices phase te s (42508%num) (42464%num) _ _ 17 17 E42508 H42464.
 have H42507 : field te s (42507%num) 1 [::o 17] := copy_field choices phase te s (42507%num) (42508%num) _ _ E42507 H42508 Logic.eq_refl.
 have H42504 : field te s (42504%num) 1 [::o 17] := copy_field choices phase te s (42504%num) (42507%num) _ _ E42504 H42507 Logic.eq_refl.
 have H42506 : field te s (42506%num) 2 [::o 15;o 16] := cut_field choices phase te s (42506%num) (42464%num) _ _ 16 15 E42506 H42464.
 have H42505 : field te s (42505%num) 2 [::o 15;o 16] := copy_field choices phase te s (42505%num) (42506%num) _ _ E42505 H42506 Logic.eq_refl.
 have H42503 : field te s (42503%num) 2 [::o 15;o 16] := copy_field choices phase te s (42503%num) (42505%num) _ _ E42503 H42505 Logic.eq_refl.
 have H42501 : field te s (42501%num) 3 [::o 15;o 16;o 17] := glue choices phase te s (42501%num) (42504%num) (42503%num) _ _ _ _ E42501 H42504 H42503 Logic.eq_refl Logic.eq_refl.
 have H42488 : field te s (42488%num) 5 [::o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42488%num) (42502%num) (42501%num) _ _ _ _ E42488 H42502 H42501 Logic.eq_refl Logic.eq_refl.
 have H42500 : field te s (42500%num) 2 [::o 11;o 12] := cut_field choices phase te s (42500%num) (42464%num) _ _ 12 11 E42500 H42464.
 have H42499 : field te s (42499%num) 2 [::o 11;o 12] := copy_field choices phase te s (42499%num) (42500%num) _ _ E42499 H42500 Logic.eq_refl.
 have H42497 : field te s (42497%num) 2 [::o 11;o 12] := copy_field choices phase te s (42497%num) (42499%num) _ _ E42497 H42499 Logic.eq_refl.
 have H42490 : field te s (42490%num) 4 [::o 11;o 12;o 13;o 14] := glue choices phase te s (42490%num) (42498%num) (42497%num) _ _ _ _ E42490 H42498 H42497 Logic.eq_refl Logic.eq_refl.
 have H42496 : field te s (42496%num) 2 [::o 9;o 10] := cut_field choices phase te s (42496%num) (42464%num) _ _ 10 9 E42496 H42464.
 have H42495 : field te s (42495%num) 2 [::o 9;o 10] := copy_field choices phase te s (42495%num) (42496%num) _ _ E42495 H42496 Logic.eq_refl.
 have H42492 : field te s (42492%num) 2 [::o 9;o 10] := copy_field choices phase te s (42492%num) (42495%num) _ _ E42492 H42495 Logic.eq_refl.
 have H42494 : field te s (42494%num) 1 [::o 8] := cut_field choices phase te s (42494%num) (42464%num) _ _ 8 8 E42494 H42464.
 have H42493 : field te s (42493%num) 1 [::o 8] := copy_field choices phase te s (42493%num) (42494%num) _ _ E42493 H42494 Logic.eq_refl.
 have H42491 : field te s (42491%num) 1 [::o 8] := copy_field choices phase te s (42491%num) (42493%num) _ _ E42491 H42493 Logic.eq_refl.
 have H42489 : field te s (42489%num) 3 [::o 8;o 9;o 10] := glue choices phase te s (42489%num) (42492%num) (42491%num) _ _ _ _ E42489 H42492 H42491 Logic.eq_refl Logic.eq_refl.
 have H42487 : field te s (42487%num) 7 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (42487%num) (42490%num) (42489%num) _ _ _ _ E42487 H42490 H42489 Logic.eq_refl Logic.eq_refl.
 have H42455 : field te s (42455%num) 12 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42455%num) (42488%num) (42487%num) _ _ _ _ E42455 H42488 H42487 Logic.eq_refl Logic.eq_refl.
 have H42486 : field te s (42486%num) 1 [::o 7] := cut_field choices phase te s (42486%num) (42464%num) _ _ 7 7 E42486 H42464.
 have H42485 : field te s (42485%num) 1 [::o 7] := copy_field choices phase te s (42485%num) (42486%num) _ _ E42485 H42486 Logic.eq_refl.
 have H42482 : field te s (42482%num) 1 [::o 7] := copy_field choices phase te s (42482%num) (42485%num) _ _ E42482 H42485 Logic.eq_refl.
 have H42484 : field te s (42484%num) 1 [::o 6] := cut_field choices phase te s (42484%num) (42464%num) _ _ 6 6 E42484 H42464.
 have H42483 : field te s (42483%num) 1 [::o 6] := copy_field choices phase te s (42483%num) (42484%num) _ _ E42483 H42484 Logic.eq_refl.
 have H42481 : field te s (42481%num) 1 [::o 6] := copy_field choices phase te s (42481%num) (42483%num) _ _ E42481 H42483 Logic.eq_refl.
 have H42474 : field te s (42474%num) 2 [::o 6;o 7] := glue choices phase te s (42474%num) (42482%num) (42481%num) _ _ _ _ E42474 H42482 H42481 Logic.eq_refl Logic.eq_refl.
 have H42480 : field te s (42480%num) 1 [::o 5] := cut_field choices phase te s (42480%num) (42464%num) _ _ 5 5 E42480 H42464.
 have H42479 : field te s (42479%num) 1 [::o 5] := copy_field choices phase te s (42479%num) (42480%num) _ _ E42479 H42480 Logic.eq_refl.
 have H42476 : field te s (42476%num) 1 [::o 5] := copy_field choices phase te s (42476%num) (42479%num) _ _ E42476 H42479 Logic.eq_refl.
 have H42478 : field te s (42478%num) 1 [::o 4] := cut_field choices phase te s (42478%num) (42464%num) _ _ 4 4 E42478 H42464.
 have H42477 : field te s (42477%num) 1 [::o 4] := copy_field choices phase te s (42477%num) (42478%num) _ _ E42477 H42478 Logic.eq_refl.
 have H42475 : field te s (42475%num) 1 [::o 4] := copy_field choices phase te s (42475%num) (42477%num) _ _ E42475 H42477 Logic.eq_refl.
 have H42473 : field te s (42473%num) 2 [::o 4;o 5] := glue choices phase te s (42473%num) (42476%num) (42475%num) _ _ _ _ E42473 H42476 H42475 Logic.eq_refl Logic.eq_refl.
 have H42457 : field te s (42457%num) 4 [::o 4;o 5;o 6;o 7] := glue choices phase te s (42457%num) (42474%num) (42473%num) _ _ _ _ E42457 H42474 H42473 Logic.eq_refl Logic.eq_refl.
 have H42472 : field te s (42472%num) 1 [::o 3] := cut_field choices phase te s (42472%num) (42464%num) _ _ 3 3 E42472 H42464.
 have H42471 : field te s (42471%num) 1 [::o 3] := copy_field choices phase te s (42471%num) (42472%num) _ _ E42471 H42472 Logic.eq_refl.
 have H42468 : field te s (42468%num) 1 [::o 3] := copy_field choices phase te s (42468%num) (42471%num) _ _ E42468 H42471 Logic.eq_refl.
 have H42470 : field te s (42470%num) 1 [::o 2] := cut_field choices phase te s (42470%num) (42464%num) _ _ 2 2 E42470 H42464.
 have H42469 : field te s (42469%num) 1 [::o 2] := copy_field choices phase te s (42469%num) (42470%num) _ _ E42469 H42470 Logic.eq_refl.
 have H42467 : field te s (42467%num) 1 [::o 2] := copy_field choices phase te s (42467%num) (42469%num) _ _ E42467 H42469 Logic.eq_refl.
 have H42459 : field te s (42459%num) 2 [::o 2;o 3] := glue choices phase te s (42459%num) (42468%num) (42467%num) _ _ _ _ E42459 H42468 H42467 Logic.eq_refl Logic.eq_refl.
 have H42466 : field te s (42466%num) 1 [::o 1] := cut_field choices phase te s (42466%num) (42464%num) _ _ 1 1 E42466 H42464.
 have H42465 : field te s (42465%num) 1 [::o 1] := copy_field choices phase te s (42465%num) (42466%num) _ _ E42465 H42466 Logic.eq_refl.
 have H42461 : field te s (42461%num) 1 [::o 1] := copy_field choices phase te s (42461%num) (42465%num) _ _ E42461 H42465 Logic.eq_refl.
 have H42463 : field te s (42463%num) 1 [::o 0] := cut_field choices phase te s (42463%num) (42464%num) _ _ 0 0 E42463 H42464.
 have H42462 : field te s (42462%num) 1 [::o 0] := copy_field choices phase te s (42462%num) (42463%num) _ _ E42462 H42463 Logic.eq_refl.
 have H42460 : field te s (42460%num) 1 [::o 0] := copy_field choices phase te s (42460%num) (42462%num) _ _ E42460 H42462 Logic.eq_refl.
 have H42458 : field te s (42458%num) 2 [::o 0;o 1] := glue choices phase te s (42458%num) (42461%num) (42460%num) _ _ _ _ E42458 H42461 H42460 Logic.eq_refl Logic.eq_refl.
 have H42456 : field te s (42456%num) 4 [::o 0;o 1;o 2;o 3] := glue choices phase te s (42456%num) (42459%num) (42458%num) _ _ _ _ E42456 H42459 H42458 Logic.eq_refl Logic.eq_refl.
 have H42454 : field te s (42454%num) 8 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7] := glue choices phase te s (42454%num) (42457%num) (42456%num) _ _ _ _ E42454 H42457 H42456 Logic.eq_refl Logic.eq_refl.
 have H42452 : field te s (42452%num) 20 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42452%num) (42455%num) (42454%num) _ _ _ _ E42452 H42455 H42454 Logic.eq_refl Logic.eq_refl.
 have H42451 : field te s (42451%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42451%num) (42453%num) (42452%num) _ _ _ _ E42451 H42453 H42452 Logic.eq_refl Logic.eq_refl.
 have H42449 : field te s (42449%num) 63 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (42449%num) (42451%num) _ _ 62 0 E42449 H42451.
 have H41735 : field te s (41735%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;sd o] := glue choices phase te s (41735%num) (42450%num) (42449%num) _ _ _ _ E41735 H42450 H42449 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H41735).
Qed.
Definition nodes41742 : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_62546;
 lo_module_0_stmt_62547;
 lo_module_0_stmt_62548;
 lo_module_0_stmt_62549;
 lo_module_0_stmt_62550;
 lo_module_0_stmt_62551;
 lo_module_0_stmt_62552;
 lo_module_0_stmt_62553;
 lo_module_0_stmt_62554;
 lo_module_0_stmt_62555;
 lo_module_0_stmt_62556;
 lo_module_0_stmt_62557;
 lo_module_0_stmt_62558;
 lo_module_0_stmt_62559;
 lo_module_0_stmt_62560;
 lo_module_0_stmt_62561;
 lo_module_0_stmt_62562;
 lo_module_0_stmt_62563;
 lo_module_0_stmt_62564;
 lo_module_0_stmt_62565;
 lo_module_0_stmt_62566;
 lo_module_0_stmt_62567;
 lo_module_0_stmt_62568;
 lo_module_0_stmt_62569;
 lo_module_0_stmt_62570;
 lo_module_0_stmt_62571;
 lo_module_0_stmt_62572;
 lo_module_0_stmt_62573;
 lo_module_0_stmt_62574;
 lo_module_0_stmt_62575;
 lo_module_0_stmt_62576;
 lo_module_0_stmt_62577;
 lo_module_0_stmt_62578;
 lo_module_0_stmt_62579;
 lo_module_0_stmt_62580;
 lo_module_0_stmt_62581;
 lo_module_0_stmt_62582;
 lo_module_0_stmt_62583;
 lo_module_0_stmt_62584;
 lo_module_0_stmt_62585;
 lo_module_0_stmt_62586;
 lo_module_0_stmt_62587;
 lo_module_0_stmt_62588;
 lo_module_0_stmt_62589;
 lo_module_0_stmt_62590;
 lo_module_0_stmt_62591;
 lo_module_0_stmt_62592;
 lo_module_0_stmt_62593;
 lo_module_0_stmt_62594;
 lo_module_0_stmt_62595;
 lo_module_0_stmt_62596;
 lo_module_0_stmt_62597;
 lo_module_0_stmt_62598;
 lo_module_0_stmt_62599;
 lo_module_0_stmt_62600;
 lo_module_0_stmt_62601;
 lo_module_0_stmt_62602;
 lo_module_0_stmt_62603;
 lo_module_0_stmt_62604;
 lo_module_0_stmt_62605;
 lo_module_0_stmt_62606;
 lo_module_0_stmt_62607;
 lo_module_0_stmt_62608;
 lo_module_0_stmt_62609;
 lo_module_0_stmt_62610;
 lo_module_0_stmt_62611;
 lo_module_0_stmt_62612;
 lo_module_0_stmt_62613;
 lo_module_0_stmt_62614;
 lo_module_0_stmt_62615;
 lo_module_0_stmt_62616;
 lo_module_0_stmt_62617;
 lo_module_0_stmt_62618;
 lo_module_0_stmt_62619;
 lo_module_0_stmt_62620;
 lo_module_0_stmt_62621;
 lo_module_0_stmt_62622;
 lo_module_0_stmt_62623;
 lo_module_0_stmt_62624;
 lo_module_0_stmt_62625;
 lo_module_0_stmt_62626;
 lo_module_0_stmt_62627;
 lo_module_0_stmt_62628;
 lo_module_0_stmt_62629;
 lo_module_0_stmt_62630;
 lo_module_0_stmt_62631;
 lo_module_0_stmt_62632;
 lo_module_0_stmt_62633;
 lo_module_0_stmt_62634;
 lo_module_0_stmt_62635;
 lo_module_0_stmt_62636;
 lo_module_0_stmt_62637;
 lo_module_0_stmt_62638;
 lo_module_0_stmt_62639;
 lo_module_0_stmt_62640;
 lo_module_0_stmt_62641;
 lo_module_0_stmt_62642;
 lo_module_0_stmt_62643;
 lo_module_0_stmt_62644;
 lo_module_0_stmt_62645;
 lo_module_0_stmt_62646;
 lo_module_0_stmt_62647;
 lo_module_0_stmt_62648;
 lo_module_0_stmt_62649;
 lo_module_0_stmt_62650;
 lo_module_0_stmt_62651;
 lo_module_0_stmt_62652;
 lo_module_0_stmt_62653;
 lo_module_0_stmt_62654;
 lo_module_0_stmt_62655;
 lo_module_0_stmt_62656;
 lo_module_0_stmt_62657;
 lo_module_0_stmt_62658;
 lo_module_0_stmt_62659;
 lo_module_0_stmt_62660;
 lo_module_0_stmt_62661;
 lo_module_0_stmt_62662;
 lo_module_0_stmt_62663;
 lo_module_0_stmt_62664;
 lo_module_0_stmt_62665;
 lo_module_0_stmt_62666;
 lo_module_0_stmt_62667;
 lo_module_0_stmt_62668;
 lo_module_0_stmt_62669;
 lo_module_0_stmt_62670;
 lo_module_0_stmt_62671;
 lo_module_0_stmt_62672;
 lo_module_0_stmt_62673;
 lo_module_0_stmt_62674;
 lo_module_0_stmt_62675;
 lo_module_0_stmt_62676;
 lo_module_0_stmt_62677;
 lo_module_0_stmt_62678;
 lo_module_0_stmt_62679;
 lo_module_0_stmt_62680;
 lo_module_0_stmt_62681;
 lo_module_0_stmt_62682;
 lo_module_0_stmt_62683;
 lo_module_0_stmt_62684].
Lemma eval41742 choices phase te s :
 widths_ready te s -> equations choices phase te s nodes41742 ->
 (Store.acc (41742%num) s) = recompute (referenceS (Store.acc (21061%num) s) (Store.acc (30753%num) s)).
Proof.
 move=> Ready E.
 destruct Ready as [T19164 [T21061 [T76587 [T78909 [T30773 [T30765 [T30761 [T30757 [T30753 [T30749 [T76646 [W19164 [W21061 [W76587 [W78909 [W30773 [W30765 [W30761 [W30757 [W30753 [W30749 W76646]]]]]]]]]]]]]]]]]]]]].
 destruct E as [E42448 E].
 destruct E as [E42447 E].
 destruct E as [E42446 E].
 destruct E as [E42445 E].
 destruct E as [E42326 E].
 destruct E as [E42444 E].
 destruct E as [E42443 E].
 destruct E as [E42360 E].
 destruct E as [E42312 E].
 destruct E as [E42442 E].
 destruct E as [E42441 E].
 destruct E as [E42438 E].
 destruct E as [E42440 E].
 destruct E as [E42439 E].
 destruct E as [E42437 E].
 destruct E as [E42434 E].
 destruct E as [E42436 E].
 destruct E as [E42435 E].
 destruct E as [E42433 E].
 destruct E as [E42426 E].
 destruct E as [E42432 E].
 destruct E as [E42431 E].
 destruct E as [E42428 E].
 destruct E as [E42430 E].
 destruct E as [E42429 E].
 destruct E as [E42427 E].
 destruct E as [E42425 E].
 destruct E as [E42410 E].
 destruct E as [E42424 E].
 destruct E as [E42423 E].
 destruct E as [E42420 E].
 destruct E as [E42422 E].
 destruct E as [E42421 E].
 destruct E as [E42419 E].
 destruct E as [E42412 E].
 destruct E as [E42418 E].
 destruct E as [E42417 E].
 destruct E as [E42414 E].
 destruct E as [E42416 E].
 destruct E as [E42415 E].
 destruct E as [E42413 E].
 destruct E as [E42411 E].
 destruct E as [E42409 E].
 destruct E as [E42378 E].
 destruct E as [E42408 E].
 destruct E as [E42407 E].
 destruct E as [E42404 E].
 destruct E as [E42406 E].
 destruct E as [E42405 E].
 destruct E as [E42403 E].
 destruct E as [E42396 E].
 destruct E as [E42402 E].
 destruct E as [E42401 E].
 destruct E as [E42398 E].
 destruct E as [E42400 E].
 destruct E as [E42399 E].
 destruct E as [E42397 E].
 destruct E as [E42395 E].
 destruct E as [E42380 E].
 destruct E as [E42394 E].
 destruct E as [E42393 E].
 destruct E as [E42390 E].
 destruct E as [E42392 E].
 destruct E as [E42391 E].
 destruct E as [E42389 E].
 destruct E as [E42382 E].
 destruct E as [E42388 E].
 destruct E as [E42387 E].
 destruct E as [E42384 E].
 destruct E as [E42386 E].
 destruct E as [E42385 E].
 destruct E as [E42383 E].
 destruct E as [E42381 E].
 destruct E as [E42379 E].
 destruct E as [E42377 E].
 destruct E as [E42315 E].
 destruct E as [E42376 E].
 destruct E as [E42375 E].
 destruct E as [E42372 E].
 destruct E as [E42374 E].
 destruct E as [E42373 E].
 destruct E as [E42371 E].
 destruct E as [E42364 E].
 destruct E as [E42370 E].
 destruct E as [E42369 E].
 destruct E as [E42366 E].
 destruct E as [E42368 E].
 destruct E as [E42367 E].
 destruct E as [E42365 E].
 destruct E as [E42363 E].
 destruct E as [E42350 E].
 destruct E as [E42362 E].
 destruct E as [E42361 E].
 destruct E as [E42359 E].
 destruct E as [E42352 E].
 destruct E as [E42358 E].
 destruct E as [E42357 E].
 destruct E as [E42354 E].
 destruct E as [E42356 E].
 destruct E as [E42355 E].
 destruct E as [E42353 E].
 destruct E as [E42351 E].
 destruct E as [E42349 E].
 destruct E as [E42317 E].
 destruct E as [E42348 E].
 destruct E as [E42347 E].
 destruct E as [E42344 E].
 destruct E as [E42346 E].
 destruct E as [E42345 E].
 destruct E as [E42343 E].
 destruct E as [E42336 E].
 destruct E as [E42342 E].
 destruct E as [E42341 E].
 destruct E as [E42338 E].
 destruct E as [E42340 E].
 destruct E as [E42339 E].
 destruct E as [E42337 E].
 destruct E as [E42335 E].
 destruct E as [E42319 E].
 destruct E as [E42334 E].
 destruct E as [E42333 E].
 destruct E as [E42330 E].
 destruct E as [E42332 E].
 destruct E as [E42331 E].
 destruct E as [E42329 E].
 destruct E as [E42321 E].
 destruct E as [E42328 E].
 destruct E as [E42327 E].
 destruct E as [E42323 E].
 destruct E as [E42325 E].
 destruct E as [E42324 E].
 destruct E as [E42322 E].
 destruct E as [E42320 E].
 destruct E as [E42318 E].
 destruct E as [E42316 E].
 destruct E as [E42314 E].
 destruct E as [E42313 E].
 destruct E as [E42311 E].
 destruct E as [E41742 E].
 have [T42448 V42448] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E42448 Logic.eq_refl.
 have A42447 := band_wire choices phase te s (42447%num) (21061%num) (42448%num) 64 _ E42447 T21061 T42448 V42448 Logic.eq_refl.
 have A42446 := band_literal choices phase te s (42446%num) (30753%num) 64 _ E42446 T30753 Logic.eq_refl.
 have A42445 := join choices phase te s (42445%num) (42447%num) (42446%num) _ _ E42445 A42447 A42446.
 pose merged := referenceS (Store.acc (21061%num) s) (Store.acc (30753%num) s).
 have M : field te s (42445%num) 64 merged := A42445.
 have H42445 := expand_field te s (42445%num) 64 merged M (size_union _ _).
 pose o := nth false merged.
 have H42326 : field te s (42326%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := copy_field choices phase te s (42326%num) (42445%num) _ _ E42326 H42445 Logic.eq_refl.
 have H42444 : field te s (42444%num) 2 [::o 13;o 14] := cut_field choices phase te s (42444%num) (42326%num) _ _ 14 13 E42444 H42326.
 have H42443 : field te s (42443%num) 2 [::o 13;o 14] := copy_field choices phase te s (42443%num) (42444%num) _ _ E42443 H42444 Logic.eq_refl.
 have H42360 : field te s (42360%num) 2 [::o 13;o 14] := copy_field choices phase te s (42360%num) (42443%num) _ _ E42360 H42443 Logic.eq_refl.
 have H42312 : field te s (42312%num) 1 [::sd o].
 { have A := CSRPortDecode.CSRPortDecode.right choices phase te s (42312%num) (42360%num) 2 2 [::true;true] (Bcomp Beq) E42312 (proj1 H42360).
   rewrite (proj2 H42360) in A. split; first exact (proj1 E42312). exact A. }
 have H42442 : field te s (42442%num) 1 [::o 63] := cut_field choices phase te s (42442%num) (42326%num) _ _ 63 63 E42442 H42326.
 have H42441 : field te s (42441%num) 1 [::o 63] := copy_field choices phase te s (42441%num) (42442%num) _ _ E42441 H42442 Logic.eq_refl.
 have H42438 : field te s (42438%num) 1 [::o 63] := copy_field choices phase te s (42438%num) (42441%num) _ _ E42438 H42441 Logic.eq_refl.
 have H42440 : field te s (42440%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (42440%num) (42326%num) _ _ 62 43 E42440 H42326.
 have H42439 : field te s (42439%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (42439%num) (42440%num) _ _ E42439 H42440 Logic.eq_refl.
 have H42437 : field te s (42437%num) 20 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := copy_field choices phase te s (42437%num) (42439%num) _ _ E42437 H42439 Logic.eq_refl.
 have H42434 : field te s (42434%num) 21 [::o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42434%num) (42438%num) (42437%num) _ _ _ _ E42434 H42438 H42437 Logic.eq_refl Logic.eq_refl.
 have H42436 : field te s (42436%num) 1 [::o 42] := cut_field choices phase te s (42436%num) (42326%num) _ _ 42 42 E42436 H42326.
 have H42435 : field te s (42435%num) 1 [::o 42] := copy_field choices phase te s (42435%num) (42436%num) _ _ E42435 H42436 Logic.eq_refl.
 have H42433 : field te s (42433%num) 1 [::o 42] := copy_field choices phase te s (42433%num) (42435%num) _ _ E42433 H42435 Logic.eq_refl.
 have H42426 : field te s (42426%num) 22 [::o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42426%num) (42434%num) (42433%num) _ _ _ _ E42426 H42434 H42433 Logic.eq_refl Logic.eq_refl.
 have H42432 : field te s (42432%num) 1 [::o 41] := cut_field choices phase te s (42432%num) (42326%num) _ _ 41 41 E42432 H42326.
 have H42431 : field te s (42431%num) 1 [::o 41] := copy_field choices phase te s (42431%num) (42432%num) _ _ E42431 H42432 Logic.eq_refl.
 have H42428 : field te s (42428%num) 1 [::o 41] := copy_field choices phase te s (42428%num) (42431%num) _ _ E42428 H42431 Logic.eq_refl.
 have H42430 : field te s (42430%num) 1 [::o 40] := cut_field choices phase te s (42430%num) (42326%num) _ _ 40 40 E42430 H42326.
 have H42429 : field te s (42429%num) 1 [::o 40] := copy_field choices phase te s (42429%num) (42430%num) _ _ E42429 H42430 Logic.eq_refl.
 have H42427 : field te s (42427%num) 1 [::o 40] := copy_field choices phase te s (42427%num) (42429%num) _ _ E42427 H42429 Logic.eq_refl.
 have H42425 : field te s (42425%num) 2 [::o 40;o 41] := glue choices phase te s (42425%num) (42428%num) (42427%num) _ _ _ _ E42425 H42428 H42427 Logic.eq_refl Logic.eq_refl.
 have H42410 : field te s (42410%num) 24 [::o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42410%num) (42426%num) (42425%num) _ _ _ _ E42410 H42426 H42425 Logic.eq_refl Logic.eq_refl.
 have H42424 : field te s (42424%num) 1 [::o 39] := cut_field choices phase te s (42424%num) (42326%num) _ _ 39 39 E42424 H42326.
 have H42423 : field te s (42423%num) 1 [::o 39] := copy_field choices phase te s (42423%num) (42424%num) _ _ E42423 H42424 Logic.eq_refl.
 have H42420 : field te s (42420%num) 1 [::o 39] := copy_field choices phase te s (42420%num) (42423%num) _ _ E42420 H42423 Logic.eq_refl.
 have H42422 : field te s (42422%num) 1 [::o 38] := cut_field choices phase te s (42422%num) (42326%num) _ _ 38 38 E42422 H42326.
 have H42421 : field te s (42421%num) 1 [::o 38] := copy_field choices phase te s (42421%num) (42422%num) _ _ E42421 H42422 Logic.eq_refl.
 have H42419 : field te s (42419%num) 1 [::o 38] := copy_field choices phase te s (42419%num) (42421%num) _ _ E42419 H42421 Logic.eq_refl.
 have H42412 : field te s (42412%num) 2 [::o 38;o 39] := glue choices phase te s (42412%num) (42420%num) (42419%num) _ _ _ _ E42412 H42420 H42419 Logic.eq_refl Logic.eq_refl.
 have H42418 : field te s (42418%num) 1 [::o 37] := cut_field choices phase te s (42418%num) (42326%num) _ _ 37 37 E42418 H42326.
 have H42417 : field te s (42417%num) 1 [::o 37] := copy_field choices phase te s (42417%num) (42418%num) _ _ E42417 H42418 Logic.eq_refl.
 have H42414 : field te s (42414%num) 1 [::o 37] := copy_field choices phase te s (42414%num) (42417%num) _ _ E42414 H42417 Logic.eq_refl.
 have H42416 : field te s (42416%num) 1 [::o 36] := cut_field choices phase te s (42416%num) (42326%num) _ _ 36 36 E42416 H42326.
 have H42415 : field te s (42415%num) 1 [::o 36] := copy_field choices phase te s (42415%num) (42416%num) _ _ E42415 H42416 Logic.eq_refl.
 have H42413 : field te s (42413%num) 1 [::o 36] := copy_field choices phase te s (42413%num) (42415%num) _ _ E42413 H42415 Logic.eq_refl.
 have H42411 : field te s (42411%num) 2 [::o 36;o 37] := glue choices phase te s (42411%num) (42414%num) (42413%num) _ _ _ _ E42411 H42414 H42413 Logic.eq_refl Logic.eq_refl.
 have H42409 : field te s (42409%num) 4 [::o 36;o 37;o 38;o 39] := glue choices phase te s (42409%num) (42412%num) (42411%num) _ _ _ _ E42409 H42412 H42411 Logic.eq_refl Logic.eq_refl.
 have H42378 : field te s (42378%num) 28 [::o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42378%num) (42410%num) (42409%num) _ _ _ _ E42378 H42410 H42409 Logic.eq_refl Logic.eq_refl.
 have H42408 : field te s (42408%num) 2 [::o 34;o 35] := cut_field choices phase te s (42408%num) (42326%num) _ _ 35 34 E42408 H42326.
 have H42407 : field te s (42407%num) 2 [::o 34;o 35] := copy_field choices phase te s (42407%num) (42408%num) _ _ E42407 H42408 Logic.eq_refl.
 have H42404 : field te s (42404%num) 2 [::o 34;o 35] := copy_field choices phase te s (42404%num) (42407%num) _ _ E42404 H42407 Logic.eq_refl.
 have H42406 : field te s (42406%num) 2 [::o 32;o 33] := cut_field choices phase te s (42406%num) (42326%num) _ _ 33 32 E42406 H42326.
 have H42405 : field te s (42405%num) 2 [::o 32;o 33] := copy_field choices phase te s (42405%num) (42406%num) _ _ E42405 H42406 Logic.eq_refl.
 have H42403 : field te s (42403%num) 2 [::o 32;o 33] := copy_field choices phase te s (42403%num) (42405%num) _ _ E42403 H42405 Logic.eq_refl.
 have H42396 : field te s (42396%num) 4 [::o 32;o 33;o 34;o 35] := glue choices phase te s (42396%num) (42404%num) (42403%num) _ _ _ _ E42396 H42404 H42403 Logic.eq_refl Logic.eq_refl.
 have H42402 : field te s (42402%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := cut_field choices phase te s (42402%num) (42326%num) _ _ 31 25 E42402 H42326.
 have H42401 : field te s (42401%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (42401%num) (42402%num) _ _ E42401 H42402 Logic.eq_refl.
 have H42398 : field te s (42398%num) 7 [::o 25;o 26;o 27;o 28;o 29;o 30;o 31] := copy_field choices phase te s (42398%num) (42401%num) _ _ E42398 H42401 Logic.eq_refl.
 have H42400 : field te s (42400%num) 1 [::o 24] := cut_field choices phase te s (42400%num) (42326%num) _ _ 24 24 E42400 H42326.
 have H42399 : field te s (42399%num) 1 [::o 24] := copy_field choices phase te s (42399%num) (42400%num) _ _ E42399 H42400 Logic.eq_refl.
 have H42397 : field te s (42397%num) 1 [::o 24] := copy_field choices phase te s (42397%num) (42399%num) _ _ E42397 H42399 Logic.eq_refl.
 have H42395 : field te s (42395%num) 8 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31] := glue choices phase te s (42395%num) (42398%num) (42397%num) _ _ _ _ E42395 H42398 H42397 Logic.eq_refl Logic.eq_refl.
 have H42380 : field te s (42380%num) 12 [::o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (42380%num) (42396%num) (42395%num) _ _ _ _ E42380 H42396 H42395 Logic.eq_refl Logic.eq_refl.
 have H42394 : field te s (42394%num) 1 [::o 23] := cut_field choices phase te s (42394%num) (42326%num) _ _ 23 23 E42394 H42326.
 have H42393 : field te s (42393%num) 1 [::o 23] := copy_field choices phase te s (42393%num) (42394%num) _ _ E42393 H42394 Logic.eq_refl.
 have H42390 : field te s (42390%num) 1 [::o 23] := copy_field choices phase te s (42390%num) (42393%num) _ _ E42390 H42393 Logic.eq_refl.
 have H42392 : field te s (42392%num) 1 [::o 22] := cut_field choices phase te s (42392%num) (42326%num) _ _ 22 22 E42392 H42326.
 have H42391 : field te s (42391%num) 1 [::o 22] := copy_field choices phase te s (42391%num) (42392%num) _ _ E42391 H42392 Logic.eq_refl.
 have H42389 : field te s (42389%num) 1 [::o 22] := copy_field choices phase te s (42389%num) (42391%num) _ _ E42389 H42391 Logic.eq_refl.
 have H42382 : field te s (42382%num) 2 [::o 22;o 23] := glue choices phase te s (42382%num) (42390%num) (42389%num) _ _ _ _ E42382 H42390 H42389 Logic.eq_refl Logic.eq_refl.
 have H42388 : field te s (42388%num) 1 [::o 21] := cut_field choices phase te s (42388%num) (42326%num) _ _ 21 21 E42388 H42326.
 have H42387 : field te s (42387%num) 1 [::o 21] := copy_field choices phase te s (42387%num) (42388%num) _ _ E42387 H42388 Logic.eq_refl.
 have H42384 : field te s (42384%num) 1 [::o 21] := copy_field choices phase te s (42384%num) (42387%num) _ _ E42384 H42387 Logic.eq_refl.
 have H42386 : field te s (42386%num) 1 [::o 20] := cut_field choices phase te s (42386%num) (42326%num) _ _ 20 20 E42386 H42326.
 have H42385 : field te s (42385%num) 1 [::o 20] := copy_field choices phase te s (42385%num) (42386%num) _ _ E42385 H42386 Logic.eq_refl.
 have H42383 : field te s (42383%num) 1 [::o 20] := copy_field choices phase te s (42383%num) (42385%num) _ _ E42383 H42385 Logic.eq_refl.
 have H42381 : field te s (42381%num) 2 [::o 20;o 21] := glue choices phase te s (42381%num) (42384%num) (42383%num) _ _ _ _ E42381 H42384 H42383 Logic.eq_refl Logic.eq_refl.
 have H42379 : field te s (42379%num) 4 [::o 20;o 21;o 22;o 23] := glue choices phase te s (42379%num) (42382%num) (42381%num) _ _ _ _ E42379 H42382 H42381 Logic.eq_refl Logic.eq_refl.
 have H42377 : field te s (42377%num) 16 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35] := glue choices phase te s (42377%num) (42380%num) (42379%num) _ _ _ _ E42377 H42380 H42379 Logic.eq_refl Logic.eq_refl.
 have H42315 : field te s (42315%num) 44 [::o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42315%num) (42378%num) (42377%num) _ _ _ _ E42315 H42378 H42377 Logic.eq_refl Logic.eq_refl.
 have H42376 : field te s (42376%num) 1 [::o 19] := cut_field choices phase te s (42376%num) (42326%num) _ _ 19 19 E42376 H42326.
 have H42375 : field te s (42375%num) 1 [::o 19] := copy_field choices phase te s (42375%num) (42376%num) _ _ E42375 H42376 Logic.eq_refl.
 have H42372 : field te s (42372%num) 1 [::o 19] := copy_field choices phase te s (42372%num) (42375%num) _ _ E42372 H42375 Logic.eq_refl.
 have H42374 : field te s (42374%num) 1 [::o 18] := cut_field choices phase te s (42374%num) (42326%num) _ _ 18 18 E42374 H42326.
 have H42373 : field te s (42373%num) 1 [::o 18] := copy_field choices phase te s (42373%num) (42374%num) _ _ E42373 H42374 Logic.eq_refl.
 have H42371 : field te s (42371%num) 1 [::o 18] := copy_field choices phase te s (42371%num) (42373%num) _ _ E42371 H42373 Logic.eq_refl.
 have H42364 : field te s (42364%num) 2 [::o 18;o 19] := glue choices phase te s (42364%num) (42372%num) (42371%num) _ _ _ _ E42364 H42372 H42371 Logic.eq_refl Logic.eq_refl.
 have H42370 : field te s (42370%num) 1 [::o 17] := cut_field choices phase te s (42370%num) (42326%num) _ _ 17 17 E42370 H42326.
 have H42369 : field te s (42369%num) 1 [::o 17] := copy_field choices phase te s (42369%num) (42370%num) _ _ E42369 H42370 Logic.eq_refl.
 have H42366 : field te s (42366%num) 1 [::o 17] := copy_field choices phase te s (42366%num) (42369%num) _ _ E42366 H42369 Logic.eq_refl.
 have H42368 : field te s (42368%num) 2 [::o 15;o 16] := cut_field choices phase te s (42368%num) (42326%num) _ _ 16 15 E42368 H42326.
 have H42367 : field te s (42367%num) 2 [::o 15;o 16] := copy_field choices phase te s (42367%num) (42368%num) _ _ E42367 H42368 Logic.eq_refl.
 have H42365 : field te s (42365%num) 2 [::o 15;o 16] := copy_field choices phase te s (42365%num) (42367%num) _ _ E42365 H42367 Logic.eq_refl.
 have H42363 : field te s (42363%num) 3 [::o 15;o 16;o 17] := glue choices phase te s (42363%num) (42366%num) (42365%num) _ _ _ _ E42363 H42366 H42365 Logic.eq_refl Logic.eq_refl.
 have H42350 : field te s (42350%num) 5 [::o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42350%num) (42364%num) (42363%num) _ _ _ _ E42350 H42364 H42363 Logic.eq_refl Logic.eq_refl.
 have H42362 : field te s (42362%num) 2 [::o 11;o 12] := cut_field choices phase te s (42362%num) (42326%num) _ _ 12 11 E42362 H42326.
 have H42361 : field te s (42361%num) 2 [::o 11;o 12] := copy_field choices phase te s (42361%num) (42362%num) _ _ E42361 H42362 Logic.eq_refl.
 have H42359 : field te s (42359%num) 2 [::o 11;o 12] := copy_field choices phase te s (42359%num) (42361%num) _ _ E42359 H42361 Logic.eq_refl.
 have H42352 : field te s (42352%num) 4 [::o 11;o 12;o 13;o 14] := glue choices phase te s (42352%num) (42360%num) (42359%num) _ _ _ _ E42352 H42360 H42359 Logic.eq_refl Logic.eq_refl.
 have H42358 : field te s (42358%num) 2 [::o 9;o 10] := cut_field choices phase te s (42358%num) (42326%num) _ _ 10 9 E42358 H42326.
 have H42357 : field te s (42357%num) 2 [::o 9;o 10] := copy_field choices phase te s (42357%num) (42358%num) _ _ E42357 H42358 Logic.eq_refl.
 have H42354 : field te s (42354%num) 2 [::o 9;o 10] := copy_field choices phase te s (42354%num) (42357%num) _ _ E42354 H42357 Logic.eq_refl.
 have H42356 : field te s (42356%num) 1 [::o 8] := cut_field choices phase te s (42356%num) (42326%num) _ _ 8 8 E42356 H42326.
 have H42355 : field te s (42355%num) 1 [::o 8] := copy_field choices phase te s (42355%num) (42356%num) _ _ E42355 H42356 Logic.eq_refl.
 have H42353 : field te s (42353%num) 1 [::o 8] := copy_field choices phase te s (42353%num) (42355%num) _ _ E42353 H42355 Logic.eq_refl.
 have H42351 : field te s (42351%num) 3 [::o 8;o 9;o 10] := glue choices phase te s (42351%num) (42354%num) (42353%num) _ _ _ _ E42351 H42354 H42353 Logic.eq_refl Logic.eq_refl.
 have H42349 : field te s (42349%num) 7 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14] := glue choices phase te s (42349%num) (42352%num) (42351%num) _ _ _ _ E42349 H42352 H42351 Logic.eq_refl Logic.eq_refl.
 have H42317 : field te s (42317%num) 12 [::o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42317%num) (42350%num) (42349%num) _ _ _ _ E42317 H42350 H42349 Logic.eq_refl Logic.eq_refl.
 have H42348 : field te s (42348%num) 1 [::o 7] := cut_field choices phase te s (42348%num) (42326%num) _ _ 7 7 E42348 H42326.
 have H42347 : field te s (42347%num) 1 [::o 7] := copy_field choices phase te s (42347%num) (42348%num) _ _ E42347 H42348 Logic.eq_refl.
 have H42344 : field te s (42344%num) 1 [::o 7] := copy_field choices phase te s (42344%num) (42347%num) _ _ E42344 H42347 Logic.eq_refl.
 have H42346 : field te s (42346%num) 1 [::o 6] := cut_field choices phase te s (42346%num) (42326%num) _ _ 6 6 E42346 H42326.
 have H42345 : field te s (42345%num) 1 [::o 6] := copy_field choices phase te s (42345%num) (42346%num) _ _ E42345 H42346 Logic.eq_refl.
 have H42343 : field te s (42343%num) 1 [::o 6] := copy_field choices phase te s (42343%num) (42345%num) _ _ E42343 H42345 Logic.eq_refl.
 have H42336 : field te s (42336%num) 2 [::o 6;o 7] := glue choices phase te s (42336%num) (42344%num) (42343%num) _ _ _ _ E42336 H42344 H42343 Logic.eq_refl Logic.eq_refl.
 have H42342 : field te s (42342%num) 1 [::o 5] := cut_field choices phase te s (42342%num) (42326%num) _ _ 5 5 E42342 H42326.
 have H42341 : field te s (42341%num) 1 [::o 5] := copy_field choices phase te s (42341%num) (42342%num) _ _ E42341 H42342 Logic.eq_refl.
 have H42338 : field te s (42338%num) 1 [::o 5] := copy_field choices phase te s (42338%num) (42341%num) _ _ E42338 H42341 Logic.eq_refl.
 have H42340 : field te s (42340%num) 1 [::o 4] := cut_field choices phase te s (42340%num) (42326%num) _ _ 4 4 E42340 H42326.
 have H42339 : field te s (42339%num) 1 [::o 4] := copy_field choices phase te s (42339%num) (42340%num) _ _ E42339 H42340 Logic.eq_refl.
 have H42337 : field te s (42337%num) 1 [::o 4] := copy_field choices phase te s (42337%num) (42339%num) _ _ E42337 H42339 Logic.eq_refl.
 have H42335 : field te s (42335%num) 2 [::o 4;o 5] := glue choices phase te s (42335%num) (42338%num) (42337%num) _ _ _ _ E42335 H42338 H42337 Logic.eq_refl Logic.eq_refl.
 have H42319 : field te s (42319%num) 4 [::o 4;o 5;o 6;o 7] := glue choices phase te s (42319%num) (42336%num) (42335%num) _ _ _ _ E42319 H42336 H42335 Logic.eq_refl Logic.eq_refl.
 have H42334 : field te s (42334%num) 1 [::o 3] := cut_field choices phase te s (42334%num) (42326%num) _ _ 3 3 E42334 H42326.
 have H42333 : field te s (42333%num) 1 [::o 3] := copy_field choices phase te s (42333%num) (42334%num) _ _ E42333 H42334 Logic.eq_refl.
 have H42330 : field te s (42330%num) 1 [::o 3] := copy_field choices phase te s (42330%num) (42333%num) _ _ E42330 H42333 Logic.eq_refl.
 have H42332 : field te s (42332%num) 1 [::o 2] := cut_field choices phase te s (42332%num) (42326%num) _ _ 2 2 E42332 H42326.
 have H42331 : field te s (42331%num) 1 [::o 2] := copy_field choices phase te s (42331%num) (42332%num) _ _ E42331 H42332 Logic.eq_refl.
 have H42329 : field te s (42329%num) 1 [::o 2] := copy_field choices phase te s (42329%num) (42331%num) _ _ E42329 H42331 Logic.eq_refl.
 have H42321 : field te s (42321%num) 2 [::o 2;o 3] := glue choices phase te s (42321%num) (42330%num) (42329%num) _ _ _ _ E42321 H42330 H42329 Logic.eq_refl Logic.eq_refl.
 have H42328 : field te s (42328%num) 1 [::o 1] := cut_field choices phase te s (42328%num) (42326%num) _ _ 1 1 E42328 H42326.
 have H42327 : field te s (42327%num) 1 [::o 1] := copy_field choices phase te s (42327%num) (42328%num) _ _ E42327 H42328 Logic.eq_refl.
 have H42323 : field te s (42323%num) 1 [::o 1] := copy_field choices phase te s (42323%num) (42327%num) _ _ E42323 H42327 Logic.eq_refl.
 have H42325 : field te s (42325%num) 1 [::o 0] := cut_field choices phase te s (42325%num) (42326%num) _ _ 0 0 E42325 H42326.
 have H42324 : field te s (42324%num) 1 [::o 0] := copy_field choices phase te s (42324%num) (42325%num) _ _ E42324 H42325 Logic.eq_refl.
 have H42322 : field te s (42322%num) 1 [::o 0] := copy_field choices phase te s (42322%num) (42324%num) _ _ E42322 H42324 Logic.eq_refl.
 have H42320 : field te s (42320%num) 2 [::o 0;o 1] := glue choices phase te s (42320%num) (42323%num) (42322%num) _ _ _ _ E42320 H42323 H42322 Logic.eq_refl Logic.eq_refl.
 have H42318 : field te s (42318%num) 4 [::o 0;o 1;o 2;o 3] := glue choices phase te s (42318%num) (42321%num) (42320%num) _ _ _ _ E42318 H42321 H42320 Logic.eq_refl Logic.eq_refl.
 have H42316 : field te s (42316%num) 8 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7] := glue choices phase te s (42316%num) (42319%num) (42318%num) _ _ _ _ E42316 H42319 H42318 Logic.eq_refl Logic.eq_refl.
 have H42314 : field te s (42314%num) 20 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19] := glue choices phase te s (42314%num) (42317%num) (42316%num) _ _ _ _ E42314 H42317 H42316 Logic.eq_refl Logic.eq_refl.
 have H42313 : field te s (42313%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;o 63] := glue choices phase te s (42313%num) (42315%num) (42314%num) _ _ _ _ E42313 H42315 H42314 Logic.eq_refl Logic.eq_refl.
 have H42311 : field te s (42311%num) 63 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62] := cut_field choices phase te s (42311%num) (42313%num) _ _ 62 0 E42311 H42313.
 have H41742 : field te s (41742%num) 64 [::o 0;o 1;o 2;o 3;o 4;o 5;o 6;o 7;o 8;o 9;o 10;o 11;o 12;o 13;o 14;o 15;o 16;o 17;o 18;o 19;o 20;o 21;o 22;o 23;o 24;o 25;o 26;o 27;o 28;o 29;o 30;o 31;o 32;o 33;o 34;o 35;o 36;o 37;o 38;o 39;o 40;o 41;o 42;o 43;o 44;o 45;o 46;o 47;o 48;o 49;o 50;o 51;o 52;o 53;o 54;o 55;o 56;o 57;o 58;o 59;o 60;o 61;o 62;sd o] := glue choices phase te s (41742%num) (42312%num) (42311%num) _ _ _ _ E41742 H42312 H42311 Logic.eq_refl Logic.eq_refl.
 exact (proj2 H41742).
Qed.
Print Assumptions eval41742.
End CSRPortStatusDecoded.
