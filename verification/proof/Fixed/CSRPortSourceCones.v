From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.

From NutFixed Require Import CSRZero.

Module CSRPortSourceCones.

Fixpoint equations choices phase te s (ss:seq LoCircuit.LoCircuit.stmt) : Prop :=
 match ss with
 | [::] => True
 | h :: t => CSRZero.CSRZero.equation choices phase [::] te s h /\ equations choices phase te s t
 end.
Fixpoint widths (te:TE.env) (ws:seq (VarOrder.T * nat)) : Prop :=
 match ws with
 | [::] => True
 | (v,w) :: t => TE.vtyp v te = Fuint w /\ widths te t
 end.

Definition mscratch_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_19931;
 lo_module_0_stmt_19937;
 lo_module_0_stmt_19932;
 lo_module_0_stmt_19925;
 lo_module_0_stmt_19938;
 lo_module_0_stmt_19943;
 lo_module_0_stmt_19933;
 lo_module_0_stmt_19926;
 lo_module_0_stmt_19927;
 lo_module_0_stmt_19939;
 lo_module_0_stmt_19944;
 lo_module_0_stmt_19934;
 lo_module_0_stmt_19774;
 lo_module_0_stmt_19775;
 lo_module_0_stmt_19940;
 lo_module_0_stmt_19945;
 lo_module_0_stmt_19935;
 lo_module_0_stmt_19928;
 lo_module_0_stmt_19941;
 lo_module_0_stmt_19946;
 lo_module_0_stmt_19936;
 lo_module_0_stmt_19929;
 lo_module_0_stmt_19930;
 lo_module_0_stmt_19942;
 lo_module_0_stmt_19947;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_55794;
 lo_module_0_stmt_55795;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_57005;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_58223;
 lo_module_0_stmt_58224;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_59434;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_26483;
 lo_module_0_stmt_26484;
 lo_module_0_stmt_26486;
 lo_module_0_stmt_26487;
 lo_module_0_stmt_26489;
 lo_module_0_stmt_26490;
 lo_module_0_stmt_26492;
 lo_module_0_stmt_26493;
 lo_module_0_stmt_26495;
 lo_module_0_stmt_26496;
 lo_module_0_stmt_26498;
 lo_module_0_stmt_26499;
 lo_module_0_stmt_63541;
 lo_module_0_stmt_63538;
 lo_module_0_stmt_63539;
 lo_module_0_stmt_63540;
 lo_module_0_stmt_63542;
 lo_module_0_stmt_63543;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_63548;
 lo_module_0_stmt_63545;
 lo_module_0_stmt_63546;
 lo_module_0_stmt_63547;
 lo_module_0_stmt_63549;
 lo_module_0_stmt_63550;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_63555;
 lo_module_0_stmt_63552;
 lo_module_0_stmt_63553;
 lo_module_0_stmt_63554;
 lo_module_0_stmt_63556;
 lo_module_0_stmt_63557;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_63562;
 lo_module_0_stmt_63559;
 lo_module_0_stmt_63560;
 lo_module_0_stmt_63561;
 lo_module_0_stmt_63563;
 lo_module_0_stmt_63564;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_63569;
 lo_module_0_stmt_63566;
 lo_module_0_stmt_63567;
 lo_module_0_stmt_63568;
 lo_module_0_stmt_63570;
 lo_module_0_stmt_63571;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_63530;
 lo_module_0_stmt_63527;
 lo_module_0_stmt_63528;
 lo_module_0_stmt_63529;
 lo_module_0_stmt_63532;
 lo_module_0_stmt_63533;
 lo_module_0_stmt_63531;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19737;
 lo_module_0_stmt_20222;
 lo_module_0_stmt_20223;
 lo_module_0_stmt_20221;
 lo_module_0_stmt_20224;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_20220;
 lo_module_0_stmt_20219;
 lo_module_0_stmt_63537;
 lo_module_0_stmt_63544;
 lo_module_0_stmt_63551;
 lo_module_0_stmt_63558;
 lo_module_0_stmt_63565;
 lo_module_0_stmt_63525].
Definition mscratch_widths : seq (VarOrder.T * nat) := [::
 ((76039%num), 64);
 ((76035%num), 64);
 ((76944%num), 64);
 ((30773%num), 64);
 ((49028%num), 64);
 ((47823%num), 64);
 ((46612%num), 64);
 ((45407%num), 64);
 ((76037%num), 7);
 ((78898%num), 12);
 ((19671%num), 12);
 ((26367%num), 5);
 ((19145%num), 32);
 ((79019%num), 1);
 ((76597%num), 64);
 ((21510%num), 64);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((41486%num), 64);
 ((78921%num), 64)].
Definition sscratch_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_74690;
 lo_module_0_stmt_74687;
 lo_module_0_stmt_74688;
 lo_module_0_stmt_74689;
 lo_module_0_stmt_74691;
 lo_module_0_stmt_74692;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_74697;
 lo_module_0_stmt_74694;
 lo_module_0_stmt_74695;
 lo_module_0_stmt_74696;
 lo_module_0_stmt_74698;
 lo_module_0_stmt_74699;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_74704;
 lo_module_0_stmt_74701;
 lo_module_0_stmt_74702;
 lo_module_0_stmt_74703;
 lo_module_0_stmt_74705;
 lo_module_0_stmt_74706;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_74711;
 lo_module_0_stmt_74708;
 lo_module_0_stmt_74709;
 lo_module_0_stmt_74710;
 lo_module_0_stmt_74712;
 lo_module_0_stmt_74713;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_74718;
 lo_module_0_stmt_74715;
 lo_module_0_stmt_74716;
 lo_module_0_stmt_74717;
 lo_module_0_stmt_74719;
 lo_module_0_stmt_74720;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_74679;
 lo_module_0_stmt_74676;
 lo_module_0_stmt_74677;
 lo_module_0_stmt_74678;
 lo_module_0_stmt_74681;
 lo_module_0_stmt_74682;
 lo_module_0_stmt_74680;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19689;
 lo_module_0_stmt_20008;
 lo_module_0_stmt_20009;
 lo_module_0_stmt_20007;
 lo_module_0_stmt_20010;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_20006;
 lo_module_0_stmt_20005;
 lo_module_0_stmt_74686;
 lo_module_0_stmt_74693;
 lo_module_0_stmt_74700;
 lo_module_0_stmt_74707;
 lo_module_0_stmt_74714;
 lo_module_0_stmt_74674].
Definition sscratch_widths : seq (VarOrder.T * nat) := [::
 ((76567%num), 64);
 ((21044%num), 64);
 ((19671%num), 12);
 ((78898%num), 12);
 ((79019%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((31259%num), 64);
 ((30773%num), 64);
 ((78921%num), 64)].
Definition pmpcfg0_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_68054;
 lo_module_0_stmt_68051;
 lo_module_0_stmt_68052;
 lo_module_0_stmt_68053;
 lo_module_0_stmt_68055;
 lo_module_0_stmt_68056;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_68061;
 lo_module_0_stmt_68058;
 lo_module_0_stmt_68059;
 lo_module_0_stmt_68060;
 lo_module_0_stmt_68062;
 lo_module_0_stmt_68063;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_68068;
 lo_module_0_stmt_68065;
 lo_module_0_stmt_68066;
 lo_module_0_stmt_68067;
 lo_module_0_stmt_68069;
 lo_module_0_stmt_68070;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_68075;
 lo_module_0_stmt_68072;
 lo_module_0_stmt_68073;
 lo_module_0_stmt_68074;
 lo_module_0_stmt_68076;
 lo_module_0_stmt_68077;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_68082;
 lo_module_0_stmt_68079;
 lo_module_0_stmt_68080;
 lo_module_0_stmt_68081;
 lo_module_0_stmt_68083;
 lo_module_0_stmt_68084;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_68043;
 lo_module_0_stmt_68040;
 lo_module_0_stmt_68041;
 lo_module_0_stmt_68042;
 lo_module_0_stmt_68045;
 lo_module_0_stmt_68046;
 lo_module_0_stmt_68044;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19757;
 lo_module_0_stmt_20250;
 lo_module_0_stmt_20251;
 lo_module_0_stmt_20249;
 lo_module_0_stmt_20252;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_20248;
 lo_module_0_stmt_20247;
 lo_module_0_stmt_68050;
 lo_module_0_stmt_68057;
 lo_module_0_stmt_68064;
 lo_module_0_stmt_68071;
 lo_module_0_stmt_68078;
 lo_module_0_stmt_68038].
Definition pmpcfg0_widths : seq (VarOrder.T * nat) := [::
 ((76563%num), 64);
 ((21313%num), 64);
 ((19671%num), 12);
 ((78898%num), 12);
 ((79019%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((37383%num), 64);
 ((30773%num), 64);
 ((78921%num), 64)].
Definition pmpcfg1_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_68131;
 lo_module_0_stmt_68128;
 lo_module_0_stmt_68129;
 lo_module_0_stmt_68130;
 lo_module_0_stmt_68132;
 lo_module_0_stmt_68133;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_68138;
 lo_module_0_stmt_68135;
 lo_module_0_stmt_68136;
 lo_module_0_stmt_68137;
 lo_module_0_stmt_68139;
 lo_module_0_stmt_68140;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_68145;
 lo_module_0_stmt_68142;
 lo_module_0_stmt_68143;
 lo_module_0_stmt_68144;
 lo_module_0_stmt_68146;
 lo_module_0_stmt_68147;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_68152;
 lo_module_0_stmt_68149;
 lo_module_0_stmt_68150;
 lo_module_0_stmt_68151;
 lo_module_0_stmt_68153;
 lo_module_0_stmt_68154;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_68159;
 lo_module_0_stmt_68156;
 lo_module_0_stmt_68157;
 lo_module_0_stmt_68158;
 lo_module_0_stmt_68160;
 lo_module_0_stmt_68161;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_68120;
 lo_module_0_stmt_68117;
 lo_module_0_stmt_68118;
 lo_module_0_stmt_68119;
 lo_module_0_stmt_68122;
 lo_module_0_stmt_68123;
 lo_module_0_stmt_68121;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19759;
 lo_module_0_stmt_20215;
 lo_module_0_stmt_20216;
 lo_module_0_stmt_20214;
 lo_module_0_stmt_20217;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_20213;
 lo_module_0_stmt_20212;
 lo_module_0_stmt_68127;
 lo_module_0_stmt_68134;
 lo_module_0_stmt_68141;
 lo_module_0_stmt_68148;
 lo_module_0_stmt_68155;
 lo_module_0_stmt_68115].
Definition pmpcfg1_widths : seq (VarOrder.T * nat) := [::
 ((76561%num), 64);
 ((21310%num), 64);
 ((19671%num), 12);
 ((78898%num), 12);
 ((79019%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((37312%num), 64);
 ((30773%num), 64);
 ((78921%num), 64)].
End CSRPortSourceCones.
