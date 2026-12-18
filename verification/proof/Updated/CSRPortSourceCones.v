From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import CSRZero.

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
 lo_module_0_stmt_19925;
 lo_module_0_stmt_19931;
 lo_module_0_stmt_19926;
 lo_module_0_stmt_19919;
 lo_module_0_stmt_19932;
 lo_module_0_stmt_19937;
 lo_module_0_stmt_19927;
 lo_module_0_stmt_19920;
 lo_module_0_stmt_19921;
 lo_module_0_stmt_19933;
 lo_module_0_stmt_19938;
 lo_module_0_stmt_19928;
 lo_module_0_stmt_19768;
 lo_module_0_stmt_19769;
 lo_module_0_stmt_19934;
 lo_module_0_stmt_19939;
 lo_module_0_stmt_19929;
 lo_module_0_stmt_19922;
 lo_module_0_stmt_19935;
 lo_module_0_stmt_19940;
 lo_module_0_stmt_19930;
 lo_module_0_stmt_19923;
 lo_module_0_stmt_19924;
 lo_module_0_stmt_19936;
 lo_module_0_stmt_19941;
 lo_module_0_stmt_19942;
 lo_module_0_stmt_55776;
 lo_module_0_stmt_55777;
 lo_module_0_stmt_55778;
 lo_module_0_stmt_56987;
 lo_module_0_stmt_56988;
 lo_module_0_stmt_56996;
 lo_module_0_stmt_58205;
 lo_module_0_stmt_58206;
 lo_module_0_stmt_58207;
 lo_module_0_stmt_59416;
 lo_module_0_stmt_59417;
 lo_module_0_stmt_26477;
 lo_module_0_stmt_26478;
 lo_module_0_stmt_26480;
 lo_module_0_stmt_26481;
 lo_module_0_stmt_26483;
 lo_module_0_stmt_26484;
 lo_module_0_stmt_26486;
 lo_module_0_stmt_26487;
 lo_module_0_stmt_26489;
 lo_module_0_stmt_26490;
 lo_module_0_stmt_26492;
 lo_module_0_stmt_26493;
 lo_module_0_stmt_63523;
 lo_module_0_stmt_63520;
 lo_module_0_stmt_63521;
 lo_module_0_stmt_63522;
 lo_module_0_stmt_63524;
 lo_module_0_stmt_63525;
 lo_module_0_stmt_55778;
 lo_module_0_stmt_63530;
 lo_module_0_stmt_63527;
 lo_module_0_stmt_63528;
 lo_module_0_stmt_63529;
 lo_module_0_stmt_63531;
 lo_module_0_stmt_63532;
 lo_module_0_stmt_56988;
 lo_module_0_stmt_63537;
 lo_module_0_stmt_63534;
 lo_module_0_stmt_63535;
 lo_module_0_stmt_63536;
 lo_module_0_stmt_63538;
 lo_module_0_stmt_63539;
 lo_module_0_stmt_56996;
 lo_module_0_stmt_63544;
 lo_module_0_stmt_63541;
 lo_module_0_stmt_63542;
 lo_module_0_stmt_63543;
 lo_module_0_stmt_63545;
 lo_module_0_stmt_63546;
 lo_module_0_stmt_58207;
 lo_module_0_stmt_63551;
 lo_module_0_stmt_63548;
 lo_module_0_stmt_63549;
 lo_module_0_stmt_63550;
 lo_module_0_stmt_63552;
 lo_module_0_stmt_63553;
 lo_module_0_stmt_59417;
 lo_module_0_stmt_63512;
 lo_module_0_stmt_63509;
 lo_module_0_stmt_63510;
 lo_module_0_stmt_63511;
 lo_module_0_stmt_63514;
 lo_module_0_stmt_63515;
 lo_module_0_stmt_63513;
 lo_module_0_stmt_28752;
 lo_module_0_stmt_19731;
 lo_module_0_stmt_20216;
 lo_module_0_stmt_20217;
 lo_module_0_stmt_20215;
 lo_module_0_stmt_20218;
 lo_module_0_stmt_19942;
 lo_module_0_stmt_20214;
 lo_module_0_stmt_20213;
 lo_module_0_stmt_63519;
 lo_module_0_stmt_63526;
 lo_module_0_stmt_63533;
 lo_module_0_stmt_63540;
 lo_module_0_stmt_63547;
 lo_module_0_stmt_63507].
Definition mscratch_widths : seq (VarOrder.T * nat) := [::
 ((76027%num), 64);
 ((76023%num), 64);
 ((76932%num), 64);
 ((30773%num), 64);
 ((49028%num), 64);
 ((47823%num), 64);
 ((46612%num), 64);
 ((45407%num), 64);
 ((76025%num), 7);
 ((78886%num), 12);
 ((19671%num), 12);
 ((26367%num), 5);
 ((19145%num), 32);
 ((79007%num), 1);
 ((76585%num), 64);
 ((21510%num), 64);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((41486%num), 64);
 ((78909%num), 64)].
Definition sscratch_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_74672;
 lo_module_0_stmt_74669;
 lo_module_0_stmt_74670;
 lo_module_0_stmt_74671;
 lo_module_0_stmt_74673;
 lo_module_0_stmt_74674;
 lo_module_0_stmt_55778;
 lo_module_0_stmt_74679;
 lo_module_0_stmt_74676;
 lo_module_0_stmt_74677;
 lo_module_0_stmt_74678;
 lo_module_0_stmt_74680;
 lo_module_0_stmt_74681;
 lo_module_0_stmt_56988;
 lo_module_0_stmt_74686;
 lo_module_0_stmt_74683;
 lo_module_0_stmt_74684;
 lo_module_0_stmt_74685;
 lo_module_0_stmt_74687;
 lo_module_0_stmt_74688;
 lo_module_0_stmt_56996;
 lo_module_0_stmt_74693;
 lo_module_0_stmt_74690;
 lo_module_0_stmt_74691;
 lo_module_0_stmt_74692;
 lo_module_0_stmt_74694;
 lo_module_0_stmt_74695;
 lo_module_0_stmt_58207;
 lo_module_0_stmt_74700;
 lo_module_0_stmt_74697;
 lo_module_0_stmt_74698;
 lo_module_0_stmt_74699;
 lo_module_0_stmt_74701;
 lo_module_0_stmt_74702;
 lo_module_0_stmt_59417;
 lo_module_0_stmt_74661;
 lo_module_0_stmt_74658;
 lo_module_0_stmt_74659;
 lo_module_0_stmt_74660;
 lo_module_0_stmt_74663;
 lo_module_0_stmt_74664;
 lo_module_0_stmt_74662;
 lo_module_0_stmt_28752;
 lo_module_0_stmt_19683;
 lo_module_0_stmt_20002;
 lo_module_0_stmt_20003;
 lo_module_0_stmt_20001;
 lo_module_0_stmt_20004;
 lo_module_0_stmt_19942;
 lo_module_0_stmt_20000;
 lo_module_0_stmt_19999;
 lo_module_0_stmt_74668;
 lo_module_0_stmt_74675;
 lo_module_0_stmt_74682;
 lo_module_0_stmt_74689;
 lo_module_0_stmt_74696;
 lo_module_0_stmt_74656].
Definition sscratch_widths : seq (VarOrder.T * nat) := [::
 ((76555%num), 64);
 ((21044%num), 64);
 ((19671%num), 12);
 ((78886%num), 12);
 ((79007%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((31259%num), 64);
 ((30773%num), 64);
 ((78909%num), 64)].
Definition pmpcfg0_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_68036;
 lo_module_0_stmt_68033;
 lo_module_0_stmt_68034;
 lo_module_0_stmt_68035;
 lo_module_0_stmt_68037;
 lo_module_0_stmt_68038;
 lo_module_0_stmt_55778;
 lo_module_0_stmt_68043;
 lo_module_0_stmt_68040;
 lo_module_0_stmt_68041;
 lo_module_0_stmt_68042;
 lo_module_0_stmt_68044;
 lo_module_0_stmt_68045;
 lo_module_0_stmt_56988;
 lo_module_0_stmt_68050;
 lo_module_0_stmt_68047;
 lo_module_0_stmt_68048;
 lo_module_0_stmt_68049;
 lo_module_0_stmt_68051;
 lo_module_0_stmt_68052;
 lo_module_0_stmt_56996;
 lo_module_0_stmt_68057;
 lo_module_0_stmt_68054;
 lo_module_0_stmt_68055;
 lo_module_0_stmt_68056;
 lo_module_0_stmt_68058;
 lo_module_0_stmt_68059;
 lo_module_0_stmt_58207;
 lo_module_0_stmt_68064;
 lo_module_0_stmt_68061;
 lo_module_0_stmt_68062;
 lo_module_0_stmt_68063;
 lo_module_0_stmt_68065;
 lo_module_0_stmt_68066;
 lo_module_0_stmt_59417;
 lo_module_0_stmt_68025;
 lo_module_0_stmt_68022;
 lo_module_0_stmt_68023;
 lo_module_0_stmt_68024;
 lo_module_0_stmt_68027;
 lo_module_0_stmt_68028;
 lo_module_0_stmt_68026;
 lo_module_0_stmt_28752;
 lo_module_0_stmt_19751;
 lo_module_0_stmt_20244;
 lo_module_0_stmt_20245;
 lo_module_0_stmt_20243;
 lo_module_0_stmt_20246;
 lo_module_0_stmt_19942;
 lo_module_0_stmt_20242;
 lo_module_0_stmt_20241;
 lo_module_0_stmt_68032;
 lo_module_0_stmt_68039;
 lo_module_0_stmt_68046;
 lo_module_0_stmt_68053;
 lo_module_0_stmt_68060;
 lo_module_0_stmt_68020].
Definition pmpcfg0_widths : seq (VarOrder.T * nat) := [::
 ((76551%num), 64);
 ((21313%num), 64);
 ((19671%num), 12);
 ((78886%num), 12);
 ((79007%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((37383%num), 64);
 ((30773%num), 64);
 ((78909%num), 64)].
Definition pmpcfg1_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_68113;
 lo_module_0_stmt_68110;
 lo_module_0_stmt_68111;
 lo_module_0_stmt_68112;
 lo_module_0_stmt_68114;
 lo_module_0_stmt_68115;
 lo_module_0_stmt_55778;
 lo_module_0_stmt_68120;
 lo_module_0_stmt_68117;
 lo_module_0_stmt_68118;
 lo_module_0_stmt_68119;
 lo_module_0_stmt_68121;
 lo_module_0_stmt_68122;
 lo_module_0_stmt_56988;
 lo_module_0_stmt_68127;
 lo_module_0_stmt_68124;
 lo_module_0_stmt_68125;
 lo_module_0_stmt_68126;
 lo_module_0_stmt_68128;
 lo_module_0_stmt_68129;
 lo_module_0_stmt_56996;
 lo_module_0_stmt_68134;
 lo_module_0_stmt_68131;
 lo_module_0_stmt_68132;
 lo_module_0_stmt_68133;
 lo_module_0_stmt_68135;
 lo_module_0_stmt_68136;
 lo_module_0_stmt_58207;
 lo_module_0_stmt_68141;
 lo_module_0_stmt_68138;
 lo_module_0_stmt_68139;
 lo_module_0_stmt_68140;
 lo_module_0_stmt_68142;
 lo_module_0_stmt_68143;
 lo_module_0_stmt_59417;
 lo_module_0_stmt_68102;
 lo_module_0_stmt_68099;
 lo_module_0_stmt_68100;
 lo_module_0_stmt_68101;
 lo_module_0_stmt_68104;
 lo_module_0_stmt_68105;
 lo_module_0_stmt_68103;
 lo_module_0_stmt_28752;
 lo_module_0_stmt_19753;
 lo_module_0_stmt_20209;
 lo_module_0_stmt_20210;
 lo_module_0_stmt_20208;
 lo_module_0_stmt_20211;
 lo_module_0_stmt_19942;
 lo_module_0_stmt_20207;
 lo_module_0_stmt_20206;
 lo_module_0_stmt_68109;
 lo_module_0_stmt_68116;
 lo_module_0_stmt_68123;
 lo_module_0_stmt_68130;
 lo_module_0_stmt_68137;
 lo_module_0_stmt_68097].
Definition pmpcfg1_widths : seq (VarOrder.T * nat) := [::
 ((76549%num), 64);
 ((21310%num), 64);
 ((19671%num), 12);
 ((78886%num), 12);
 ((79007%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((37312%num), 64);
 ((30773%num), 64);
 ((78909%num), 64)].
End CSRPortSourceCones.
