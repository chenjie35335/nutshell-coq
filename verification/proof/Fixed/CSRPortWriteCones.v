From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.

From NutFixed Require Import CSRZero.

Module CSRPortWriteCones.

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
 lo_module_0_stmt_22069;
 lo_module_0_stmt_22595;
 lo_module_0_stmt_23241;
 lo_module_0_stmt_93630;
 lo_module_0_stmt_94257;
 lo_module_0_stmt_92779;
 lo_module_0_stmt_93100;
 lo_module_0_stmt_92443;
 lo_module_0_stmt_63543;
 lo_module_0_stmt_63550;
 lo_module_0_stmt_63557;
 lo_module_0_stmt_63564;
 lo_module_0_stmt_63571;
 lo_module_0_stmt_63533;
 lo_module_0_stmt_91075;
 lo_module_0_stmt_55118;
 lo_module_0_stmt_63534;
 lo_module_0_stmt_63572;
 lo_module_0_stmt_63573;
 lo_module_0_stmt_63574;
 lo_module_0_stmt_63575;
 lo_module_0_stmt_63576;
 lo_module_0_stmt_63577;
 lo_module_0_stmt_63578;
 lo_module_0_stmt_63579;
 lo_module_0_stmt_63580;
 lo_module_0_stmt_63581;
 lo_module_0_stmt_63582;
 lo_module_0_stmt_63583;
 lo_module_0_stmt_63584;
 lo_module_0_stmt_63585;
 lo_module_0_stmt_63586;
 lo_module_0_stmt_63587;
 lo_module_0_stmt_63588;
 lo_module_0_stmt_63589;
 lo_module_0_stmt_63590;
 lo_module_0_stmt_63591;
 lo_module_0_stmt_63592;
 lo_module_0_stmt_63593;
 lo_module_0_stmt_63594;
 lo_module_0_stmt_63595;
 lo_module_0_stmt_63596;
 lo_module_0_stmt_63597;
 lo_module_0_stmt_63598;
 lo_module_0_stmt_63599;
 lo_module_0_stmt_63600;
 lo_module_0_stmt_88575;
 lo_module_0_stmt_90526;
 lo_module_0_stmt_91939;
 lo_module_0_stmt_89470;
 lo_module_0_stmt_89471;
 lo_module_0_stmt_89472;
 lo_module_0_stmt_92132;
 lo_module_0_stmt_89173;
 lo_module_0_stmt_20224;
 lo_module_0_stmt_20225].
Definition mscratch_widths : seq (VarOrder.T * nat) := [::
 ((9890%num), 64);
 ((9508%num), 64);
 ((8142%num), 64);
 ((8838%num), 64);
 ((76344%num), 64);
 ((10542%num), 64);
 ((12573%num), 64);
 ((41428%num), 64);
 ((41434%num), 64);
 ((41439%num), 64);
 ((41445%num), 64);
 ((41451%num), 64);
 ((41482%num), 64);
 ((11506%num), 64);
 ((10380%num), 64);
 ((79048%num), 64)].
Definition sscratch_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22482;
 lo_module_0_stmt_22809;
 lo_module_0_stmt_23455;
 lo_module_0_stmt_93844;
 lo_module_0_stmt_94471;
 lo_module_0_stmt_92993;
 lo_module_0_stmt_93314;
 lo_module_0_stmt_92657;
 lo_module_0_stmt_74692;
 lo_module_0_stmt_74699;
 lo_module_0_stmt_74706;
 lo_module_0_stmt_74713;
 lo_module_0_stmt_74720;
 lo_module_0_stmt_74682;
 lo_module_0_stmt_91289;
 lo_module_0_stmt_54810;
 lo_module_0_stmt_74683;
 lo_module_0_stmt_74721;
 lo_module_0_stmt_74722;
 lo_module_0_stmt_74723;
 lo_module_0_stmt_74724;
 lo_module_0_stmt_74725;
 lo_module_0_stmt_74726;
 lo_module_0_stmt_74727;
 lo_module_0_stmt_74728;
 lo_module_0_stmt_74729;
 lo_module_0_stmt_74730;
 lo_module_0_stmt_74731;
 lo_module_0_stmt_74732;
 lo_module_0_stmt_74733;
 lo_module_0_stmt_74734;
 lo_module_0_stmt_74735;
 lo_module_0_stmt_74736;
 lo_module_0_stmt_74737;
 lo_module_0_stmt_74738;
 lo_module_0_stmt_74739;
 lo_module_0_stmt_74740;
 lo_module_0_stmt_74741;
 lo_module_0_stmt_74742;
 lo_module_0_stmt_74743;
 lo_module_0_stmt_74744;
 lo_module_0_stmt_74745;
 lo_module_0_stmt_74746;
 lo_module_0_stmt_74747;
 lo_module_0_stmt_74748;
 lo_module_0_stmt_74749;
 lo_module_0_stmt_88789;
 lo_module_0_stmt_90740;
 lo_module_0_stmt_92011;
 lo_module_0_stmt_90112;
 lo_module_0_stmt_90113;
 lo_module_0_stmt_90114;
 lo_module_0_stmt_92346;
 lo_module_0_stmt_89387;
 lo_module_0_stmt_20010;
 lo_module_0_stmt_20011].
Definition sscratch_widths : seq (VarOrder.T * nat) := [::
 ((9676%num), 64);
 ((9080%num), 64);
 ((7714%num), 64);
 ((8624%num), 64);
 ((76130%num), 64);
 ((10490%num), 64);
 ((12160%num), 64);
 ((31201%num), 64);
 ((31207%num), 64);
 ((31212%num), 64);
 ((31218%num), 64);
 ((31224%num), 64);
 ((31255%num), 64);
 ((11078%num), 64);
 ((10166%num), 64);
 ((79213%num), 64)].
Definition pmpcfg0_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22082;
 lo_module_0_stmt_22604;
 lo_module_0_stmt_23250;
 lo_module_0_stmt_93639;
 lo_module_0_stmt_94266;
 lo_module_0_stmt_92788;
 lo_module_0_stmt_93109;
 lo_module_0_stmt_92452;
 lo_module_0_stmt_68056;
 lo_module_0_stmt_68063;
 lo_module_0_stmt_68070;
 lo_module_0_stmt_68077;
 lo_module_0_stmt_68084;
 lo_module_0_stmt_68046;
 lo_module_0_stmt_91084;
 lo_module_0_stmt_54989;
 lo_module_0_stmt_68047;
 lo_module_0_stmt_68085;
 lo_module_0_stmt_68086;
 lo_module_0_stmt_68087;
 lo_module_0_stmt_68088;
 lo_module_0_stmt_68089;
 lo_module_0_stmt_68090;
 lo_module_0_stmt_68091;
 lo_module_0_stmt_68092;
 lo_module_0_stmt_68093;
 lo_module_0_stmt_68094;
 lo_module_0_stmt_68095;
 lo_module_0_stmt_68096;
 lo_module_0_stmt_68097;
 lo_module_0_stmt_68098;
 lo_module_0_stmt_68099;
 lo_module_0_stmt_68100;
 lo_module_0_stmt_68101;
 lo_module_0_stmt_68102;
 lo_module_0_stmt_68103;
 lo_module_0_stmt_68104;
 lo_module_0_stmt_68105;
 lo_module_0_stmt_68106;
 lo_module_0_stmt_68107;
 lo_module_0_stmt_68108;
 lo_module_0_stmt_68109;
 lo_module_0_stmt_68110;
 lo_module_0_stmt_68111;
 lo_module_0_stmt_68112;
 lo_module_0_stmt_68113;
 lo_module_0_stmt_88584;
 lo_module_0_stmt_90535;
 lo_module_0_stmt_92019;
 lo_module_0_stmt_89497;
 lo_module_0_stmt_89498;
 lo_module_0_stmt_89499;
 lo_module_0_stmt_92141;
 lo_module_0_stmt_89182;
 lo_module_0_stmt_20252;
 lo_module_0_stmt_20253].
Definition pmpcfg0_widths : seq (VarOrder.T * nat) := [::
 ((9881%num), 64);
 ((9490%num), 64);
 ((8124%num), 64);
 ((8829%num), 64);
 ((76335%num), 64);
 ((10484%num), 64);
 ((12560%num), 64);
 ((37325%num), 64);
 ((37331%num), 64);
 ((37336%num), 64);
 ((37342%num), 64);
 ((37348%num), 64);
 ((37379%num), 64);
 ((11488%num), 64);
 ((10371%num), 64);
 ((79020%num), 64)].
Definition pmpcfg1_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22083;
 lo_module_0_stmt_22605;
 lo_module_0_stmt_23251;
 lo_module_0_stmt_93640;
 lo_module_0_stmt_94267;
 lo_module_0_stmt_92789;
 lo_module_0_stmt_93110;
 lo_module_0_stmt_92453;
 lo_module_0_stmt_68133;
 lo_module_0_stmt_68140;
 lo_module_0_stmt_68147;
 lo_module_0_stmt_68154;
 lo_module_0_stmt_68161;
 lo_module_0_stmt_68123;
 lo_module_0_stmt_91085;
 lo_module_0_stmt_54987;
 lo_module_0_stmt_68124;
 lo_module_0_stmt_68162;
 lo_module_0_stmt_68163;
 lo_module_0_stmt_68164;
 lo_module_0_stmt_68165;
 lo_module_0_stmt_68166;
 lo_module_0_stmt_68167;
 lo_module_0_stmt_68168;
 lo_module_0_stmt_68169;
 lo_module_0_stmt_68170;
 lo_module_0_stmt_68171;
 lo_module_0_stmt_68172;
 lo_module_0_stmt_68173;
 lo_module_0_stmt_68174;
 lo_module_0_stmt_68175;
 lo_module_0_stmt_68176;
 lo_module_0_stmt_68177;
 lo_module_0_stmt_68178;
 lo_module_0_stmt_68179;
 lo_module_0_stmt_68180;
 lo_module_0_stmt_68181;
 lo_module_0_stmt_68182;
 lo_module_0_stmt_68183;
 lo_module_0_stmt_68184;
 lo_module_0_stmt_68185;
 lo_module_0_stmt_68186;
 lo_module_0_stmt_68187;
 lo_module_0_stmt_68188;
 lo_module_0_stmt_68189;
 lo_module_0_stmt_68190;
 lo_module_0_stmt_88585;
 lo_module_0_stmt_90536;
 lo_module_0_stmt_92023;
 lo_module_0_stmt_89500;
 lo_module_0_stmt_89501;
 lo_module_0_stmt_89502;
 lo_module_0_stmt_92142;
 lo_module_0_stmt_89183;
 lo_module_0_stmt_20217;
 lo_module_0_stmt_20218].
Definition pmpcfg1_widths : seq (VarOrder.T * nat) := [::
 ((9880%num), 64);
 ((9488%num), 64);
 ((8122%num), 64);
 ((8828%num), 64);
 ((76334%num), 64);
 ((10481%num), 64);
 ((12559%num), 64);
 ((37254%num), 64);
 ((37260%num), 64);
 ((37265%num), 64);
 ((37271%num), 64);
 ((37277%num), 64);
 ((37308%num), 64);
 ((11486%num), 64);
 ((10370%num), 64);
 ((79055%num), 64)].
End CSRPortWriteCones.
