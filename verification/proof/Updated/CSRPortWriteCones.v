From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import CSRZero.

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
 lo_module_0_stmt_22063;
 lo_module_0_stmt_22589;
 lo_module_0_stmt_23235;
 lo_module_0_stmt_93612;
 lo_module_0_stmt_94239;
 lo_module_0_stmt_92761;
 lo_module_0_stmt_93082;
 lo_module_0_stmt_92425;
 lo_module_0_stmt_63525;
 lo_module_0_stmt_63532;
 lo_module_0_stmt_63539;
 lo_module_0_stmt_63546;
 lo_module_0_stmt_63553;
 lo_module_0_stmt_63515;
 lo_module_0_stmt_91057;
 lo_module_0_stmt_55100;
 lo_module_0_stmt_63516;
 lo_module_0_stmt_63554;
 lo_module_0_stmt_63555;
 lo_module_0_stmt_63556;
 lo_module_0_stmt_63557;
 lo_module_0_stmt_63558;
 lo_module_0_stmt_63559;
 lo_module_0_stmt_63560;
 lo_module_0_stmt_63561;
 lo_module_0_stmt_63562;
 lo_module_0_stmt_63563;
 lo_module_0_stmt_63564;
 lo_module_0_stmt_63565;
 lo_module_0_stmt_63566;
 lo_module_0_stmt_63567;
 lo_module_0_stmt_63568;
 lo_module_0_stmt_63569;
 lo_module_0_stmt_63570;
 lo_module_0_stmt_63571;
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
 lo_module_0_stmt_88557;
 lo_module_0_stmt_90508;
 lo_module_0_stmt_91921;
 lo_module_0_stmt_89452;
 lo_module_0_stmt_89453;
 lo_module_0_stmt_89454;
 lo_module_0_stmt_92114;
 lo_module_0_stmt_89155;
 lo_module_0_stmt_20218;
 lo_module_0_stmt_20219].
Definition mscratch_widths : seq (VarOrder.T * nat) := [::
 ((9890%num), 64);
 ((9508%num), 64);
 ((8142%num), 64);
 ((8838%num), 64);
 ((76332%num), 64);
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
 ((79036%num), 64)].
Definition sscratch_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22476;
 lo_module_0_stmt_22803;
 lo_module_0_stmt_23449;
 lo_module_0_stmt_93826;
 lo_module_0_stmt_94453;
 lo_module_0_stmt_92975;
 lo_module_0_stmt_93296;
 lo_module_0_stmt_92639;
 lo_module_0_stmt_74674;
 lo_module_0_stmt_74681;
 lo_module_0_stmt_74688;
 lo_module_0_stmt_74695;
 lo_module_0_stmt_74702;
 lo_module_0_stmt_74664;
 lo_module_0_stmt_91271;
 lo_module_0_stmt_54792;
 lo_module_0_stmt_74665;
 lo_module_0_stmt_74703;
 lo_module_0_stmt_74704;
 lo_module_0_stmt_74705;
 lo_module_0_stmt_74706;
 lo_module_0_stmt_74707;
 lo_module_0_stmt_74708;
 lo_module_0_stmt_74709;
 lo_module_0_stmt_74710;
 lo_module_0_stmt_74711;
 lo_module_0_stmt_74712;
 lo_module_0_stmt_74713;
 lo_module_0_stmt_74714;
 lo_module_0_stmt_74715;
 lo_module_0_stmt_74716;
 lo_module_0_stmt_74717;
 lo_module_0_stmt_74718;
 lo_module_0_stmt_74719;
 lo_module_0_stmt_74720;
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
 lo_module_0_stmt_88771;
 lo_module_0_stmt_90722;
 lo_module_0_stmt_91993;
 lo_module_0_stmt_90094;
 lo_module_0_stmt_90095;
 lo_module_0_stmt_90096;
 lo_module_0_stmt_92328;
 lo_module_0_stmt_89369;
 lo_module_0_stmt_20004;
 lo_module_0_stmt_20005].
Definition sscratch_widths : seq (VarOrder.T * nat) := [::
 ((9676%num), 64);
 ((9080%num), 64);
 ((7714%num), 64);
 ((8624%num), 64);
 ((76118%num), 64);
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
 ((79201%num), 64)].
Definition pmpcfg0_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22076;
 lo_module_0_stmt_22598;
 lo_module_0_stmt_23244;
 lo_module_0_stmt_93621;
 lo_module_0_stmt_94248;
 lo_module_0_stmt_92770;
 lo_module_0_stmt_93091;
 lo_module_0_stmt_92434;
 lo_module_0_stmt_68038;
 lo_module_0_stmt_68045;
 lo_module_0_stmt_68052;
 lo_module_0_stmt_68059;
 lo_module_0_stmt_68066;
 lo_module_0_stmt_68028;
 lo_module_0_stmt_91066;
 lo_module_0_stmt_54971;
 lo_module_0_stmt_68029;
 lo_module_0_stmt_68067;
 lo_module_0_stmt_68068;
 lo_module_0_stmt_68069;
 lo_module_0_stmt_68070;
 lo_module_0_stmt_68071;
 lo_module_0_stmt_68072;
 lo_module_0_stmt_68073;
 lo_module_0_stmt_68074;
 lo_module_0_stmt_68075;
 lo_module_0_stmt_68076;
 lo_module_0_stmt_68077;
 lo_module_0_stmt_68078;
 lo_module_0_stmt_68079;
 lo_module_0_stmt_68080;
 lo_module_0_stmt_68081;
 lo_module_0_stmt_68082;
 lo_module_0_stmt_68083;
 lo_module_0_stmt_68084;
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
 lo_module_0_stmt_88566;
 lo_module_0_stmt_90517;
 lo_module_0_stmt_92001;
 lo_module_0_stmt_89479;
 lo_module_0_stmt_89480;
 lo_module_0_stmt_89481;
 lo_module_0_stmt_92123;
 lo_module_0_stmt_89164;
 lo_module_0_stmt_20246;
 lo_module_0_stmt_20247].
Definition pmpcfg0_widths : seq (VarOrder.T * nat) := [::
 ((9881%num), 64);
 ((9490%num), 64);
 ((8124%num), 64);
 ((8829%num), 64);
 ((76323%num), 64);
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
 ((79008%num), 64)].
Definition pmpcfg1_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22077;
 lo_module_0_stmt_22599;
 lo_module_0_stmt_23245;
 lo_module_0_stmt_93622;
 lo_module_0_stmt_94249;
 lo_module_0_stmt_92771;
 lo_module_0_stmt_93092;
 lo_module_0_stmt_92435;
 lo_module_0_stmt_68115;
 lo_module_0_stmt_68122;
 lo_module_0_stmt_68129;
 lo_module_0_stmt_68136;
 lo_module_0_stmt_68143;
 lo_module_0_stmt_68105;
 lo_module_0_stmt_91067;
 lo_module_0_stmt_54969;
 lo_module_0_stmt_68106;
 lo_module_0_stmt_68144;
 lo_module_0_stmt_68145;
 lo_module_0_stmt_68146;
 lo_module_0_stmt_68147;
 lo_module_0_stmt_68148;
 lo_module_0_stmt_68149;
 lo_module_0_stmt_68150;
 lo_module_0_stmt_68151;
 lo_module_0_stmt_68152;
 lo_module_0_stmt_68153;
 lo_module_0_stmt_68154;
 lo_module_0_stmt_68155;
 lo_module_0_stmt_68156;
 lo_module_0_stmt_68157;
 lo_module_0_stmt_68158;
 lo_module_0_stmt_68159;
 lo_module_0_stmt_68160;
 lo_module_0_stmt_68161;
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
 lo_module_0_stmt_88567;
 lo_module_0_stmt_90518;
 lo_module_0_stmt_92005;
 lo_module_0_stmt_89482;
 lo_module_0_stmt_89483;
 lo_module_0_stmt_89484;
 lo_module_0_stmt_92124;
 lo_module_0_stmt_89165;
 lo_module_0_stmt_20211;
 lo_module_0_stmt_20212].
Definition pmpcfg1_widths : seq (VarOrder.T * nat) := [::
 ((9880%num), 64);
 ((9488%num), 64);
 ((8122%num), 64);
 ((8828%num), 64);
 ((76322%num), 64);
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
 ((79043%num), 64)].
End CSRPortWriteCones.
