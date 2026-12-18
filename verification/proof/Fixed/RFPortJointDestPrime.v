From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From NutProof Require ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortJointBits RFPortJointDestBits.
From NutFixed Require Import RFPortJointDestTrace.
Module RFJointDestPrime.
Import CSRRead RFJointBits RFJointDestBits RFJointDestTrace.
Definition first:= [::
 Arm 75681%num 52061%num 75683%num (Cut 9 7 56607%num [::(9,52252%num);(15,19145%num)]);
 Arm 75682%num 52255%num 75685%num (Cut 9 7 56606%num [::(9,52444%num);(15,19145%num)]);
 Arm 75684%num 52573%num 75687%num (Cut 9 7 56605%num [::(9,52872%num);(12,52873%num);(15,19145%num)]);
 Arm 75686%num 52876%num 75689%num (Cut 9 7 56818%num [::(9,53282%num);(12,53283%num);(15,19145%num)]);
 Arm 75688%num 53980%num 75691%num (Cut 9 7 56604%num [::(9,54163%num);(15,19145%num)]);
 Arm 75690%num 54166%num 75693%num (Cut 9 7 56603%num [::(9,54348%num);(15,19145%num)]);
 Arm 75692%num 54351%num 75695%num (Cut 9 7 56602%num [::(9,54533%num);(15,19145%num)]);
 Arm 75694%num 54536%num 75697%num (Cut 9 7 56601%num [::(9,54716%num);(15,19145%num)]);
 Arm 75696%num 54947%num 75699%num (Cut 9 7 55094%num [::(9,55095%num);(12,55096%num);(15,19145%num)]);
 Arm 75698%num 55099%num 75701%num (Cut 9 7 55249%num [::(9,55250%num);(12,55251%num);(15,19145%num)]);
 Arm 75700%num 55254%num 75703%num (Cut 9 7 55402%num [::(9,55403%num);(12,55404%num);(15,19145%num)]);
 Arm 75702%num 56106%num 75705%num (Cut 9 7 56158%num [::(9,56159%num);(12,56160%num);(15,19145%num)]);
 Arm 75704%num 56163%num 75707%num (Cut 9 7 56214%num [::(9,56215%num);(12,56216%num);(15,19145%num)]);
 Arm 75706%num 56287%num 75709%num (Cut 9 7 56610%num [::(9,56611%num);(12,56612%num);(15,19145%num)]);
 Arm 75708%num 56615%num 75710%num (Cut 9 7 57039%num [::(9,57040%num);(12,57041%num);(15,19145%num)])].
Definition second:= [::
 Arm 56801%num 52061%num 56156%num Shared;
 Arm 56802%num 52255%num 56156%num Shared;
 Arm 56803%num 52876%num 56805%num (Cut 4 2 53280%num [::(4,53281%num);(6,56818%num);(9,53282%num);(12,53283%num);(15,19145%num)]);
 Arm 56804%num 53980%num 56156%num Shared;
 Arm 56806%num 54166%num 56156%num Shared;
 Arm 56807%num 54351%num 56156%num Shared;
 Arm 56808%num 54536%num 56156%num Shared;
 Arm 56809%num 54947%num 56156%num Shared;
 Arm 56810%num 55099%num 56156%num Shared;
 Arm 56811%num 55254%num 56156%num Shared;
 Arm 56812%num 55526%num 56814%num (Cut 4 2 55653%num [::(4,55654%num);(12,55655%num);(15,19145%num)]);
 Arm 56813%num 56106%num 56156%num Shared;
 Arm 56815%num 56163%num 56156%num Shared;
 Arm 56816%num 56615%num 56817%num (Cut 4 2 57037%num [::(4,57038%num);(6,57039%num);(9,57040%num);(12,57041%num);(15,19145%num)])].
Lemma skeleton :
 hit 75683%num (ext 9 7 56607%num) && check 3 75683%num first &&
 hit 75680%num (gate (ref 11610%num) (ref 75681%num) (num 3 (zeros 3))) &&
 hit 56156%num (ref 75680%num) && check 3 56156%num second &&
 hit 56800%num (gate (ref 11610%num) (ref 56801%num) (num 3 (zeros 3))) &&
 hit 52249%num (ref 56800%num).
Proof. vm_compute;reflexivity. Qed.
Definition value s:=output s 3 (output s 3 (zeros 3) first) second.
Lemma first_uses_only_cuts s dummy : output s 3 dummy first=output s 3 (zeros 3) first.
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Theorem actual {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 let s:=C.current_values state in
 is_zero (Store.acc 11610%num s)=false -> good te s 52249%num 3 (value s).
Proof.
 cbn zeta. move=> Live.
 have /andP[/andP[/andP[/andP[/andP[/andP[H First] G] A] Second] J] B]:=skeleton.
 have Seed:=raw snap _ _ _ _ H.
 have One:=calculate snap 3 75683%num _ first Seed First.
 rewrite first_uses_only_cuts in One.
 have M:=choose snap 3 75680%num 11610%num 75681%num None _ (zeros 3) G One Logic.eq_refl.
 have On:CSRRead.enabled (C.current_values state) 11610%num=true by rewrite /CSRRead.enabled Live.
 rewrite On in M.
 have Wire:=alias snap _ _ _ _ A M.
 have Two:=calculate snap 3 56156%num _ second Wire Second.
 have N:=choose snap 3 56800%num 11610%num 56801%num None _ (zeros 3) J Two Logic.eq_refl.
 rewrite On in N. exact (alias snap _ _ _ _ B N).
Qed.
Print Assumptions actual.
End RFJointDestPrime.
