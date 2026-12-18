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
From Coq Require Import PeanoNat.
From NutFixed Require Import RFPortJointBits.
From NutFixed Require Import CSRPortPCBitsMux RFPortCSRFormat.
Module CSRPortPCBitsCond.
Import CSRRead RFJointBits CSRPortPCBitsMux.CSRPortPCBitsMux RFCSRFormat.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Lemma l75116:hit 75116%num (ext 31 31 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75118:hit 75118%num (ext 31 31 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75120:hit 75120%num (ext 31 31 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75122:hit 75122%num (ext 31 31 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75124:hit 75124%num (ext 31 31 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75125:hit 75125%num (ext 31 31 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75123:hit 75123%num (gate (ref 65014%num) (ref 75125%num) (num 1 (zeros 1))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75121:hit 75121%num (gate (ref 64988%num) (ref 75124%num) (ref 75123%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75119:hit 75119%num (gate (ref 64962%num) (ref 75122%num) (ref 75121%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75117:hit 75117%num (gate (ref 64936%num) (ref 75120%num) (ref 75119%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75115:hit 75115%num (gate (ref 64910%num) (ref 75118%num) (ref 75117%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75114:hit 75114%num (gate (ref 64884%num) (ref 75116%num) (ref 75115%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75113:hit 75113%num (gate (ref 11610%num) (ref 75114%num) (num 1 (zeros 1))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75023:hit 75023%num (ref 75113%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75096:hit 75096%num (ext 30 0 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l70569:hit 70569%num (ext 24 0 75096%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l73955:hit 73955%num (ext 19 0 70569%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l64907:hit 64907%num (ext 14 0 73955%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75076:hit 75076%num (ext 11 0 64907%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l64906:hit 64906%num (ext 7 0 75076%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75100:hit 75100%num (ext 7 7 64906%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75095:hit 75095%num (ext 30 0 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l70568:hit 70568%num (ext 24 0 75095%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l73954:hit 73954%num (ext 19 0 70568%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l64933:hit 64933%num (ext 14 0 73954%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75075:hit 75075%num (ext 11 0 64933%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l64932:hit 64932%num (ext 7 0 75075%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75102:hit 75102%num (ext 7 7 64932%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75094:hit 75094%num (ext 30 0 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l70567:hit 70567%num (ext 24 0 75094%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l73953:hit 73953%num (ext 19 0 70567%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l64959:hit 64959%num (ext 14 0 73953%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75074:hit 75074%num (ext 11 0 64959%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l64958:hit 64958%num (ext 7 0 75074%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75104:hit 75104%num (ext 7 7 64958%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75093:hit 75093%num (ext 30 0 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l70566:hit 70566%num (ext 24 0 75093%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l73952:hit 73952%num (ext 19 0 70566%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l64985:hit 64985%num (ext 14 0 73952%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75073:hit 75073%num (ext 11 0 64985%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l64984:hit 64984%num (ext 7 0 75073%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75106:hit 75106%num (ext 7 7 64984%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75092:hit 75092%num (ext 30 0 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l70565:hit 70565%num (ext 24 0 75092%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l73951:hit 73951%num (ext 19 0 70565%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l65011:hit 65011%num (ext 14 0 73951%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75072:hit 75072%num (ext 11 0 65011%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l65010:hit 65010%num (ext 7 0 75072%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75108:hit 75108%num (ext 7 7 65010%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75091:hit 75091%num (ext 30 0 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l70564:hit 70564%num (ext 24 0 75091%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l73950:hit 73950%num (ext 19 0 70564%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l65035:hit 65035%num (ext 14 0 73950%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75071:hit 75071%num (ext 11 0 65035%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l65034:hit 65034%num (ext 7 0 75071%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75110:hit 75110%num (ext 7 7 65034%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l74998:hit 74998%num (ext 30 0 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75006:hit 75006%num (ext 20 0 74998%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75111:hit 75111%num (ext 20 20 75006%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75109:hit 75109%num (gate (ref 65191%num) (ref 75111%num) (num 1 (zeros 1))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75107:hit 75107%num (gate (ref 65014%num) (ref 75110%num) (ref 75109%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75105:hit 75105%num (gate (ref 64988%num) (ref 75108%num) (ref 75107%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75103:hit 75103%num (gate (ref 64962%num) (ref 75106%num) (ref 75105%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75101:hit 75101%num (gate (ref 64936%num) (ref 75104%num) (ref 75103%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75099:hit 75099%num (gate (ref 64910%num) (ref 75102%num) (ref 75101%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75098:hit 75098%num (gate (ref 64884%num) (ref 75100%num) (ref 75099%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75097:hit 75097%num (gate (ref 11610%num) (ref 75098%num) (num 1 (zeros 1))).
Proof. vm_compute;reflexivity. Qed.
Lemma l74999:hit 74999%num (ref 75097%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75077:hit 75077%num (bin Bcat (ref 75023%num) (ref 74999%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75081:hit 75081%num (ext 30 25 75096%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75083:hit 75083%num (ext 30 25 75095%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75085:hit 75085%num (ext 30 25 75094%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75087:hit 75087%num (ext 30 25 75093%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75089:hit 75089%num (ext 30 25 75092%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75090:hit 75090%num (ext 30 25 75091%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75088:hit 75088%num (gate (ref 65014%num) (ref 75090%num) (num 6 (zeros 6))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75086:hit 75086%num (gate (ref 64988%num) (ref 75089%num) (ref 75088%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75084:hit 75084%num (gate (ref 64962%num) (ref 75087%num) (ref 75086%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75082:hit 75082%num (gate (ref 64936%num) (ref 75085%num) (ref 75084%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75080:hit 75080%num (gate (ref 64910%num) (ref 75083%num) (ref 75082%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75079:hit 75079%num (gate (ref 64884%num) (ref 75081%num) (ref 75080%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75078:hit 75078%num (gate (ref 11610%num) (ref 75079%num) (num 6 (zeros 6))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75021:hit 75021%num (ref 75078%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75057:hit 75057%num (bin Bcat (ref 75077%num) (ref 75021%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75061:hit 75061%num (ext 11 8 75076%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75063:hit 75063%num (ext 11 8 75075%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75065:hit 75065%num (ext 11 8 75074%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75067:hit 75067%num (ext 11 8 75073%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75069:hit 75069%num (ext 11 8 75072%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75070:hit 75070%num (ext 11 8 75071%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75068:hit 75068%num (gate (ref 65014%num) (ref 75070%num) (num 4 (zeros 4))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75066:hit 75066%num (gate (ref 64988%num) (ref 75069%num) (ref 75068%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75064:hit 75064%num (gate (ref 64962%num) (ref 75067%num) (ref 75066%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75062:hit 75062%num (gate (ref 64936%num) (ref 75065%num) (ref 75064%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75060:hit 75060%num (gate (ref 64910%num) (ref 75063%num) (ref 75062%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75059:hit 75059%num (gate (ref 64884%num) (ref 75061%num) (ref 75060%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75058:hit 75058%num (gate (ref 11610%num) (ref 75059%num) (num 4 (zeros 4))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75020:hit 75020%num (ref 75058%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75056:hit 75056%num (bin Bcat (ref 75020%num) (num 1 (zeros 1))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75052:hit 75052%num (bin Bcat (ref 75057%num) (ref 75056%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75055:hit 75055%num (ext 12 12 75052%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75054:hit 75054%num (ext 0 0 75055%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75053:hit 75053%num (gate (ref 75054%num) (num 51 (ones 51)) (num 51 (zeros 51))).
Proof. vm_compute;reflexivity. Qed.
Lemma l74954:hit 74954%num (bin Bcat (ref 75053%num) (ref 75052%num)).
Proof. vm_compute;reflexivity. Qed.
Definition term74954 (u:Store.t) (b:bits):bits:=(((zeros 1++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else zeros 4)))))) else zeros 4))++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64910%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64936%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64962%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64988%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 65014%num u) then (extract 30 25 (extract 30 0 b)) else zeros 6)))))) else zeros 6)++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65191%num u) then (extract 20 20 (extract 20 0 (extract 30 0 b))) else zeros 1))))))) else zeros 1)++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64910%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64936%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64962%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64988%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 65014%num u) then (extract 31 31 b) else zeros 1)))))) else zeros 1))))++(sign 51 (extract 0 0 (extract 12 12 ((zeros 1++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else zeros 4)))))) else zeros 4))++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64910%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64936%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64962%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64988%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 65014%num u) then (extract 30 25 (extract 30 0 b)) else zeros 6)))))) else zeros 6)++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65191%num u) then (extract 20 20 (extract 20 0 (extract 30 0 b))) else zeros 1))))))) else zeros 1)++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64910%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64936%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64962%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64988%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 65014%num u) then (extract 31 31 b) else zeros 1)))))) else zeros 1)))))))).
Lemma l75051:hit 75051%num (bin Bcat (ref 75023%num) (ref 74999%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75050:hit 75050%num (bin Bcat (ref 75051%num) (ref 75021%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75049:hit 75049%num (bin Bcat (ref 75020%num) (num 1 (zeros 1))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75045:hit 75045%num (bin Bcat (ref 75050%num) (ref 75049%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75048:hit 75048%num (ext 12 12 75045%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75047:hit 75047%num (ext 0 0 75048%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75046:hit 75046%num (gate (ref 75047%num) (num 51 (ones 51)) (num 51 (zeros 51))).
Proof. vm_compute;reflexivity. Qed.
Lemma l74956:hit 74956%num (bin Bcat (ref 75046%num) (ref 75045%num)).
Proof. vm_compute;reflexivity. Qed.
Definition term74956 (u:Store.t) (b:bits):bits:=(((zeros 1++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else zeros 4)))))) else zeros 4))++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64910%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64936%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64962%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64988%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 65014%num u) then (extract 30 25 (extract 30 0 b)) else zeros 6)))))) else zeros 6)++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65191%num u) then (extract 20 20 (extract 20 0 (extract 30 0 b))) else zeros 1))))))) else zeros 1)++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64910%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64936%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64962%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64988%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 65014%num u) then (extract 31 31 b) else zeros 1)))))) else zeros 1))))++(sign 51 (extract 0 0 (extract 12 12 ((zeros 1++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else zeros 4)))))) else zeros 4))++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64910%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64936%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64962%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64988%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 65014%num u) then (extract 30 25 (extract 30 0 b)) else zeros 6)))))) else zeros 6)++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65191%num u) then (extract 20 20 (extract 20 0 (extract 30 0 b))) else zeros 1))))))) else zeros 1)++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64910%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64936%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64962%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64988%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 65014%num u) then (extract 31 31 b) else zeros 1)))))) else zeros 1)))))))).
Lemma l75044:hit 75044%num (bin Bcat (ref 75023%num) (ref 74999%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75043:hit 75043%num (bin Bcat (ref 75044%num) (ref 75021%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75042:hit 75042%num (bin Bcat (ref 75020%num) (num 1 (zeros 1))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75038:hit 75038%num (bin Bcat (ref 75043%num) (ref 75042%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75041:hit 75041%num (ext 12 12 75038%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75040:hit 75040%num (ext 0 0 75041%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75039:hit 75039%num (gate (ref 75040%num) (num 51 (ones 51)) (num 51 (zeros 51))).
Proof. vm_compute;reflexivity. Qed.
Lemma l74958:hit 74958%num (bin Bcat (ref 75039%num) (ref 75038%num)).
Proof. vm_compute;reflexivity. Qed.
Definition term74958 (u:Store.t) (b:bits):bits:=(((zeros 1++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else zeros 4)))))) else zeros 4))++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64910%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64936%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64962%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64988%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 65014%num u) then (extract 30 25 (extract 30 0 b)) else zeros 6)))))) else zeros 6)++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65191%num u) then (extract 20 20 (extract 20 0 (extract 30 0 b))) else zeros 1))))))) else zeros 1)++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64910%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64936%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64962%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64988%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 65014%num u) then (extract 31 31 b) else zeros 1)))))) else zeros 1))))++(sign 51 (extract 0 0 (extract 12 12 ((zeros 1++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else zeros 4)))))) else zeros 4))++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64910%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64936%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64962%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64988%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 65014%num u) then (extract 30 25 (extract 30 0 b)) else zeros 6)))))) else zeros 6)++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65191%num u) then (extract 20 20 (extract 20 0 (extract 30 0 b))) else zeros 1))))))) else zeros 1)++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64910%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64936%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64962%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64988%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 65014%num u) then (extract 31 31 b) else zeros 1)))))) else zeros 1)))))))).
Lemma l75037:hit 75037%num (bin Bcat (ref 75023%num) (ref 74999%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75036:hit 75036%num (bin Bcat (ref 75037%num) (ref 75021%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75035:hit 75035%num (bin Bcat (ref 75020%num) (num 1 (zeros 1))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75031:hit 75031%num (bin Bcat (ref 75036%num) (ref 75035%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75034:hit 75034%num (ext 12 12 75031%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75033:hit 75033%num (ext 0 0 75034%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75032:hit 75032%num (gate (ref 75033%num) (num 51 (ones 51)) (num 51 (zeros 51))).
Proof. vm_compute;reflexivity. Qed.
Lemma l74960:hit 74960%num (bin Bcat (ref 75032%num) (ref 75031%num)).
Proof. vm_compute;reflexivity. Qed.
Definition term74960 (u:Store.t) (b:bits):bits:=(((zeros 1++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else zeros 4)))))) else zeros 4))++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64910%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64936%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64962%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64988%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 65014%num u) then (extract 30 25 (extract 30 0 b)) else zeros 6)))))) else zeros 6)++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65191%num u) then (extract 20 20 (extract 20 0 (extract 30 0 b))) else zeros 1))))))) else zeros 1)++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64910%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64936%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64962%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64988%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 65014%num u) then (extract 31 31 b) else zeros 1)))))) else zeros 1))))++(sign 51 (extract 0 0 (extract 12 12 ((zeros 1++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else zeros 4)))))) else zeros 4))++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64910%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64936%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64962%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64988%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 65014%num u) then (extract 30 25 (extract 30 0 b)) else zeros 6)))))) else zeros 6)++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65191%num u) then (extract 20 20 (extract 20 0 (extract 30 0 b))) else zeros 1))))))) else zeros 1)++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64910%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64936%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64962%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64988%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 65014%num u) then (extract 31 31 b) else zeros 1)))))) else zeros 1)))))))).
Lemma l75030:hit 75030%num (bin Bcat (ref 75023%num) (ref 74999%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75029:hit 75029%num (bin Bcat (ref 75030%num) (ref 75021%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75028:hit 75028%num (bin Bcat (ref 75020%num) (num 1 (zeros 1))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75024:hit 75024%num (bin Bcat (ref 75029%num) (ref 75028%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75027:hit 75027%num (ext 12 12 75024%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75026:hit 75026%num (ext 0 0 75027%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75025:hit 75025%num (gate (ref 75026%num) (num 51 (ones 51)) (num 51 (zeros 51))).
Proof. vm_compute;reflexivity. Qed.
Lemma l74962:hit 74962%num (bin Bcat (ref 75025%num) (ref 75024%num)).
Proof. vm_compute;reflexivity. Qed.
Definition term74962 (u:Store.t) (b:bits):bits:=(((zeros 1++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else zeros 4)))))) else zeros 4))++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64910%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64936%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64962%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64988%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 65014%num u) then (extract 30 25 (extract 30 0 b)) else zeros 6)))))) else zeros 6)++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65191%num u) then (extract 20 20 (extract 20 0 (extract 30 0 b))) else zeros 1))))))) else zeros 1)++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64910%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64936%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64962%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64988%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 65014%num u) then (extract 31 31 b) else zeros 1)))))) else zeros 1))))++(sign 51 (extract 0 0 (extract 12 12 ((zeros 1++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else zeros 4)))))) else zeros 4))++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64910%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64936%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64962%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64988%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 65014%num u) then (extract 30 25 (extract 30 0 b)) else zeros 6)))))) else zeros 6)++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65191%num u) then (extract 20 20 (extract 20 0 (extract 30 0 b))) else zeros 1))))))) else zeros 1)++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64910%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64936%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64962%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64988%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 65014%num u) then (extract 31 31 b) else zeros 1)))))) else zeros 1)))))))).
Lemma l75022:hit 75022%num (bin Bcat (ref 75023%num) (ref 74999%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75019:hit 75019%num (bin Bcat (ref 75022%num) (ref 75021%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75018:hit 75018%num (bin Bcat (ref 75020%num) (num 1 (zeros 1))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75014:hit 75014%num (bin Bcat (ref 75019%num) (ref 75018%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75017:hit 75017%num (ext 12 12 75014%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75016:hit 75016%num (ext 0 0 75017%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75015:hit 75015%num (gate (ref 75016%num) (num 51 (ones 51)) (num 51 (zeros 51))).
Proof. vm_compute;reflexivity. Qed.
Lemma l74964:hit 74964%num (bin Bcat (ref 75015%num) (ref 75014%num)).
Proof. vm_compute;reflexivity. Qed.
Definition term74964 (u:Store.t) (b:bits):bits:=(((zeros 1++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else zeros 4)))))) else zeros 4))++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64910%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64936%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64962%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64988%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 65014%num u) then (extract 30 25 (extract 30 0 b)) else zeros 6)))))) else zeros 6)++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65191%num u) then (extract 20 20 (extract 20 0 (extract 30 0 b))) else zeros 1))))))) else zeros 1)++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64910%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64936%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64962%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64988%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 65014%num u) then (extract 31 31 b) else zeros 1)))))) else zeros 1))))++(sign 51 (extract 0 0 (extract 12 12 ((zeros 1++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 11 8 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b)))))) else zeros 4)))))) else zeros 4))++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64910%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64936%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64962%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 64988%num u) then (extract 30 25 (extract 30 0 b)) else (if ~~is_zero (Store.acc 65014%num u) then (extract 30 25 (extract 30 0 b)) else zeros 6)))))) else zeros 6)++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65191%num u) then (extract 20 20 (extract 20 0 (extract 30 0 b))) else zeros 1))))))) else zeros 1)++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64910%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64936%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64962%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 64988%num u) then (extract 31 31 b) else (if ~~is_zero (Store.acc 65014%num u) then (extract 31 31 b) else zeros 1)))))) else zeros 1)))))))).
Local Opaque dictionary.
Theorem values {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let u:=C.current_values state in
 good te u 74954%num 64 (term74954 u (Store.acc 19145%num u)) /\
 good te u 74956%num 64 (term74956 u (Store.acc 19145%num u)) /\
 good te u 74958%num 64 (term74958 u (Store.acc 19145%num u)) /\
 good te u 74960%num 64 (term74960 u (Store.acc 19145%num u)) /\
 good te u 74962%num 64 (term74962 u (Store.acc 19145%num u)) /\
 good te u 74964%num 64 (term74964 u (Store.acc 19145%num u)).
Proof.
 move=> u.
 have v75116:=raw snap _ _ _ _ (l75116).
 have v75118:=raw snap _ _ _ _ (l75118).
 have v75120:=raw snap _ _ _ _ (l75120).
 have v75122:=raw snap _ _ _ _ (l75122).
 have v75124:=raw snap _ _ _ _ (l75124).
 have v75125:=raw snap _ _ _ _ (l75125).
 have v75123:=leaf_gate snap _ _ _ _ _ (l75123) v75125.
 have v75121:=both snap _ _ _ _ _ _ _ (l75121) v75124 v75123.
 have v75119:=both snap _ _ _ _ _ _ _ (l75119) v75122 v75121.
 have v75117:=both snap _ _ _ _ _ _ _ (l75117) v75120 v75119.
 have v75115:=both snap _ _ _ _ _ _ _ (l75115) v75118 v75117.
 have v75114:=both snap _ _ _ _ _ _ _ (l75114) v75116 v75115.
 have v75113:=leaf_gate snap _ _ _ _ _ (l75113) v75114.
 have v75023:=alias snap _ _ _ _ (l75023) v75113.
 have v75096:=raw snap _ _ _ _ (l75096).
 have v70569:=slice snap _ _ _ _ _ _ (l70569) v75096.
 have v73955:=slice snap _ _ _ _ _ _ (l73955) v70569.
 have v64907:=slice snap _ _ _ _ _ _ (l64907) v73955.
 have v75076:=slice snap _ _ _ _ _ _ (l75076) v64907.
 have v64906:=slice snap _ _ _ _ _ _ (l64906) v75076.
 have v75100:=slice snap _ _ _ _ _ _ (l75100) v64906.
 have v75095:=raw snap _ _ _ _ (l75095).
 have v70568:=slice snap _ _ _ _ _ _ (l70568) v75095.
 have v73954:=slice snap _ _ _ _ _ _ (l73954) v70568.
 have v64933:=slice snap _ _ _ _ _ _ (l64933) v73954.
 have v75075:=slice snap _ _ _ _ _ _ (l75075) v64933.
 have v64932:=slice snap _ _ _ _ _ _ (l64932) v75075.
 have v75102:=slice snap _ _ _ _ _ _ (l75102) v64932.
 have v75094:=raw snap _ _ _ _ (l75094).
 have v70567:=slice snap _ _ _ _ _ _ (l70567) v75094.
 have v73953:=slice snap _ _ _ _ _ _ (l73953) v70567.
 have v64959:=slice snap _ _ _ _ _ _ (l64959) v73953.
 have v75074:=slice snap _ _ _ _ _ _ (l75074) v64959.
 have v64958:=slice snap _ _ _ _ _ _ (l64958) v75074.
 have v75104:=slice snap _ _ _ _ _ _ (l75104) v64958.
 have v75093:=raw snap _ _ _ _ (l75093).
 have v70566:=slice snap _ _ _ _ _ _ (l70566) v75093.
 have v73952:=slice snap _ _ _ _ _ _ (l73952) v70566.
 have v64985:=slice snap _ _ _ _ _ _ (l64985) v73952.
 have v75073:=slice snap _ _ _ _ _ _ (l75073) v64985.
 have v64984:=slice snap _ _ _ _ _ _ (l64984) v75073.
 have v75106:=slice snap _ _ _ _ _ _ (l75106) v64984.
 have v75092:=raw snap _ _ _ _ (l75092).
 have v70565:=slice snap _ _ _ _ _ _ (l70565) v75092.
 have v73951:=slice snap _ _ _ _ _ _ (l73951) v70565.
 have v65011:=slice snap _ _ _ _ _ _ (l65011) v73951.
 have v75072:=slice snap _ _ _ _ _ _ (l75072) v65011.
 have v65010:=slice snap _ _ _ _ _ _ (l65010) v75072.
 have v75108:=slice snap _ _ _ _ _ _ (l75108) v65010.
 have v75091:=raw snap _ _ _ _ (l75091).
 have v70564:=slice snap _ _ _ _ _ _ (l70564) v75091.
 have v73950:=slice snap _ _ _ _ _ _ (l73950) v70564.
 have v65035:=slice snap _ _ _ _ _ _ (l65035) v73950.
 have v75071:=slice snap _ _ _ _ _ _ (l75071) v65035.
 have v65034:=slice snap _ _ _ _ _ _ (l65034) v75071.
 have v75110:=slice snap _ _ _ _ _ _ (l75110) v65034.
 have v74998:=raw snap _ _ _ _ (l74998).
 have v75006:=slice snap _ _ _ _ _ _ (l75006) v74998.
 have v75111:=slice snap _ _ _ _ _ _ (l75111) v75006.
 have v75109:=leaf_gate snap _ _ _ _ _ (l75109) v75111.
 have v75107:=both snap _ _ _ _ _ _ _ (l75107) v75110 v75109.
 have v75105:=both snap _ _ _ _ _ _ _ (l75105) v75108 v75107.
 have v75103:=both snap _ _ _ _ _ _ _ (l75103) v75106 v75105.
 have v75101:=both snap _ _ _ _ _ _ _ (l75101) v75104 v75103.
 have v75099:=both snap _ _ _ _ _ _ _ (l75099) v75102 v75101.
 have v75098:=both snap _ _ _ _ _ _ _ (l75098) v75100 v75099.
 have v75097:=leaf_gate snap _ _ _ _ _ (l75097) v75098.
 have v74999:=alias snap _ _ _ _ (l74999) v75097.
 have v75077:=cat2 snap _ _ _ _ _ _ _ (l75077) v75023 v74999.
 have v75081:=slice snap _ _ _ _ _ _ (l75081) v75096.
 have v75083:=slice snap _ _ _ _ _ _ (l75083) v75095.
 have v75085:=slice snap _ _ _ _ _ _ (l75085) v75094.
 have v75087:=slice snap _ _ _ _ _ _ (l75087) v75093.
 have v75089:=slice snap _ _ _ _ _ _ (l75089) v75092.
 have v75090:=slice snap _ _ _ _ _ _ (l75090) v75091.
 have v75088:=leaf_gate snap _ _ _ _ _ (l75088) v75090.
 have v75086:=both snap _ _ _ _ _ _ _ (l75086) v75089 v75088.
 have v75084:=both snap _ _ _ _ _ _ _ (l75084) v75087 v75086.
 have v75082:=both snap _ _ _ _ _ _ _ (l75082) v75085 v75084.
 have v75080:=both snap _ _ _ _ _ _ _ (l75080) v75083 v75082.
 have v75079:=both snap _ _ _ _ _ _ _ (l75079) v75081 v75080.
 have v75078:=leaf_gate snap _ _ _ _ _ (l75078) v75079.
 have v75021:=alias snap _ _ _ _ (l75021) v75078.
 have v75057:=cat2 snap _ _ _ _ _ _ _ (l75057) v75077 v75021.
 have v75061:=slice snap _ _ _ _ _ _ (l75061) v75076.
 have v75063:=slice snap _ _ _ _ _ _ (l75063) v75075.
 have v75065:=slice snap _ _ _ _ _ _ (l75065) v75074.
 have v75067:=slice snap _ _ _ _ _ _ (l75067) v75073.
 have v75069:=slice snap _ _ _ _ _ _ (l75069) v75072.
 have v75070:=slice snap _ _ _ _ _ _ (l75070) v75071.
 have v75068:=leaf_gate snap _ _ _ _ _ (l75068) v75070.
 have v75066:=both snap _ _ _ _ _ _ _ (l75066) v75069 v75068.
 have v75064:=both snap _ _ _ _ _ _ _ (l75064) v75067 v75066.
 have v75062:=both snap _ _ _ _ _ _ _ (l75062) v75065 v75064.
 have v75060:=both snap _ _ _ _ _ _ _ (l75060) v75063 v75062.
 have v75059:=both snap _ _ _ _ _ _ _ (l75059) v75061 v75060.
 have v75058:=leaf_gate snap _ _ _ _ _ (l75058) v75059.
 have v75020:=alias snap _ _ _ _ (l75020) v75058.
 have v75056:=shift snap _ _ _ _ _ (l75056) v75020.
 have v75052:=cat2 snap _ _ _ _ _ _ _ (l75052) v75057 v75056.
 have v75055:=slice snap _ _ _ _ _ _ (l75055) v75052.
 have v75054:=slice snap _ _ _ _ _ _ (l75054) v75055.
 have v75053:=extend snap _ _ _ _ _ (l75053) v75054.
 have v74954:=cat2 snap _ _ _ _ _ _ _ (l74954) v75053 v75052.
 have v75051:=cat2 snap _ _ _ _ _ _ _ (l75051) v75023 v74999.
 have v75050:=cat2 snap _ _ _ _ _ _ _ (l75050) v75051 v75021.
 have v75049:=shift snap _ _ _ _ _ (l75049) v75020.
 have v75045:=cat2 snap _ _ _ _ _ _ _ (l75045) v75050 v75049.
 have v75048:=slice snap _ _ _ _ _ _ (l75048) v75045.
 have v75047:=slice snap _ _ _ _ _ _ (l75047) v75048.
 have v75046:=extend snap _ _ _ _ _ (l75046) v75047.
 have v74956:=cat2 snap _ _ _ _ _ _ _ (l74956) v75046 v75045.
 have v75044:=cat2 snap _ _ _ _ _ _ _ (l75044) v75023 v74999.
 have v75043:=cat2 snap _ _ _ _ _ _ _ (l75043) v75044 v75021.
 have v75042:=shift snap _ _ _ _ _ (l75042) v75020.
 have v75038:=cat2 snap _ _ _ _ _ _ _ (l75038) v75043 v75042.
 have v75041:=slice snap _ _ _ _ _ _ (l75041) v75038.
 have v75040:=slice snap _ _ _ _ _ _ (l75040) v75041.
 have v75039:=extend snap _ _ _ _ _ (l75039) v75040.
 have v74958:=cat2 snap _ _ _ _ _ _ _ (l74958) v75039 v75038.
 have v75037:=cat2 snap _ _ _ _ _ _ _ (l75037) v75023 v74999.
 have v75036:=cat2 snap _ _ _ _ _ _ _ (l75036) v75037 v75021.
 have v75035:=shift snap _ _ _ _ _ (l75035) v75020.
 have v75031:=cat2 snap _ _ _ _ _ _ _ (l75031) v75036 v75035.
 have v75034:=slice snap _ _ _ _ _ _ (l75034) v75031.
 have v75033:=slice snap _ _ _ _ _ _ (l75033) v75034.
 have v75032:=extend snap _ _ _ _ _ (l75032) v75033.
 have v74960:=cat2 snap _ _ _ _ _ _ _ (l74960) v75032 v75031.
 have v75030:=cat2 snap _ _ _ _ _ _ _ (l75030) v75023 v74999.
 have v75029:=cat2 snap _ _ _ _ _ _ _ (l75029) v75030 v75021.
 have v75028:=shift snap _ _ _ _ _ (l75028) v75020.
 have v75024:=cat2 snap _ _ _ _ _ _ _ (l75024) v75029 v75028.
 have v75027:=slice snap _ _ _ _ _ _ (l75027) v75024.
 have v75026:=slice snap _ _ _ _ _ _ (l75026) v75027.
 have v75025:=extend snap _ _ _ _ _ (l75025) v75026.
 have v74962:=cat2 snap _ _ _ _ _ _ _ (l74962) v75025 v75024.
 have v75022:=cat2 snap _ _ _ _ _ _ _ (l75022) v75023 v74999.
 have v75019:=cat2 snap _ _ _ _ _ _ _ (l75019) v75022 v75021.
 have v75018:=shift snap _ _ _ _ _ (l75018) v75020.
 have v75014:=cat2 snap _ _ _ _ _ _ _ (l75014) v75019 v75018.
 have v75017:=slice snap _ _ _ _ _ _ (l75017) v75014.
 have v75016:=slice snap _ _ _ _ _ _ (l75016) v75017.
 have v75015:=extend snap _ _ _ _ _ (l75015) v75016.
 have v74964:=cat2 snap _ _ _ _ _ _ _ (l74964) v75015 v75014.
 split;first exact v74954.
 split;first exact v74956.
 split;first exact v74958.
 split;first exact v74960.
 split;first exact v74962.
 exact v74964.
Qed.
Print Assumptions values.
End CSRPortPCBitsCond.
