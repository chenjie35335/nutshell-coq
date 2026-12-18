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
Module CSRPortPCBitsJal.
Import CSRRead RFJointBits CSRPortPCBitsMux.CSRPortPCBitsMux RFCSRFormat.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Lemma l75009:hit 75009%num (ext 31 31 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75008:hit 75008%num (gate (ref 65191%num) (ref 75009%num) (num 1 (zeros 1))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75007:hit 75007%num (gate (ref 11610%num) (ref 75008%num) (num 1 (zeros 1))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75002:hit 75002%num (ref 75007%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l74998:hit 74998%num (ext 30 0 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75006:hit 75006%num (ext 20 0 74998%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l65661:hit 65661%num (ext 19 0 75006%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75005:hit 75005%num (ext 19 12 65661%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75004:hit 75004%num (gate (ref 65191%num) (ref 75005%num) (num 8 (zeros 8))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75003:hit 75003%num (gate (ref 11610%num) (ref 75004%num) (num 8 (zeros 8))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75001:hit 75001%num (ref 75003%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75000:hit 75000%num (bin Bcat (ref 75002%num) (ref 75001%num)).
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
Lemma l74993:hit 74993%num (bin Bcat (ref 75000%num) (ref 74999%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l74997:hit 74997%num (ext 30 21 74998%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l74996:hit 74996%num (gate (ref 65191%num) (ref 74997%num) (num 10 (zeros 10))).
Proof. vm_compute;reflexivity. Qed.
Lemma l74995:hit 74995%num (gate (ref 11610%num) (ref 74996%num) (num 10 (zeros 10))).
Proof. vm_compute;reflexivity. Qed.
Lemma l74994:hit 74994%num (ref 74995%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l74992:hit 74992%num (bin Bcat (ref 74994%num) (num 1 (zeros 1))).
Proof. vm_compute;reflexivity. Qed.
Lemma l74988:hit 74988%num (bin Bcat (ref 74993%num) (ref 74992%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l74991:hit 74991%num (ext 20 20 74988%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l74990:hit 74990%num (ext 0 0 74991%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l74989:hit 74989%num (gate (ref 74990%num) (num 43 (ones 43)) (num 43 (zeros 43))).
Proof. vm_compute;reflexivity. Qed.
Lemma l74968:hit 74968%num (bin Bcat (ref 74989%num) (ref 74988%num)).
Proof. vm_compute;reflexivity. Qed.
Definition term74968 (u:Store.t) (b:bits):bits:=(((zeros 1++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 65191%num u) then (extract 30 21 (extract 30 0 b)) else zeros 10) else zeros 10))++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65191%num u) then (extract 20 20 (extract 20 0 (extract 30 0 b))) else zeros 1))))))) else zeros 1)++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 65191%num u) then (extract 19 12 (extract 19 0 (extract 20 0 (extract 30 0 b)))) else zeros 8) else zeros 8)++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 65191%num u) then (extract 31 31 b) else zeros 1) else zeros 1))))++(sign 43 (extract 0 0 (extract 20 20 ((zeros 1++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 65191%num u) then (extract 30 21 (extract 30 0 b)) else zeros 10) else zeros 10))++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 64884%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64910%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64936%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64962%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 64988%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65014%num u) then (extract 7 7 (extract 7 0 (extract 11 0 (extract 14 0 (extract 19 0 (extract 24 0 (extract 30 0 b))))))) else (if ~~is_zero (Store.acc 65191%num u) then (extract 20 20 (extract 20 0 (extract 30 0 b))) else zeros 1))))))) else zeros 1)++((if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 65191%num u) then (extract 19 12 (extract 19 0 (extract 20 0 (extract 30 0 b)))) else zeros 8) else zeros 8)++(if ~~is_zero (Store.acc 11610%num u) then (if ~~is_zero (Store.acc 65191%num u) then (extract 31 31 b) else zeros 1) else zeros 1)))))))).
Local Opaque dictionary.
Theorem values {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let u:=C.current_values state in
 good te u 74968%num 64 (term74968 u (Store.acc 19145%num u)).
Proof.
 move=> u.
 have v75009:=raw snap _ _ _ _ (l75009).
 have v75008:=leaf_gate snap _ _ _ _ _ (l75008) v75009.
 have v75007:=leaf_gate snap _ _ _ _ _ (l75007) v75008.
 have v75002:=alias snap _ _ _ _ (l75002) v75007.
 have v74998:=raw snap _ _ _ _ (l74998).
 have v75006:=slice snap _ _ _ _ _ _ (l75006) v74998.
 have v65661:=slice snap _ _ _ _ _ _ (l65661) v75006.
 have v75005:=slice snap _ _ _ _ _ _ (l75005) v65661.
 have v75004:=leaf_gate snap _ _ _ _ _ (l75004) v75005.
 have v75003:=leaf_gate snap _ _ _ _ _ (l75003) v75004.
 have v75001:=alias snap _ _ _ _ (l75001) v75003.
 have v75000:=cat2 snap _ _ _ _ _ _ _ (l75000) v75002 v75001.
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
 have v74993:=cat2 snap _ _ _ _ _ _ _ (l74993) v75000 v74999.
 have v74997:=slice snap _ _ _ _ _ _ (l74997) v74998.
 have v74996:=leaf_gate snap _ _ _ _ _ (l74996) v74997.
 have v74995:=leaf_gate snap _ _ _ _ _ (l74995) v74996.
 have v74994:=alias snap _ _ _ _ (l74994) v74995.
 have v74992:=shift snap _ _ _ _ _ (l74992) v74994.
 have v74988:=cat2 snap _ _ _ _ _ _ _ (l74988) v74993 v74992.
 have v74991:=slice snap _ _ _ _ _ _ (l74991) v74988.
 have v74990:=slice snap _ _ _ _ _ _ (l74990) v74991.
 have v74989:=extend snap _ _ _ _ _ (l74989) v74990.
 have v74968:=cat2 snap _ _ _ _ _ _ _ (l74968) v74989 v74988.
 exact v74968.
Qed.
Print Assumptions values.
End CSRPortPCBitsJal.
