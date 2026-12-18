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
From NutFixed Require Import RFPortJointDestFull RFPortJointDestinationPick RFPortJointSignature RFPortJointRightSignatureFlags.
Module RFJointRS2Mux.
Import CSRRead RFJointBits RFJointDestBits RFJointDestTrace RFJointDestinationPick.
Import RFJointRightSignatureFlags.
Definition arm_table:=all (fun a=>permits (flag a)).
Section Run.
Variables (s:Store.t) (k:VarOrder.T).
Hypothesis On:forall x,permits x -> CSRRead.enabled s x=(x==k).
Lemma route w reuse xs:arm_table xs ->
 output s w (slice s w reuse) xs=slice s w (pick k reuse xs).
Proof.
 elim:xs=>[|a rest IH];first reflexivity.
 move/andP=>[X R]. cbn [output pick]. rewrite (On _ X).
 case:(flag a==k);last exact (IH R).
 unfold field_value. by destruct (leaf a).
Qed.
End Run.
Definition first:= [::
 Arm 70474%num 50429%num 70476%num (Cut 24 20 70606%num [::(24,19145%num)]);
 Arm 70475%num 50556%num 70478%num (Cut 24 20 70605%num [::(24,19145%num)]);
 Arm 70477%num 50690%num 70480%num (Cut 24 20 70604%num [::(24,19145%num)]);
 Arm 70479%num 50816%num 70482%num (Cut 24 20 70603%num [::(24,19145%num)]);
 Arm 70481%num 50951%num 70484%num (Cut 24 20 70602%num [::(24,19145%num)]);
 Arm 70483%num 51075%num 70486%num (Cut 24 20 70601%num [::(24,19145%num)]);
 Arm 70485%num 51196%num 70488%num (Cut 24 20 70600%num [::(24,19145%num)]);
 Arm 70487%num 51328%num 70490%num (Cut 24 20 70599%num [::(24,19145%num)]);
 Arm 70489%num 51449%num 70492%num (Cut 24 20 70598%num [::(24,19145%num)]);
 Arm 70491%num 51581%num 70494%num (Cut 24 20 70597%num [::(24,19145%num)]);
 Arm 70493%num 51699%num 70496%num (Cut 24 20 70596%num [::(24,19145%num)]);
 Arm 70495%num 51822%num 70498%num (Cut 24 20 70595%num [::(24,19145%num)]);
 Arm 70497%num 51943%num 70500%num (Cut 24 20 70594%num [::(24,19145%num)]);
 Arm 70499%num 53286%num 70502%num (Cut 6 2 53547%num [::(6,53548%num);(12,53549%num);(15,19145%num)]);
 Arm 70501%num 53958%num 70504%num (Cut 6 2 53963%num [::(6,70593%num);(11,53964%num);(15,19145%num)]);
 Arm 70503%num 54719%num 70506%num (Cut 6 2 54831%num [::(6,70592%num);(11,54832%num);(15,19145%num)]);
 Arm 70505%num 54835%num 70508%num (Cut 6 2 54943%num [::(6,70591%num);(11,54944%num);(15,19145%num)]);
 Arm 70507%num 56219%num 70510%num (Cut 6 2 56237%num [::(6,70590%num);(11,56238%num);(15,19145%num)]);
 Arm 70509%num 56241%num 70512%num (Cut 6 2 56250%num [::(6,70589%num);(11,56251%num);(15,19145%num)]);
 Arm 70511%num 57044%num 70514%num (Cut 6 2 57304%num [::(6,57305%num);(12,57306%num);(15,19145%num)]);
 Arm 70513%num 57715%num 70516%num (Cut 24 20 70588%num [::(24,19145%num)]);
 Arm 70515%num 57840%num 70518%num (Cut 24 20 70587%num [::(24,19145%num)]);
 Arm 70517%num 57964%num 70520%num (Cut 24 20 70586%num [::(24,19145%num)]);
 Arm 70519%num 58088%num 70522%num (Cut 24 20 70585%num [::(24,19145%num)]);
 Arm 70521%num 58213%num 70524%num (Cut 24 20 70584%num [::(24,19145%num)]);
 Arm 70523%num 58815%num 70526%num (Cut 24 20 70583%num [::(24,19145%num)]);
 Arm 70525%num 59908%num 70528%num (Cut 24 20 70582%num [::(24,19145%num)]);
 Arm 70527%num 60025%num 70530%num (Cut 24 20 70581%num [::(24,19145%num)]);
 Arm 70529%num 60142%num 70532%num (Cut 24 20 70580%num [::(24,19145%num)]);
 Arm 70531%num 60262%num 70534%num (Cut 24 20 70579%num [::(24,19145%num)]);
 Arm 70533%num 60380%num 70536%num (Cut 24 20 70578%num [::(24,19145%num)]);
 Arm 70535%num 60497%num 70538%num (Cut 24 20 70577%num [::(24,19145%num)]);
 Arm 70537%num 60615%num 70540%num (Cut 24 20 70576%num [::(24,19145%num)]);
 Arm 70539%num 60735%num 70542%num (Cut 24 20 70575%num [::(24,19145%num)]);
 Arm 70541%num 60853%num 70544%num (Cut 24 20 70574%num [::(24,19145%num)]);
 Arm 70543%num 60971%num 70546%num (Cut 24 20 70573%num [::(24,19145%num)]);
 Arm 70545%num 62106%num 70548%num (Cut 24 20 70572%num [::(24,19145%num)]);
 Arm 70547%num 62369%num 70550%num (Cut 24 20 70571%num [::(24,19145%num)]);
 Arm 70549%num 62631%num 70552%num (Cut 24 20 70570%num [::(24,19145%num)]);
 Arm 70551%num 64884%num 70554%num (Cut 24 20 70569%num [::(24,75096%num);(30,19145%num)]);
 Arm 70553%num 64910%num 70556%num (Cut 24 20 70568%num [::(24,75095%num);(30,19145%num)]);
 Arm 70555%num 64936%num 70558%num (Cut 24 20 70567%num [::(24,75094%num);(30,19145%num)]);
 Arm 70557%num 64962%num 70560%num (Cut 24 20 70566%num [::(24,75093%num);(30,19145%num)]);
 Arm 70559%num 64988%num 70562%num (Cut 24 20 70565%num [::(24,75092%num);(30,19145%num)]);
 Arm 70561%num 65014%num 70563%num (Cut 24 20 70564%num [::(24,75091%num);(30,19145%num)])].
Lemma skeleton : check 5 70476%num first &&
 hit 70473%num (gate (ref 11610%num) (ref 70474%num) (num 5 (zeros 5))) &&
 hit 50496%num (ref 70473%num) && arm_table first.
Proof. vm_compute; reflexivity. Qed.
Lemma dummy : hit 70476%num (ext 24 20 70606%num).
Proof. vm_compute;reflexivity. Qed.
Lemma cuts: forall s dummy, output s 5 dummy first=output s 5 (zeros 5) first.
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary first.
Theorem actual {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 let s:=C.current_values state in
 is_zero (Store.acc 11610%num s)=false -> Store.acc 50496%num s=output s 5 (zeros 5) first.
Proof.
 cbn zeta. move=> Live.
 have /andP[/andP[/andP[First G] A] _]:=skeleton.
 have Dummy:good te (C.current_values state) 70476%num 5 (extract 24 20 (Store.acc 70606%num (C.current_values state))).
 { exact (raw snap 70476%num 70606%num 24 20 dummy). }
 have One:=calculate snap 5 70476%num _ first Dummy First.
 rewrite cuts in One.
 have M:=choose snap 5 70473%num 11610%num 70474%num None _ (zeros 5) G One Logic.eq_refl.
 have On:CSRRead.enabled (C.current_values state) 11610%num=true by rewrite /CSRRead.enabled Live.
 rewrite On in M.
 have Wire:=alias snap _ _ _ _ A M.
 exact (proj1 (proj2 Wire)).
Qed.
Theorem register {choices phase states state te} (snap:S.snapshot choices phase states state te) k :
 let s:=C.current_values state in
 is_zero (Store.acc 11610%num s)=false ->
 List.In k RFJointSignature.columns ->
 is_zero (Store.acc (RFJointSignature.gate k) s)=false ->
 Store.acc 50496%num s=slice s 5 (pick (RFJointSignature.gate k) None first).
Proof.
 move=> s Live K X. rewrite (actual snap Live).
 have /andP [_ A]:=skeleton.
 have Rule:forall x,permits x -> ForwardNodes.CSRRead.enabled s x=(x==RFJointSignature.gate k).
 { move=> x H. exact (RFJointRightSignatureFlags.selected snap k x K X H). }
 exact (route s _ Rule 5 None first A).
Qed.
Print Assumptions register.
End RFJointRS2Mux.
