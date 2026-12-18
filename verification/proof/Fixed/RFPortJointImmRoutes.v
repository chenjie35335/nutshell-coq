From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCRegisterCapture CSRTypePath.
Import PCRegisterCapture.PCRegisterCapture.
From Coq Require Import PeanoNat.
From NutFixed Require Import RFPortJointImmWidths ForwardNodes.
Module RFJointImmediate.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead.
Module X:=RFImmediateWidths.
Record arm:=Arm {port:id; test:id; payload:id; rest:id; width:nat}.
Definition guard_ok w a :=
 hit (port a) (gate (ref (test a)) (ref (payload a)) (ref (rest a))) &&
 (width a <= w) && ((payload a,width a) \in X.required) && ((rest a,w) \in X.required).
Fixpoint route w x rows :=
 match rows with
 | [::] => true
 | a::tail => (x == port a) && guard_ok w a && route w (rest a) tail
 end.
Fixpoint selected s rows :=
 match rows with
 | [::] => None
 | a::tail => if enabled s (test a) then Some (width a,payload a) else selected s tail
 end.
Definition wide := [::Arm 74840%num 19546%num 74842%num 74841%num 64;Arm 74841%num 19553%num 74844%num 74843%num 64;Arm 74843%num 21887%num 74846%num 74845%num 64;Arm 74845%num 24051%num 74848%num 74847%num 64;Arm 74847%num 26247%num 74850%num 74849%num 64;Arm 74849%num 28418%num 74852%num 74851%num 64;Arm 74851%num 30588%num 74854%num 74853%num 64;Arm 74853%num 45101%num 74856%num 74855%num 64;Arm 74855%num 45108%num 74858%num 74857%num 64;Arm 74857%num 45115%num 74860%num 74859%num 64;Arm 74859%num 45344%num 74862%num 74861%num 64;Arm 74861%num 52447%num 74864%num 74863%num 64;Arm 74863%num 52573%num 74866%num 74865%num 64;Arm 74865%num 52876%num 74868%num 74867%num 64;Arm 74867%num 53286%num 74870%num 74869%num 64;Arm 74869%num 53552%num 74872%num 74871%num 64;Arm 74871%num 54947%num 74874%num 74873%num 64;Arm 74873%num 55099%num 74876%num 74875%num 6;Arm 74875%num 55254%num 74878%num 74877%num 6;Arm 74877%num 55407%num 74880%num 74879%num 6;Arm 74879%num 55992%num 74882%num 74881%num 64;Arm 74881%num 56106%num 74884%num 74883%num 64;Arm 74883%num 56163%num 74886%num 74885%num 64;Arm 74885%num 56254%num 74888%num 74887%num 64;Arm 74887%num 56275%num 74890%num 74889%num 64;Arm 74889%num 56287%num 74892%num 74891%num 64;Arm 74891%num 56615%num 74894%num 74893%num 64;Arm 74893%num 57044%num 74896%num 74895%num 64;Arm 74895%num 57309%num 74898%num 74897%num 64;Arm 74897%num 58338%num 74900%num 74899%num 64;Arm 74899%num 58458%num 74902%num 74901%num 64;Arm 74901%num 58577%num 74904%num 74903%num 64;Arm 74903%num 58696%num 74906%num 74905%num 64;Arm 74905%num 58815%num 74908%num 74907%num 64;Arm 74907%num 59078%num 74910%num 74909%num 64;Arm 74909%num 59479%num 74912%num 74911%num 64;Arm 74911%num 59878%num 74914%num 74913%num 64;Arm 74913%num 59887%num 74916%num 74915%num 64;Arm 74915%num 59901%num 74918%num 74917%num 64;Arm 74917%num 61088%num 74920%num 74919%num 64;Arm 74919%num 61203%num 74922%num 74921%num 64;Arm 74921%num 61316%num 74924%num 74923%num 64;Arm 74923%num 61429%num 74926%num 74925%num 64;Arm 74925%num 61541%num 74928%num 74927%num 64;Arm 74927%num 61653%num 74930%num 74929%num 64;Arm 74929%num 61765%num 74932%num 74931%num 64;Arm 74931%num 61878%num 74934%num 74933%num 64;Arm 74933%num 61993%num 74936%num 74935%num 64;Arm 74935%num 62106%num 74938%num 74937%num 64;Arm 74937%num 62369%num 74940%num 74939%num 64;Arm 74939%num 62631%num 74942%num 74941%num 64;Arm 74941%num 62891%num 74944%num 74943%num 64;Arm 74943%num 63291%num 74946%num 74945%num 64;Arm 74945%num 63691%num 74948%num 74947%num 64;Arm 74947%num 64094%num 74950%num 74949%num 64;Arm 74949%num 64497%num 74952%num 74951%num 64;Arm 74951%num 64884%num 74954%num 74953%num 64;Arm 74953%num 64910%num 74956%num 74955%num 64;Arm 74955%num 64936%num 74958%num 74957%num 64;Arm 74957%num 64962%num 74960%num 74959%num 64;Arm 74959%num 64988%num 74962%num 74961%num 64;Arm 74961%num 65014%num 74964%num 74963%num 64;Arm 74963%num 65038%num 74966%num 74965%num 64;Arm 74965%num 65191%num 74968%num 74967%num 64;Arm 74967%num 65339%num 74970%num 74969%num 64].
Lemma wide_ok:route 64 74840%num wide.
Proof. vm_compute. reflexivity. Qed.
Definition narrow := [::Arm 75543%num 19546%num 75545%num 75544%num 12;Arm 75544%num 19553%num 75547%num 75546%num 12;Arm 75546%num 21887%num 75549%num 75548%num 12;Arm 75548%num 24051%num 75551%num 75550%num 12;Arm 75550%num 26247%num 75553%num 75552%num 12;Arm 75552%num 28418%num 75555%num 75554%num 12;Arm 75554%num 30588%num 75557%num 75556%num 12;Arm 75556%num 45101%num 75559%num 75558%num 12;Arm 75558%num 45108%num 75561%num 75560%num 12;Arm 75560%num 45115%num 75563%num 75562%num 12;Arm 75562%num 45344%num 75565%num 75564%num 12;Arm 75564%num 58338%num 75567%num 75566%num 12;Arm 75566%num 58458%num 75569%num 75568%num 12;Arm 75568%num 58577%num 75571%num 75570%num 12;Arm 75570%num 58696%num 75573%num 75572%num 12;Arm 75572%num 59078%num 75575%num 75574%num 12;Arm 75574%num 59479%num 75577%num 75576%num 12;Arm 75576%num 59878%num 75579%num 75578%num 12;Arm 75578%num 59887%num 75581%num 75580%num 12;Arm 75580%num 59901%num 75583%num 75582%num 12;Arm 75582%num 61088%num 75585%num 75584%num 12;Arm 75584%num 61203%num 75587%num 75586%num 12;Arm 75586%num 61316%num 75589%num 75588%num 12;Arm 75588%num 61429%num 75591%num 75590%num 12;Arm 75590%num 61541%num 75593%num 75592%num 12;Arm 75592%num 61653%num 75595%num 75594%num 12;Arm 75594%num 61765%num 75597%num 75596%num 12;Arm 75596%num 61878%num 75599%num 75598%num 12;Arm 75598%num 61993%num 75601%num 75600%num 12;Arm 75600%num 62891%num 75603%num 75602%num 12;Arm 75602%num 63291%num 75605%num 75604%num 12;Arm 75604%num 63691%num 75607%num 75606%num 12;Arm 75606%num 64094%num 75609%num 75608%num 12;Arm 75608%num 64497%num 75611%num 75610%num 12].
Lemma narrow_ok:route 12 75543%num narrow.
Proof. vm_compute. reflexivity. Qed.

Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table X.required.
Section Step.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma branch_value w a : guard_ok w a ->
 low w (Store.acc (port a) s) =
 low w (if enabled s (test a) then zext (w-width a) (Store.acc (payload a) s) else Store.acc (rest a) s).
Proof.
 move/andP=> [/andP [/andP [H Bound] X1] X2].
 have A:=X.widths snap _ _ X1. have B:=X.widths snap _ _ X2.
 have [_ V]:=read snap _ _ H Logic.eq_refl.
 rewrite /gate /ref T.value_mux !T.value_ref in V.
 cbn [E.type_of_fexpr] in V. rewrite A B in V.
 change (Store.acc (port a) s = C.fit (Fuint (maxn (width a) w))
   (if enabled s (test a) then zext (Nat.max (width a) w-width a) (Store.acc (payload a) s)
    else zext (Nat.max (width a) w-w) (Store.acc (rest a) s))) in V.
 have E:Nat.max (width a) w=w by apply Nat.max_r;exact (elimT leP Bound).
 rewrite (maxn_idPr Bound) E subnn zext0 in V.
 by rewrite V T.fit_uint_low low_low.
Qed.
Lemma follow w x rows y: route w x rows -> selected s rows=Some (w,y) ->
 low w (Store.acc x s)=low w (Store.acc y s).
Proof.
 elim:rows x=> [|a tail IH] x;first by move=> _.
 cbn [route selected]. move/andP=> [/andP [/eqP -> Check] Rest].
 rewrite (branch_value _ _ Check).
 case:(enabled s (test a));last exact (IH _ Rest).
 move=> E. injection E as X Y. by rewrite X Y subnn zext0.
Qed.
Lemma top w x y z rows v :
 hit x (ref y) -> hit y (gate (ref 11610%num) (ref z) (num w (zeros w))) ->
 (y,w) \in X.required -> (z,w) \in X.required ->
 route w z rows -> enabled s 11610%num=true -> selected s rows=Some (w,v) ->
 Store.acc x s=low w (Store.acc v s).
Proof.
 move=> L M B D A Live Sel.
 have [_ V]:=read snap _ _ L Logic.eq_refl.
 have [_ U]:=read snap _ _ M Logic.eq_refl.
 rewrite /gate /ref /num T.value_mux !T.value_ref in U.
 rewrite /ref T.value_ref in V.
 cbn [E.type_of_fexpr] in V,U.
 rewrite (X.widths snap _ _ B) in V.
 rewrite (X.widths snap _ _ D) in U. unfold enabled in Live. rewrite Live in U.
 change (Store.acc y s = C.fit (Fuint (maxn w w)) (zext (Nat.max w w-w) (Store.acc z s))) in U.
 rewrite maxnn Nat.max_id subnn zext0 in U.
 rewrite V U !T.fit_uint_low low_low //; exact (follow _ _ _ _ A Sel).
Qed.
End Step.
Lemma link1:hit 75010%num (ref 75542%num) && hit 75542%num (gate (ref 11610%num) (ref 75543%num) (num 12 (zeros 12))).
Proof. vm_compute. reflexivity. Qed.
Lemma link2:hit 52564%num (ref 74839%num) && hit 74839%num (gate (ref 11610%num) (ref 74840%num) (num 64 (zeros 64))).
Proof. vm_compute. reflexivity. Qed.
Print Assumptions follow.
Print Assumptions top.
End RFJointImmediate.
