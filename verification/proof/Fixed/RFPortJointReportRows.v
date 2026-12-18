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

From NutFixed Require Import RFPortJointReportBit.
Module RFJointReportRows.
Import CSRRead RFJointReportBit.
Record row:=Row { decode:id; permit:id; alignment:id; vm:id; translated:id; bad:id; branch:id; route0:id; extra:id;
                         trip:id; mhead:id; mbranch:id; phead:id; pbranch:id; pchild:id }.
Definition rows:=[:: 
 Row 52876%num 52989%num 53278%num 53078%num 53095%num 53079%num 53080%num 53062%num 53061%num 53279%num 70652%num 70654%num 72339%num 72341%num 72342%num;
 Row 53552%num 53664%num 53951%num 53751%num 53768%num 53752%num 53753%num 53736%num 53735%num 53952%num 70653%num 70656%num 72340%num 72344%num 72345%num;
 Row 56615%num 56726%num 57035%num 56835%num 56852%num 56836%num 56837%num 56820%num 56819%num 57036%num 70655%num 70658%num 72343%num 72347%num 72348%num;
 Row 57309%num 57418%num 57707%num 57507%num 57524%num 57508%num 57509%num 57492%num 57491%num 57708%num 70657%num 70660%num 72346%num 72350%num 72351%num;
 Row 59078%num 59186%num 59473%num 59273%num 59290%num 59274%num 59275%num 59258%num 59257%num 59474%num 70659%num 70662%num 72349%num 72353%num 72354%num;
 Row 59479%num 59587%num 59873%num 59673%num 59690%num 59674%num 59675%num 59658%num 59657%num 59874%num 70661%num 70664%num 72352%num 72356%num 72357%num;
 Row 62891%num 62999%num 63285%num 63085%num 63102%num 63086%num 63087%num 63070%num 63069%num 63286%num 70663%num 70666%num 72355%num 72359%num 72360%num;
 Row 63291%num 63399%num 63685%num 63485%num 63502%num 63486%num 63487%num 63470%num 63469%num 63686%num 70665%num 70668%num 72358%num 72362%num 72363%num;
 Row 63691%num 63799%num 64088%num 63888%num 63905%num 63889%num 63890%num 63873%num 63872%num 64089%num 70667%num 70670%num 72361%num 72365%num 72366%num;
 Row 64094%num 64202%num 64491%num 64291%num 64308%num 64292%num 64293%num 64276%num 64275%num 64492%num 70669%num 70672%num 72364%num 72368%num 72369%num;
 Row 64497%num 64589%num 64878%num 64678%num 64695%num 64679%num 64680%num 64663%num 64662%num 64879%num 70671%num 70673%num 72367%num 72370%num 72371%num].
Definition mtop rs:=if rs is a::_ then mhead a else 70651%num.
Definition ptop rs:=if rs is a::_ then phead a else 72338%num.
Definition group a m p:=
 hit (trip a) (neg (alignment a)) && hit (bad a) (neg (alignment a)) &&
 hit (branch a) (gate (ref (translated a)) (ref (bad a)) one) &&
 hit (route0 a) (gate (ref (vm a)) (ref (branch a)) (ref (bad a))) &&
 hit (extra a) (ref (route0 a)) && hit (permit a) (neg (extra a)) &&
 hit (mbranch a) (gate (ref (trip a)) one (ref m)) &&
 hit (mhead a) (gate (ref (decode a)) (ref (mbranch a)) (ref m)) &&
 hit (pchild a) (gate (ref (translated a)) (ref p) one) &&
 hit (pbranch a) (gate (ref (vm a)) (ref (pchild a)) (ref p)) &&
 hit (phead a) (gate (ref (decode a)) (ref (pbranch a)) (ref p)).
Fixpoint check rs:=if rs is a::t then group a (mtop t) (ptop t) && check t else true.
Definition ports:=hit 70651%num blank && hit 72338%num blank &&
 hit 70650%num (gate (ref 11610%num) (ref (mtop rows)) (ref 70651%num)) &&
 hit 72337%num (gate (ref 11610%num) (ref (ptop rows)) (ref 72338%num)) &&
 hit 70649%num (ref 70650%num) && hit 72336%num (ref 72337%num).
Theorem table:check rows && ports.
Proof. vm_compute;reflexivity. Qed.
End RFJointReportRows.
