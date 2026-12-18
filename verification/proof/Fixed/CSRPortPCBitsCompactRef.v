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
Module CSRPortPCBitsCompactRef.
Import CSRRead RFJointBits CSRPortPCBitsMux.CSRPortPCBitsMux RFCSRFormat.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Lemma l75380:hit 75380%num (ext 12 12 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75379:hit 75379%num (ext 6 6 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75376:hit 75376%num (bin Bcat (ref 75380%num) (ref 75379%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75378:hit 75378%num (ext 5 5 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75377:hit 75377%num (ext 2 2 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75375:hit 75375%num (bin Bcat (ref 75378%num) (ref 75377%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75368:hit 75368%num (bin Bcat (ref 75376%num) (ref 75375%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75374:hit 75374%num (ext 11 11 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75373:hit 75373%num (ext 10 10 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75370:hit 75370%num (bin Bcat (ref 75374%num) (ref 75373%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75372:hit 75372%num (ext 4 4 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75371:hit 75371%num (ext 3 3 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75369:hit 75369%num (bin Bcat (ref 75372%num) (ref 75371%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75367:hit 75367%num (bin Bcat (ref 75370%num) (ref 75369%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75366:hit 75366%num (bin Bcat (ref 75368%num) (ref 75367%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75362:hit 75362%num (bin Bcat (ref 75366%num) (num 1 (zeros 1))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75365:hit 75365%num (ext 8 8 75362%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75364:hit 75364%num (ext 0 0 75365%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75363:hit 75363%num (gate (ref 75364%num) (num 55 (ones 55)) (num 55 (zeros 55))).
Proof. vm_compute;reflexivity. Qed.
Lemma l74884:hit 74884%num (bin Bcat (ref 75363%num) (ref 75362%num)).
Proof. vm_compute;reflexivity. Qed.
Definition term74884 (u:Store.t) (b:bits):bits:=((zeros 1++((((extract 3 3 b)++(extract 4 4 b))++((extract 10 10 b)++(extract 11 11 b)))++(((extract 2 2 b)++(extract 5 5 b))++((extract 6 6 b)++(extract 12 12 b)))))++(sign 55 (extract 0 0 (extract 8 8 (zeros 1++((((extract 3 3 b)++(extract 4 4 b))++((extract 10 10 b)++(extract 11 11 b)))++(((extract 2 2 b)++(extract 5 5 b))++((extract 6 6 b)++(extract 12 12 b))))))))).
Lemma l75361:hit 75361%num (ext 12 12 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75360:hit 75360%num (ext 6 6 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75357:hit 75357%num (bin Bcat (ref 75361%num) (ref 75360%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75359:hit 75359%num (ext 5 5 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75358:hit 75358%num (ext 2 2 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75356:hit 75356%num (bin Bcat (ref 75359%num) (ref 75358%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75349:hit 75349%num (bin Bcat (ref 75357%num) (ref 75356%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75355:hit 75355%num (ext 11 11 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75354:hit 75354%num (ext 10 10 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75351:hit 75351%num (bin Bcat (ref 75355%num) (ref 75354%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75353:hit 75353%num (ext 4 4 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75352:hit 75352%num (ext 3 3 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75350:hit 75350%num (bin Bcat (ref 75353%num) (ref 75352%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75348:hit 75348%num (bin Bcat (ref 75351%num) (ref 75350%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75347:hit 75347%num (bin Bcat (ref 75349%num) (ref 75348%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75343:hit 75343%num (bin Bcat (ref 75347%num) (num 1 (zeros 1))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75346:hit 75346%num (ext 8 8 75343%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75345:hit 75345%num (ext 0 0 75346%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75344:hit 75344%num (gate (ref 75345%num) (num 55 (ones 55)) (num 55 (zeros 55))).
Proof. vm_compute;reflexivity. Qed.
Lemma l74886:hit 74886%num (bin Bcat (ref 75344%num) (ref 75343%num)).
Proof. vm_compute;reflexivity. Qed.
Definition term74886 (u:Store.t) (b:bits):bits:=((zeros 1++((((extract 3 3 b)++(extract 4 4 b))++((extract 10 10 b)++(extract 11 11 b)))++(((extract 2 2 b)++(extract 5 5 b))++((extract 6 6 b)++(extract 12 12 b)))))++(sign 55 (extract 0 0 (extract 8 8 (zeros 1++((((extract 3 3 b)++(extract 4 4 b))++((extract 10 10 b)++(extract 11 11 b)))++(((extract 2 2 b)++(extract 5 5 b))++((extract 6 6 b)++(extract 12 12 b))))))))).
Lemma l75340:hit 75340%num (ext 12 12 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75339:hit 75339%num (ext 8 8 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75338:hit 75338%num (bin Bcat (ref 75340%num) (ref 75339%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75337:hit 75337%num (ext 10 10 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75332:hit 75332%num (bin Bcat (ref 75338%num) (ref 75337%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75336:hit 75336%num (ext 9 9 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75335:hit 75335%num (ext 6 6 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75334:hit 75334%num (bin Bcat (ref 75336%num) (ref 75335%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75333:hit 75333%num (ext 7 7 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75331:hit 75331%num (bin Bcat (ref 75334%num) (ref 75333%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75322:hit 75322%num (bin Bcat (ref 75332%num) (ref 75331%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75330:hit 75330%num (ext 2 2 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75329:hit 75329%num (ext 11 11 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75328:hit 75328%num (bin Bcat (ref 75330%num) (ref 75329%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75327:hit 75327%num (ext 5 5 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75324:hit 75324%num (bin Bcat (ref 75328%num) (ref 75327%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75326:hit 75326%num (ext 4 4 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75325:hit 75325%num (ext 3 3 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75323:hit 75323%num (bin Bcat (ref 75326%num) (ref 75325%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75321:hit 75321%num (bin Bcat (ref 75324%num) (ref 75323%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75320:hit 75320%num (bin Bcat (ref 75322%num) (ref 75321%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75316:hit 75316%num (bin Bcat (ref 75320%num) (num 1 (zeros 1))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75319:hit 75319%num (ext 11 11 75316%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75318:hit 75318%num (ext 0 0 75319%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75317:hit 75317%num (gate (ref 75318%num) (num 52 (ones 52)) (num 52 (zeros 52))).
Proof. vm_compute;reflexivity. Qed.
Lemma l74888:hit 74888%num (bin Bcat (ref 75317%num) (ref 75316%num)).
Proof. vm_compute;reflexivity. Qed.
Definition term74888 (u:Store.t) (b:bits):bits:=((zeros 1++((((extract 3 3 b)++(extract 4 4 b))++((extract 5 5 b)++((extract 11 11 b)++(extract 2 2 b))))++(((extract 7 7 b)++((extract 6 6 b)++(extract 9 9 b)))++((extract 10 10 b)++((extract 8 8 b)++(extract 12 12 b))))))++(sign 52 (extract 0 0 (extract 11 11 (zeros 1++((((extract 3 3 b)++(extract 4 4 b))++((extract 5 5 b)++((extract 11 11 b)++(extract 2 2 b))))++(((extract 7 7 b)++((extract 6 6 b)++(extract 9 9 b)))++((extract 10 10 b)++((extract 8 8 b)++(extract 12 12 b)))))))))).
Lemma l75314:hit 75314%num (ext 12 12 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75313:hit 75313%num (ext 8 8 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75312:hit 75312%num (bin Bcat (ref 75314%num) (ref 75313%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75311:hit 75311%num (ext 10 10 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75306:hit 75306%num (bin Bcat (ref 75312%num) (ref 75311%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75310:hit 75310%num (ext 9 9 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75309:hit 75309%num (ext 6 6 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75308:hit 75308%num (bin Bcat (ref 75310%num) (ref 75309%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75307:hit 75307%num (ext 7 7 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75305:hit 75305%num (bin Bcat (ref 75308%num) (ref 75307%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75296:hit 75296%num (bin Bcat (ref 75306%num) (ref 75305%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75304:hit 75304%num (ext 2 2 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75303:hit 75303%num (ext 11 11 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75302:hit 75302%num (bin Bcat (ref 75304%num) (ref 75303%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75301:hit 75301%num (ext 5 5 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75298:hit 75298%num (bin Bcat (ref 75302%num) (ref 75301%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75300:hit 75300%num (ext 4 4 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75299:hit 75299%num (ext 3 3 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75297:hit 75297%num (bin Bcat (ref 75300%num) (ref 75299%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75295:hit 75295%num (bin Bcat (ref 75298%num) (ref 75297%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75294:hit 75294%num (bin Bcat (ref 75296%num) (ref 75295%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma l75290:hit 75290%num (bin Bcat (ref 75294%num) (num 1 (zeros 1))).
Proof. vm_compute;reflexivity. Qed.
Lemma l75293:hit 75293%num (ext 11 11 75290%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75292:hit 75292%num (ext 0 0 75293%num).
Proof. vm_compute;reflexivity. Qed.
Lemma l75291:hit 75291%num (gate (ref 75292%num) (num 52 (ones 52)) (num 52 (zeros 52))).
Proof. vm_compute;reflexivity. Qed.
Lemma l74890:hit 74890%num (bin Bcat (ref 75291%num) (ref 75290%num)).
Proof. vm_compute;reflexivity. Qed.
Definition term74890 (u:Store.t) (b:bits):bits:=((zeros 1++((((extract 3 3 b)++(extract 4 4 b))++((extract 5 5 b)++((extract 11 11 b)++(extract 2 2 b))))++(((extract 7 7 b)++((extract 6 6 b)++(extract 9 9 b)))++((extract 10 10 b)++((extract 8 8 b)++(extract 12 12 b))))))++(sign 52 (extract 0 0 (extract 11 11 (zeros 1++((((extract 3 3 b)++(extract 4 4 b))++((extract 5 5 b)++((extract 11 11 b)++(extract 2 2 b))))++(((extract 7 7 b)++((extract 6 6 b)++(extract 9 9 b)))++((extract 10 10 b)++((extract 8 8 b)++(extract 12 12 b)))))))))).
Local Opaque dictionary.
Theorem values {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let u:=C.current_values state in
 good te u 74884%num 64 (term74884 u (Store.acc 19145%num u)) /\
 good te u 74886%num 64 (term74886 u (Store.acc 19145%num u)) /\
 good te u 74888%num 64 (term74888 u (Store.acc 19145%num u)) /\
 good te u 74890%num 64 (term74890 u (Store.acc 19145%num u)).
Proof.
 move=> u.
 have v75380:=raw snap _ _ _ _ (l75380).
 have v75379:=raw snap _ _ _ _ (l75379).
 have v75376:=cat2 snap _ _ _ _ _ _ _ (l75376) v75380 v75379.
 have v75378:=raw snap _ _ _ _ (l75378).
 have v75377:=raw snap _ _ _ _ (l75377).
 have v75375:=cat2 snap _ _ _ _ _ _ _ (l75375) v75378 v75377.
 have v75368:=cat2 snap _ _ _ _ _ _ _ (l75368) v75376 v75375.
 have v75374:=raw snap _ _ _ _ (l75374).
 have v75373:=raw snap _ _ _ _ (l75373).
 have v75370:=cat2 snap _ _ _ _ _ _ _ (l75370) v75374 v75373.
 have v75372:=raw snap _ _ _ _ (l75372).
 have v75371:=raw snap _ _ _ _ (l75371).
 have v75369:=cat2 snap _ _ _ _ _ _ _ (l75369) v75372 v75371.
 have v75367:=cat2 snap _ _ _ _ _ _ _ (l75367) v75370 v75369.
 have v75366:=cat2 snap _ _ _ _ _ _ _ (l75366) v75368 v75367.
 have v75362:=shift snap _ _ _ _ _ (l75362) v75366.
 have v75365:=slice snap _ _ _ _ _ _ (l75365) v75362.
 have v75364:=slice snap _ _ _ _ _ _ (l75364) v75365.
 have v75363:=extend snap _ _ _ _ _ (l75363) v75364.
 have v74884:=cat2 snap _ _ _ _ _ _ _ (l74884) v75363 v75362.
 have v75361:=raw snap _ _ _ _ (l75361).
 have v75360:=raw snap _ _ _ _ (l75360).
 have v75357:=cat2 snap _ _ _ _ _ _ _ (l75357) v75361 v75360.
 have v75359:=raw snap _ _ _ _ (l75359).
 have v75358:=raw snap _ _ _ _ (l75358).
 have v75356:=cat2 snap _ _ _ _ _ _ _ (l75356) v75359 v75358.
 have v75349:=cat2 snap _ _ _ _ _ _ _ (l75349) v75357 v75356.
 have v75355:=raw snap _ _ _ _ (l75355).
 have v75354:=raw snap _ _ _ _ (l75354).
 have v75351:=cat2 snap _ _ _ _ _ _ _ (l75351) v75355 v75354.
 have v75353:=raw snap _ _ _ _ (l75353).
 have v75352:=raw snap _ _ _ _ (l75352).
 have v75350:=cat2 snap _ _ _ _ _ _ _ (l75350) v75353 v75352.
 have v75348:=cat2 snap _ _ _ _ _ _ _ (l75348) v75351 v75350.
 have v75347:=cat2 snap _ _ _ _ _ _ _ (l75347) v75349 v75348.
 have v75343:=shift snap _ _ _ _ _ (l75343) v75347.
 have v75346:=slice snap _ _ _ _ _ _ (l75346) v75343.
 have v75345:=slice snap _ _ _ _ _ _ (l75345) v75346.
 have v75344:=extend snap _ _ _ _ _ (l75344) v75345.
 have v74886:=cat2 snap _ _ _ _ _ _ _ (l74886) v75344 v75343.
 have v75340:=raw snap _ _ _ _ (l75340).
 have v75339:=raw snap _ _ _ _ (l75339).
 have v75338:=cat2 snap _ _ _ _ _ _ _ (l75338) v75340 v75339.
 have v75337:=raw snap _ _ _ _ (l75337).
 have v75332:=cat2 snap _ _ _ _ _ _ _ (l75332) v75338 v75337.
 have v75336:=raw snap _ _ _ _ (l75336).
 have v75335:=raw snap _ _ _ _ (l75335).
 have v75334:=cat2 snap _ _ _ _ _ _ _ (l75334) v75336 v75335.
 have v75333:=raw snap _ _ _ _ (l75333).
 have v75331:=cat2 snap _ _ _ _ _ _ _ (l75331) v75334 v75333.
 have v75322:=cat2 snap _ _ _ _ _ _ _ (l75322) v75332 v75331.
 have v75330:=raw snap _ _ _ _ (l75330).
 have v75329:=raw snap _ _ _ _ (l75329).
 have v75328:=cat2 snap _ _ _ _ _ _ _ (l75328) v75330 v75329.
 have v75327:=raw snap _ _ _ _ (l75327).
 have v75324:=cat2 snap _ _ _ _ _ _ _ (l75324) v75328 v75327.
 have v75326:=raw snap _ _ _ _ (l75326).
 have v75325:=raw snap _ _ _ _ (l75325).
 have v75323:=cat2 snap _ _ _ _ _ _ _ (l75323) v75326 v75325.
 have v75321:=cat2 snap _ _ _ _ _ _ _ (l75321) v75324 v75323.
 have v75320:=cat2 snap _ _ _ _ _ _ _ (l75320) v75322 v75321.
 have v75316:=shift snap _ _ _ _ _ (l75316) v75320.
 have v75319:=slice snap _ _ _ _ _ _ (l75319) v75316.
 have v75318:=slice snap _ _ _ _ _ _ (l75318) v75319.
 have v75317:=extend snap _ _ _ _ _ (l75317) v75318.
 have v74888:=cat2 snap _ _ _ _ _ _ _ (l74888) v75317 v75316.
 have v75314:=raw snap _ _ _ _ (l75314).
 have v75313:=raw snap _ _ _ _ (l75313).
 have v75312:=cat2 snap _ _ _ _ _ _ _ (l75312) v75314 v75313.
 have v75311:=raw snap _ _ _ _ (l75311).
 have v75306:=cat2 snap _ _ _ _ _ _ _ (l75306) v75312 v75311.
 have v75310:=raw snap _ _ _ _ (l75310).
 have v75309:=raw snap _ _ _ _ (l75309).
 have v75308:=cat2 snap _ _ _ _ _ _ _ (l75308) v75310 v75309.
 have v75307:=raw snap _ _ _ _ (l75307).
 have v75305:=cat2 snap _ _ _ _ _ _ _ (l75305) v75308 v75307.
 have v75296:=cat2 snap _ _ _ _ _ _ _ (l75296) v75306 v75305.
 have v75304:=raw snap _ _ _ _ (l75304).
 have v75303:=raw snap _ _ _ _ (l75303).
 have v75302:=cat2 snap _ _ _ _ _ _ _ (l75302) v75304 v75303.
 have v75301:=raw snap _ _ _ _ (l75301).
 have v75298:=cat2 snap _ _ _ _ _ _ _ (l75298) v75302 v75301.
 have v75300:=raw snap _ _ _ _ (l75300).
 have v75299:=raw snap _ _ _ _ (l75299).
 have v75297:=cat2 snap _ _ _ _ _ _ _ (l75297) v75300 v75299.
 have v75295:=cat2 snap _ _ _ _ _ _ _ (l75295) v75298 v75297.
 have v75294:=cat2 snap _ _ _ _ _ _ _ (l75294) v75296 v75295.
 have v75290:=shift snap _ _ _ _ _ (l75290) v75294.
 have v75293:=slice snap _ _ _ _ _ _ (l75293) v75290.
 have v75292:=slice snap _ _ _ _ _ _ (l75292) v75293.
 have v75291:=extend snap _ _ _ _ _ (l75291) v75292.
 have v74890:=cat2 snap _ _ _ _ _ _ _ (l74890) v75291 v75290.
 split;first exact v74884.
 split;first exact v74886.
 split;first exact v74888.
 exact v74890.
Qed.
Print Assumptions values.
End CSRPortPCBitsCompactRef.
