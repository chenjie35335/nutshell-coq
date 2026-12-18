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
From NutProof Require Import DUTImmediatePayloadFormats.
From NutFixed Require Import RFPortJointBits RFPortCSRFormat.
Module RFJointBitsDUT.
Import CSRRead RFCSRFormat RFJointBits.
Module IF:=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.
Definition term85521 (b:bits) : bits := ((zeros 12++((extract 6 2 b)++(extract 12 12 b)))++(sign 46 (extract 0 0 (extract 17 17 (zeros 12++((extract 6 2 b)++(extract 12 12 b))))))).
Lemma format85521 b : term85521 b=IF.rvc_lui b.
Proof. exact (IF.rvc_lui_value b). Qed.
Lemma check85521 p : hit (pick p 85580%num 84195%num) (ext 12 12 (pick p 83858%num 83813%num)) &&
 hit (pick p 85579%num 84194%num) (ext 6 2 (pick p 83858%num 83813%num)) &&
 hit (pick p 85578%num 84193%num) (bin Bcat (ref (pick p 85580%num 84195%num)) (ref (pick p 85579%num 84194%num))) &&
 hit (pick p 85574%num 84189%num) (bin Bcat (ref (pick p 85578%num 84193%num)) (num 12 (zeros 12))) &&
 hit (pick p 85577%num 84192%num) (ext 17 17 (pick p 85574%num 84189%num)) &&
 hit (pick p 85576%num 84191%num) (ext 0 0 (pick p 85577%num 84192%num)) &&
 hit (pick p 85575%num 84190%num) (gate (ref (pick p 85576%num 84191%num)) (num 46 (ones 46)) (num 46 (zeros 46))) &&
 hit (pick p 85521%num 84136%num) (bin Bcat (ref (pick p 85575%num 84190%num)) (ref (pick p 85574%num 84189%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Theorem payload85521 {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 good te (C.current_values state) (pick p 85521%num 84136%num) 64 (IF.rvc_lui (Store.acc (pick p 83858%num 83813%num) (C.current_values state))).
Proof.
 have H:=check85521 p.
 move/andP:H=>[H L85521].
 move/andP:H=>[H L85575].
 move/andP:H=>[H L85576].
 move/andP:H=>[H L85577].
 move/andP:H=>[H L85574].
 move/andP:H=>[H L85578].
 move/andP:H=>[H L85579].
 rename H into L85580.
 have V85580:=raw snap _ _ _ _ L85580.
 have V85579:=raw snap _ _ _ _ L85579.
 have V85578:=cat2 snap _ _ _ _ _ _ _ L85578 V85580 V85579.
 have V85574:=shift snap _ _ _ _ _ L85574 V85578.
 have V85577:=slice snap _ _ _ _ _ _ L85577 V85574.
 have V85576:=slice snap _ _ _ _ _ _ L85576 V85577.
 have V85575:=extend snap _ _ _ _ _ L85575 V85576.
 have V85521:=cat2 snap _ _ _ _ _ _ _ L85521 V85575 V85574.
 rewrite -format85521.
 exact V85521.
Qed.
Definition term85519 (b:bits) : bits := (((extract 6 2 b)++(extract 12 12 b))++(sign 58 (extract 0 0 (extract 5 5 ((extract 6 2 b)++(extract 12 12 b)))))).
Lemma format85519 b : term85519 b=IF.rvc_addi b.
Proof. exact (IF.rvc_addi_value b). Qed.
Lemma check85519 p : hit (pick p 85573%num 84188%num) (ext 12 12 (pick p 83858%num 83813%num)) &&
 hit (pick p 85572%num 84187%num) (ext 6 2 (pick p 83858%num 83813%num)) &&
 hit (pick p 85568%num 84183%num) (bin Bcat (ref (pick p 85573%num 84188%num)) (ref (pick p 85572%num 84187%num))) &&
 hit (pick p 85571%num 84186%num) (ext 5 5 (pick p 85568%num 84183%num)) &&
 hit (pick p 85570%num 84185%num) (ext 0 0 (pick p 85571%num 84186%num)) &&
 hit (pick p 85569%num 84184%num) (gate (ref (pick p 85570%num 84185%num)) (num 58 (ones 58)) (num 58 (zeros 58))) &&
 hit (pick p 85519%num 84134%num) (bin Bcat (ref (pick p 85569%num 84184%num)) (ref (pick p 85568%num 84183%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Theorem payload85519 {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 good te (C.current_values state) (pick p 85519%num 84134%num) 64 (IF.rvc_addi (Store.acc (pick p 83858%num 83813%num) (C.current_values state))).
Proof.
 have H:=check85519 p.
 move/andP:H=>[H L85519].
 move/andP:H=>[H L85569].
 move/andP:H=>[H L85570].
 move/andP:H=>[H L85571].
 move/andP:H=>[H L85568].
 move/andP:H=>[H L85572].
 rename H into L85573.
 have V85573:=raw snap _ _ _ _ L85573.
 have V85572:=raw snap _ _ _ _ L85572.
 have V85568:=cat2 snap _ _ _ _ _ _ _ L85568 V85573 V85572.
 have V85571:=slice snap _ _ _ _ _ _ L85571 V85568.
 have V85570:=slice snap _ _ _ _ _ _ L85570 V85571.
 have V85569:=extend snap _ _ _ _ _ L85569 V85570.
 have V85519:=cat2 snap _ _ _ _ _ _ _ L85519 V85569 V85568.
 rewrite -format85519.
 exact V85519.
Qed.
Definition term85523 (b:bits) : bits := (((extract 6 2 b)++(extract 12 12 b))++(sign 58 (extract 0 0 (extract 5 5 ((extract 6 2 b)++(extract 12 12 b)))))).
Lemma format85523 b : term85523 b=IF.rvc_li b.
Proof. exact (IF.rvc_li_value b). Qed.
Lemma check85523 p : hit (pick p 85586%num 84201%num) (ext 12 12 (pick p 83858%num 83813%num)) &&
 hit (pick p 85585%num 84200%num) (ext 6 2 (pick p 83858%num 83813%num)) &&
 hit (pick p 85581%num 84196%num) (bin Bcat (ref (pick p 85586%num 84201%num)) (ref (pick p 85585%num 84200%num))) &&
 hit (pick p 85584%num 84199%num) (ext 5 5 (pick p 85581%num 84196%num)) &&
 hit (pick p 85583%num 84198%num) (ext 0 0 (pick p 85584%num 84199%num)) &&
 hit (pick p 85582%num 84197%num) (gate (ref (pick p 85583%num 84198%num)) (num 58 (ones 58)) (num 58 (zeros 58))) &&
 hit (pick p 85523%num 84138%num) (bin Bcat (ref (pick p 85582%num 84197%num)) (ref (pick p 85581%num 84196%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Theorem payload85523 {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 good te (C.current_values state) (pick p 85523%num 84138%num) 64 (IF.rvc_li (Store.acc (pick p 83858%num 83813%num) (C.current_values state))).
Proof.
 have H:=check85523 p.
 move/andP:H=>[H L85523].
 move/andP:H=>[H L85582].
 move/andP:H=>[H L85583].
 move/andP:H=>[H L85584].
 move/andP:H=>[H L85581].
 move/andP:H=>[H L85585].
 rename H into L85586.
 have V85586:=raw snap _ _ _ _ L85586.
 have V85585:=raw snap _ _ _ _ L85585.
 have V85581:=cat2 snap _ _ _ _ _ _ _ L85581 V85586 V85585.
 have V85584:=slice snap _ _ _ _ _ _ L85584 V85581.
 have V85583:=slice snap _ _ _ _ _ _ L85583 V85584.
 have V85582:=extend snap _ _ _ _ _ L85582 V85583.
 have V85523:=cat2 snap _ _ _ _ _ _ _ L85523 V85582 V85581.
 rewrite -format85523.
 exact V85523.
Qed.
Definition term85517 (b:bits) : bits := (((zeros 4++((extract 6 6 b)++(extract 2 2 b)))++((extract 5 5 b)++((extract 4 3 b)++(extract 12 12 b))))++(sign 54 (extract 0 0 (extract 9 9 ((zeros 4++((extract 6 6 b)++(extract 2 2 b)))++((extract 5 5 b)++((extract 4 3 b)++(extract 12 12 b)))))))).
Lemma format85517 b : term85517 b=IF.rvc_addi16sp b.
Proof. exact (IF.rvc_addi16sp_value b). Qed.
Lemma check85517 p : hit (pick p 85564%num 84179%num) (ext 12 12 (pick p 83858%num 83813%num)) &&
 hit (pick p 85563%num 84178%num) (ext 4 3 (pick p 83858%num 83813%num)) &&
 hit (pick p 85562%num 84177%num) (bin Bcat (ref (pick p 85564%num 84179%num)) (ref (pick p 85563%num 84178%num))) &&
 hit (pick p 85561%num 84176%num) (ext 5 5 (pick p 83858%num 83813%num)) &&
 hit (pick p 85560%num 84175%num) (bin Bcat (ref (pick p 85562%num 84177%num)) (ref (pick p 85561%num 84176%num))) &&
 hit (pick p 85567%num 84182%num) (ext 2 2 (pick p 83858%num 83813%num)) &&
 hit (pick p 85566%num 84181%num) (ext 6 6 (pick p 83858%num 83813%num)) &&
 hit (pick p 85565%num 84180%num) (bin Bcat (ref (pick p 85567%num 84182%num)) (ref (pick p 85566%num 84181%num))) &&
 hit (pick p 85559%num 84174%num) (bin Bcat (ref (pick p 85565%num 84180%num)) (num 4 (zeros 4))) &&
 hit (pick p 85555%num 84170%num) (bin Bcat (ref (pick p 85560%num 84175%num)) (ref (pick p 85559%num 84174%num))) &&
 hit (pick p 85558%num 84173%num) (ext 9 9 (pick p 85555%num 84170%num)) &&
 hit (pick p 85557%num 84172%num) (ext 0 0 (pick p 85558%num 84173%num)) &&
 hit (pick p 85556%num 84171%num) (gate (ref (pick p 85557%num 84172%num)) (num 54 (ones 54)) (num 54 (zeros 54))) &&
 hit (pick p 85517%num 84132%num) (bin Bcat (ref (pick p 85556%num 84171%num)) (ref (pick p 85555%num 84170%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Theorem payload85517 {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 good te (C.current_values state) (pick p 85517%num 84132%num) 64 (IF.rvc_addi16sp (Store.acc (pick p 83858%num 83813%num) (C.current_values state))).
Proof.
 have H:=check85517 p.
 move/andP:H=>[H L85517].
 move/andP:H=>[H L85556].
 move/andP:H=>[H L85557].
 move/andP:H=>[H L85558].
 move/andP:H=>[H L85555].
 move/andP:H=>[H L85559].
 move/andP:H=>[H L85565].
 move/andP:H=>[H L85566].
 move/andP:H=>[H L85567].
 move/andP:H=>[H L85560].
 move/andP:H=>[H L85561].
 move/andP:H=>[H L85562].
 move/andP:H=>[H L85563].
 rename H into L85564.
 have V85564:=raw snap _ _ _ _ L85564.
 have V85563:=raw snap _ _ _ _ L85563.
 have V85562:=cat2 snap _ _ _ _ _ _ _ L85562 V85564 V85563.
 have V85561:=raw snap _ _ _ _ L85561.
 have V85560:=cat2 snap _ _ _ _ _ _ _ L85560 V85562 V85561.
 have V85567:=raw snap _ _ _ _ L85567.
 have V85566:=raw snap _ _ _ _ L85566.
 have V85565:=cat2 snap _ _ _ _ _ _ _ L85565 V85567 V85566.
 have V85559:=shift snap _ _ _ _ _ L85559 V85565.
 have V85555:=cat2 snap _ _ _ _ _ _ _ L85555 V85560 V85559.
 have V85558:=slice snap _ _ _ _ _ _ L85558 V85555.
 have V85557:=slice snap _ _ _ _ _ _ L85557 V85558.
 have V85556:=extend snap _ _ _ _ _ L85556 V85557.
 have V85517:=cat2 snap _ _ _ _ _ _ _ L85517 V85556 V85555.
 rewrite -format85517.
 exact V85517.
Qed.
Definition term85515 (b:bits) : bits := (((zeros 2++(extract 6 6 b))++((extract 5 5 b)++((extract 12 11 b)++(extract 10 7 b))))++zeros 54).
Lemma format85515 b : term85515 b=IF.rvc_addi4spn b.
Proof. exact (IF.rvc_addi4spn_value b). Qed.
Lemma check85515 p : hit (pick p 85553%num 84168%num) (ext 10 7 (pick p 83858%num 83813%num)) &&
 hit (pick p 85552%num 84167%num) (ext 12 11 (pick p 83858%num 83813%num)) &&
 hit (pick p 85551%num 84166%num) (bin Bcat (ref (pick p 85553%num 84168%num)) (ref (pick p 85552%num 84167%num))) &&
 hit (pick p 85550%num 84165%num) (ext 5 5 (pick p 83858%num 83813%num)) &&
 hit (pick p 85549%num 84164%num) (bin Bcat (ref (pick p 85551%num 84166%num)) (ref (pick p 85550%num 84165%num))) &&
 hit (pick p 85554%num 84169%num) (ext 6 6 (pick p 83858%num 83813%num)) &&
 hit (pick p 85548%num 84163%num) (bin Bcat (ref (pick p 85554%num 84169%num)) (num 2 (zeros 2))) &&
 hit (pick p 85547%num 84162%num) (bin Bcat (ref (pick p 85549%num 84164%num)) (ref (pick p 85548%num 84163%num))) &&
 hit (pick p 85515%num 84130%num) (bin Bcat (num 54 (zeros 54)) (ref (pick p 85547%num 84162%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Theorem payload85515 {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 good te (C.current_values state) (pick p 85515%num 84130%num) 64 (IF.rvc_addi4spn (Store.acc (pick p 83858%num 83813%num) (C.current_values state))).
Proof.
 have H:=check85515 p.
 move/andP:H=>[H L85515].
 move/andP:H=>[H L85547].
 move/andP:H=>[H L85548].
 move/andP:H=>[H L85554].
 move/andP:H=>[H L85549].
 move/andP:H=>[H L85550].
 move/andP:H=>[H L85551].
 move/andP:H=>[H L85552].
 rename H into L85553.
 have V85553:=raw snap _ _ _ _ L85553.
 have V85552:=raw snap _ _ _ _ L85552.
 have V85551:=cat2 snap _ _ _ _ _ _ _ L85551 V85553 V85552.
 have V85550:=raw snap _ _ _ _ L85550.
 have V85549:=cat2 snap _ _ _ _ _ _ _ L85549 V85551 V85550.
 have V85554:=raw snap _ _ _ _ L85554.
 have V85548:=shift snap _ _ _ _ _ L85548 V85554.
 have V85547:=cat2 snap _ _ _ _ _ _ _ L85547 V85549 V85548.
 have V85515:=pad snap _ _ _ _ _ L85515 V85547.
 rewrite -format85515.
 exact V85515.
Qed.
Definition term85531 (b:bits) : bits := (((zeros 2++(extract 6 6 b))++((extract 12 10 b)++(extract 5 5 b)))++zeros 57).
Lemma format85531 b : term85531 b=IF.rvc_lw b.
Proof. exact (IF.rvc_lw_value b). Qed.
Lemma check85531 p : hit (pick p 85627%num 84242%num) (ext 5 5 (pick p 83858%num 83813%num)) &&
 hit (pick p 85626%num 84241%num) (ext 12 10 (pick p 83858%num 83813%num)) &&
 hit (pick p 85625%num 84240%num) (bin Bcat (ref (pick p 85627%num 84242%num)) (ref (pick p 85626%num 84241%num))) &&
 hit (pick p 85628%num 84243%num) (ext 6 6 (pick p 83858%num 83813%num)) &&
 hit (pick p 85624%num 84239%num) (bin Bcat (ref (pick p 85628%num 84243%num)) (num 2 (zeros 2))) &&
 hit (pick p 85623%num 84238%num) (bin Bcat (ref (pick p 85625%num 84240%num)) (ref (pick p 85624%num 84239%num))) &&
 hit (pick p 85531%num 84146%num) (bin Bcat (num 57 (zeros 57)) (ref (pick p 85623%num 84238%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Theorem payload85531 {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 good te (C.current_values state) (pick p 85531%num 84146%num) 64 (IF.rvc_lw (Store.acc (pick p 83858%num 83813%num) (C.current_values state))).
Proof.
 have H:=check85531 p.
 move/andP:H=>[H L85531].
 move/andP:H=>[H L85623].
 move/andP:H=>[H L85624].
 move/andP:H=>[H L85628].
 move/andP:H=>[H L85625].
 move/andP:H=>[H L85626].
 rename H into L85627.
 have V85627:=raw snap _ _ _ _ L85627.
 have V85626:=raw snap _ _ _ _ L85626.
 have V85625:=cat2 snap _ _ _ _ _ _ _ L85625 V85627 V85626.
 have V85628:=raw snap _ _ _ _ L85628.
 have V85624:=shift snap _ _ _ _ _ L85624 V85628.
 have V85623:=cat2 snap _ _ _ _ _ _ _ L85623 V85625 V85624.
 have V85531:=pad snap _ _ _ _ _ L85531 V85623.
 rewrite -format85531.
 exact V85531.
Qed.
Definition term85543 (b:bits) : bits := (((zeros 2++(extract 6 4 b))++((extract 12 12 b)++(extract 3 2 b)))++zeros 56).
Lemma format85543 b : term85543 b=IF.rvc_lwsp b.
Proof. exact (IF.rvc_lwsp_value b). Qed.
Lemma check85543 p : hit (pick p 85657%num 84272%num) (ext 3 2 (pick p 83858%num 83813%num)) &&
 hit (pick p 85656%num 84271%num) (ext 12 12 (pick p 83858%num 83813%num)) &&
 hit (pick p 85655%num 84270%num) (bin Bcat (ref (pick p 85657%num 84272%num)) (ref (pick p 85656%num 84271%num))) &&
 hit (pick p 85658%num 84273%num) (ext 6 4 (pick p 83858%num 83813%num)) &&
 hit (pick p 85654%num 84269%num) (bin Bcat (ref (pick p 85658%num 84273%num)) (num 2 (zeros 2))) &&
 hit (pick p 85653%num 84268%num) (bin Bcat (ref (pick p 85655%num 84270%num)) (ref (pick p 85654%num 84269%num))) &&
 hit (pick p 85543%num 84158%num) (bin Bcat (num 56 (zeros 56)) (ref (pick p 85653%num 84268%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Theorem payload85543 {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 good te (C.current_values state) (pick p 85543%num 84158%num) 64 (IF.rvc_lwsp (Store.acc (pick p 83858%num 83813%num) (C.current_values state))).
Proof.
 have H:=check85543 p.
 move/andP:H=>[H L85543].
 move/andP:H=>[H L85653].
 move/andP:H=>[H L85654].
 move/andP:H=>[H L85658].
 move/andP:H=>[H L85655].
 move/andP:H=>[H L85656].
 rename H into L85657.
 have V85657:=raw snap _ _ _ _ L85657.
 have V85656:=raw snap _ _ _ _ L85656.
 have V85655:=cat2 snap _ _ _ _ _ _ _ L85655 V85657 V85656.
 have V85658:=raw snap _ _ _ _ L85658.
 have V85654:=shift snap _ _ _ _ _ L85654 V85658.
 have V85653:=cat2 snap _ _ _ _ _ _ _ L85653 V85655 V85654.
 have V85543:=pad snap _ _ _ _ _ L85543 V85653.
 rewrite -format85543.
 exact V85543.
Qed.
Definition term85671 (b:bits) : bits := ((zeros 12++(extract 31 12 b))++(sign 32 (extract 0 0 (extract 31 31 (zeros 12++(extract 31 12 b)))))).
Lemma format85671 b : term85671 b=IF.normal_u b.
Proof. exact (IF.normal_u_value b). Qed.
Lemma check85671 p : hit (pick p 85696%num 84311%num) (ext 31 12 (pick p 83858%num 83813%num)) &&
 hit (pick p 85692%num 84307%num) (bin Bcat (ref (pick p 85696%num 84311%num)) (num 12 (zeros 12))) &&
 hit (pick p 85695%num 84310%num) (ext 31 31 (pick p 85692%num 84307%num)) &&
 hit (pick p 85694%num 84309%num) (ext 0 0 (pick p 85695%num 84310%num)) &&
 hit (pick p 85693%num 84308%num) (gate (ref (pick p 85694%num 84309%num)) (num 32 (ones 32)) (num 32 (zeros 32))) &&
 hit (pick p 85671%num 84286%num) (bin Bcat (ref (pick p 85693%num 84308%num)) (ref (pick p 85692%num 84307%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Theorem payload85671 {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 good te (C.current_values state) (pick p 85671%num 84286%num) 64 (IF.normal_u (Store.acc (pick p 83858%num 83813%num) (C.current_values state))).
Proof.
 have H:=check85671 p.
 move/andP:H=>[H L85671].
 move/andP:H=>[H L85693].
 move/andP:H=>[H L85694].
 move/andP:H=>[H L85695].
 move/andP:H=>[H L85692].
 rename H into L85696.
 have V85696:=raw snap _ _ _ _ L85696.
 have V85692:=shift snap _ _ _ _ _ L85692 V85696.
 have V85695:=slice snap _ _ _ _ _ _ L85695 V85692.
 have V85694:=slice snap _ _ _ _ _ _ L85694 V85695.
 have V85693:=extend snap _ _ _ _ _ L85693 V85694.
 have V85671:=cat2 snap _ _ _ _ _ _ _ L85671 V85693 V85692.
 rewrite -format85671.
 exact V85671.
Qed.
Print Assumptions payload85671.
End RFJointBitsDUT.
