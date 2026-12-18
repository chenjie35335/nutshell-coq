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
Module MemoryPayloadWords.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Import CSRRead RFCSRFormat RFJointBits.
Definition term85541 (b:bits) : bits := (((zeros 3++(extract 6 5 b))++((extract 12 12 b)++(extract 4 2 b)))++zeros 55).
Lemma format85541 b : term85541 b=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ldsp b.
Proof. exact (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ldsp_value b). Qed.
Lemma check85541 p : hit (pick p 85651%num 84266%num) (ext 4 2 (pick p 83858%num 83813%num)) &&
 hit (pick p 85650%num 84265%num) (ext 12 12 (pick p 83858%num 83813%num)) &&
 hit (pick p 85649%num 84264%num) (bin Bcat (ref (pick p 85651%num 84266%num)) (ref (pick p 85650%num 84265%num))) &&
 hit (pick p 85652%num 84267%num) (ext 6 5 (pick p 83858%num 83813%num)) &&
 hit (pick p 85648%num 84263%num) (bin Bcat (ref (pick p 85652%num 84267%num)) (num 3 (zeros 3))) &&
 hit (pick p 85647%num 84262%num) (bin Bcat (ref (pick p 85649%num 84264%num)) (ref (pick p 85648%num 84263%num))) &&
 hit (pick p 85541%num 84156%num) (bin Bcat (num 55 (zeros 55)) (ref (pick p 85647%num 84262%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Theorem payload85541 {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 good te (C.current_values state) (pick p 85541%num 84156%num) 64 (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ldsp (Store.acc (pick p 83858%num 83813%num) (C.current_values state))).
Proof.
 have H:=check85541 p.
 move/andP:H=>[H L85541].
 move/andP:H=>[H L85647].
 move/andP:H=>[H L85648].
 move/andP:H=>[H L85652].
 move/andP:H=>[H L85649].
 move/andP:H=>[H L85650].
 rename H into L85651.
 have V85651:=raw snap _ _ _ _ L85651.
 have V85650:=raw snap _ _ _ _ L85650.
 have V85649:=cat2 snap _ _ _ _ _ _ _ L85649 V85651 V85650.
 have V85652:=raw snap _ _ _ _ L85652.
 have V85648:=shift snap _ _ _ _ _ L85648 V85652.
 have V85647:=cat2 snap _ _ _ _ _ _ _ L85647 V85649 V85648.
 have V85541:=pad snap _ _ _ _ _ L85541 V85647.
 rewrite -format85541.
 exact V85541.
Qed.
Definition term85539 (b:bits) : bits := ((zeros 2++((extract 12 9 b)++(extract 8 7 b)))++zeros 56).
Lemma format85539 b : term85539 b=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_swsp b.
Proof. exact (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_swsp_value b). Qed.
Lemma check85539 p : hit (pick p 85646%num 84261%num) (ext 8 7 (pick p 83858%num 83813%num)) &&
 hit (pick p 85645%num 84260%num) (ext 12 9 (pick p 83858%num 83813%num)) &&
 hit (pick p 85644%num 84259%num) (bin Bcat (ref (pick p 85646%num 84261%num)) (ref (pick p 85645%num 84260%num))) &&
 hit (pick p 85643%num 84258%num) (bin Bcat (ref (pick p 85644%num 84259%num)) (num 2 (zeros 2))) &&
 hit (pick p 85539%num 84154%num) (bin Bcat (num 56 (zeros 56)) (ref (pick p 85643%num 84258%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Theorem payload85539 {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 good te (C.current_values state) (pick p 85539%num 84154%num) 64 (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_swsp (Store.acc (pick p 83858%num 83813%num) (C.current_values state))).
Proof.
 have H:=check85539 p.
 move/andP:H=>[H L85539].
 move/andP:H=>[H L85643].
 move/andP:H=>[H L85644].
 move/andP:H=>[H L85645].
 rename H into L85646.
 have V85646:=raw snap _ _ _ _ L85646.
 have V85645:=raw snap _ _ _ _ L85645.
 have V85644:=cat2 snap _ _ _ _ _ _ _ L85644 V85646 V85645.
 have V85643:=shift snap _ _ _ _ _ L85643 V85644.
 have V85539:=pad snap _ _ _ _ _ L85539 V85643.
 rewrite -format85539.
 exact V85539.
Qed.
Definition term85537 (b:bits) : bits := ((zeros 3++((extract 12 10 b)++(extract 9 7 b)))++zeros 55).
Lemma format85537 b : term85537 b=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sdsp b.
Proof. exact (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sdsp_value b). Qed.
Lemma check85537 p : hit (pick p 85642%num 84257%num) (ext 9 7 (pick p 83858%num 83813%num)) &&
 hit (pick p 85641%num 84256%num) (ext 12 10 (pick p 83858%num 83813%num)) &&
 hit (pick p 85640%num 84255%num) (bin Bcat (ref (pick p 85642%num 84257%num)) (ref (pick p 85641%num 84256%num))) &&
 hit (pick p 85639%num 84254%num) (bin Bcat (ref (pick p 85640%num 84255%num)) (num 3 (zeros 3))) &&
 hit (pick p 85537%num 84152%num) (bin Bcat (num 55 (zeros 55)) (ref (pick p 85639%num 84254%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Theorem payload85537 {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 good te (C.current_values state) (pick p 85537%num 84152%num) 64 (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sdsp (Store.acc (pick p 83858%num 83813%num) (C.current_values state))).
Proof.
 have H:=check85537 p.
 move/andP:H=>[H L85537].
 move/andP:H=>[H L85639].
 move/andP:H=>[H L85640].
 move/andP:H=>[H L85641].
 rename H into L85642.
 have V85642:=raw snap _ _ _ _ L85642.
 have V85641:=raw snap _ _ _ _ L85641.
 have V85640:=cat2 snap _ _ _ _ _ _ _ L85640 V85642 V85641.
 have V85639:=shift snap _ _ _ _ _ L85639 V85640.
 have V85537:=pad snap _ _ _ _ _ L85537 V85639.
 rewrite -format85537.
 exact V85537.
Qed.
Definition term85535 (b:bits) : bits := (((zeros 2++(extract 6 6 b))++((extract 12 10 b)++(extract 5 5 b)))++zeros 57).
Lemma format85535 b : term85535 b=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sw b.
Proof. exact (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sw_value b). Qed.
Lemma check85535 p : hit (pick p 85637%num 84252%num) (ext 5 5 (pick p 83858%num 83813%num)) &&
 hit (pick p 85636%num 84251%num) (ext 12 10 (pick p 83858%num 83813%num)) &&
 hit (pick p 85635%num 84250%num) (bin Bcat (ref (pick p 85637%num 84252%num)) (ref (pick p 85636%num 84251%num))) &&
 hit (pick p 85638%num 84253%num) (ext 6 6 (pick p 83858%num 83813%num)) &&
 hit (pick p 85634%num 84249%num) (bin Bcat (ref (pick p 85638%num 84253%num)) (num 2 (zeros 2))) &&
 hit (pick p 85633%num 84248%num) (bin Bcat (ref (pick p 85635%num 84250%num)) (ref (pick p 85634%num 84249%num))) &&
 hit (pick p 85535%num 84150%num) (bin Bcat (num 57 (zeros 57)) (ref (pick p 85633%num 84248%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Theorem payload85535 {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 good te (C.current_values state) (pick p 85535%num 84150%num) 64 (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sw (Store.acc (pick p 83858%num 83813%num) (C.current_values state))).
Proof.
 have H:=check85535 p.
 move/andP:H=>[H L85535].
 move/andP:H=>[H L85633].
 move/andP:H=>[H L85634].
 move/andP:H=>[H L85638].
 move/andP:H=>[H L85635].
 move/andP:H=>[H L85636].
 rename H into L85637.
 have V85637:=raw snap _ _ _ _ L85637.
 have V85636:=raw snap _ _ _ _ L85636.
 have V85635:=cat2 snap _ _ _ _ _ _ _ L85635 V85637 V85636.
 have V85638:=raw snap _ _ _ _ L85638.
 have V85634:=shift snap _ _ _ _ _ L85634 V85638.
 have V85633:=cat2 snap _ _ _ _ _ _ _ L85633 V85635 V85634.
 have V85535:=pad snap _ _ _ _ _ L85535 V85633.
 rewrite -format85535.
 exact V85535.
Qed.
Definition term85533 (b:bits) : bits := ((zeros 3++((extract 12 10 b)++(extract 6 5 b)))++zeros 56).
Lemma format85533 b : term85533 b=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sd b.
Proof. exact (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sd_value b). Qed.
Lemma check85533 p : hit (pick p 85632%num 84247%num) (ext 6 5 (pick p 83858%num 83813%num)) &&
 hit (pick p 85631%num 84246%num) (ext 12 10 (pick p 83858%num 83813%num)) &&
 hit (pick p 85630%num 84245%num) (bin Bcat (ref (pick p 85632%num 84247%num)) (ref (pick p 85631%num 84246%num))) &&
 hit (pick p 85629%num 84244%num) (bin Bcat (ref (pick p 85630%num 84245%num)) (num 3 (zeros 3))) &&
 hit (pick p 85533%num 84148%num) (bin Bcat (num 56 (zeros 56)) (ref (pick p 85629%num 84244%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Theorem payload85533 {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 good te (C.current_values state) (pick p 85533%num 84148%num) 64 (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_sd (Store.acc (pick p 83858%num 83813%num) (C.current_values state))).
Proof.
 have H:=check85533 p.
 move/andP:H=>[H L85533].
 move/andP:H=>[H L85629].
 move/andP:H=>[H L85630].
 move/andP:H=>[H L85631].
 rename H into L85632.
 have V85632:=raw snap _ _ _ _ L85632.
 have V85631:=raw snap _ _ _ _ L85631.
 have V85630:=cat2 snap _ _ _ _ _ _ _ L85630 V85632 V85631.
 have V85629:=shift snap _ _ _ _ _ L85629 V85630.
 have V85533:=pad snap _ _ _ _ _ L85533 V85629.
 rewrite -format85533.
 exact V85533.
Qed.
Definition term85529 (b:bits) : bits := ((zeros 3++((extract 12 10 b)++(extract 6 5 b)))++zeros 56).
Lemma format85529 b : term85529 b=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ld b.
Proof. exact (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ld_value b). Qed.
Lemma check85529 p : hit (pick p 85622%num 84237%num) (ext 6 5 (pick p 83858%num 83813%num)) &&
 hit (pick p 85621%num 84236%num) (ext 12 10 (pick p 83858%num 83813%num)) &&
 hit (pick p 85620%num 84235%num) (bin Bcat (ref (pick p 85622%num 84237%num)) (ref (pick p 85621%num 84236%num))) &&
 hit (pick p 85619%num 84234%num) (bin Bcat (ref (pick p 85620%num 84235%num)) (num 3 (zeros 3))) &&
 hit (pick p 85529%num 84144%num) (bin Bcat (num 56 (zeros 56)) (ref (pick p 85619%num 84234%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Theorem payload85529 {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 good te (C.current_values state) (pick p 85529%num 84144%num) 64 (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_ld (Store.acc (pick p 83858%num 83813%num) (C.current_values state))).
Proof.
 have H:=check85529 p.
 move/andP:H=>[H L85529].
 move/andP:H=>[H L85619].
 move/andP:H=>[H L85620].
 move/andP:H=>[H L85621].
 rename H into L85622.
 have V85622:=raw snap _ _ _ _ L85622.
 have V85621:=raw snap _ _ _ _ L85621.
 have V85620:=cat2 snap _ _ _ _ _ _ _ L85620 V85622 V85621.
 have V85619:=shift snap _ _ _ _ _ L85619 V85620.
 have V85529:=pad snap _ _ _ _ _ L85529 V85619.
 rewrite -format85529.
 exact V85529.
Qed.
Definition term85677 (b:bits) : bits := (((extract 11 7 b)++(extract 31 25 b))++(sign 52 (extract 0 0 (extract 11 11 ((extract 11 7 b)++(extract 31 25 b)))))).
Lemma format85677 b : term85677 b=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s b.
Proof. exact (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s_value b). Qed.
Lemma check85677 p : hit (pick p 85719%num 84334%num) (ext 31 25 (pick p 83858%num 83813%num)) &&
 hit (pick p 85718%num 84333%num) (ext 11 7 (pick p 83858%num 83813%num)) &&
 hit (pick p 85714%num 84329%num) (bin Bcat (ref (pick p 85719%num 84334%num)) (ref (pick p 85718%num 84333%num))) &&
 hit (pick p 85717%num 84332%num) (ext 11 11 (pick p 85714%num 84329%num)) &&
 hit (pick p 85716%num 84331%num) (ext 0 0 (pick p 85717%num 84332%num)) &&
 hit (pick p 85715%num 84330%num) (gate (ref (pick p 85716%num 84331%num)) (num 52 (ones 52)) (num 52 (zeros 52))) &&
 hit (pick p 85677%num 84292%num) (bin Bcat (ref (pick p 85715%num 84330%num)) (ref (pick p 85714%num 84329%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Theorem payload85677 {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 good te (C.current_values state) (pick p 85677%num 84292%num) 64 (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_s (Store.acc (pick p 83858%num 83813%num) (C.current_values state))).
Proof.
 have H:=check85677 p.
 move/andP:H=>[H L85677].
 move/andP:H=>[H L85715].
 move/andP:H=>[H L85716].
 move/andP:H=>[H L85717].
 move/andP:H=>[H L85714].
 move/andP:H=>[H L85718].
 rename H into L85719.
 have V85719:=raw snap _ _ _ _ L85719.
 have V85718:=raw snap _ _ _ _ L85718.
 have V85714:=cat2 snap _ _ _ _ _ _ _ L85714 V85719 V85718.
 have V85717:=slice snap _ _ _ _ _ _ L85717 V85714.
 have V85716:=slice snap _ _ _ _ _ _ L85716 V85717.
 have V85715:=extend snap _ _ _ _ _ L85715 V85716.
 have V85677:=cat2 snap _ _ _ _ _ _ _ L85677 V85715 V85714.
 rewrite -format85677.
 exact V85677.
Qed.
Definition term85679 (b:bits) : bits := ((extract 31 20 b)++(sign 52 (extract 0 0 (extract 11 11 (extract 31 20 b))))).
Lemma format85679 b : term85679 b=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i b.
Proof. exact (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i_value b). Qed.
Lemma check85679 p : hit (pick p 85720%num 84335%num) (ext 31 20 (pick p 83858%num 83813%num)) &&
 hit (pick p 85723%num 84338%num) (ext 11 11 (pick p 85720%num 84335%num)) &&
 hit (pick p 85722%num 84337%num) (ext 0 0 (pick p 85723%num 84338%num)) &&
 hit (pick p 85721%num 84336%num) (gate (ref (pick p 85722%num 84337%num)) (num 52 (ones 52)) (num 52 (zeros 52))) &&
 hit (pick p 85679%num 84294%num) (bin Bcat (ref (pick p 85721%num 84336%num)) (ref (pick p 85720%num 84335%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Theorem payload85679 {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 good te (C.current_values state) (pick p 85679%num 84294%num) 64 (DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i (Store.acc (pick p 83858%num 83813%num) (C.current_values state))).
Proof.
 have H:=check85679 p.
 move/andP:H=>[H L85679].
 move/andP:H=>[H L85721].
 move/andP:H=>[H L85722].
 move/andP:H=>[H L85723].
 rename H into L85720.
 have V85720:=raw snap _ _ _ _ L85720.
 have V85723:=slice snap _ _ _ _ _ _ L85723 V85720.
 have V85722:=slice snap _ _ _ _ _ _ L85722 V85723.
 have V85721:=extend snap _ _ _ _ _ L85721 V85722.
 have V85679:=cat2 snap _ _ _ _ _ _ _ L85679 V85721 V85720.
 rewrite -format85679.
 exact V85679.
Qed.
Definition all_words:=(@payload85541,@payload85539,@payload85537,@payload85535,@payload85533,@payload85529,@payload85677,@payload85679).
Print Assumptions all_words.
End MemoryPayloadWords.
