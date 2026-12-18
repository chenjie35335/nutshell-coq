From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import PCPortQueue CSRPortEventQueueRead.
Module CSRPortEventQueueBanks.
Import PCPortQueue.PCPortQueue CSRPortEventQueueRead.CSRPortEventQueueRead.
Import ActualFlatEdgeView ActualRegisterLane.
Module S:=CheckerSnapshot.CheckerSnapshot.
Export SharedCircuitAliases.ExportNodes.
Module G:=LoRFRegisterFacts.LoRFRegisterFacts.
Definition bank := (field * slot)%type.
Definition reg (b:bank) := lane b.1 b.2.
Definition width (b:bank) := bits_of b.1.
Definition clock (_:bank) := 60%num.
Definition rst (_:bank) := 2%num.
Definition initial (b:bank):=match b with
 (Flag0,A)=>874%num | (Flag0,B)=>709%num | (Flag0,D)=>544%num | (Flag0,E)=>379%num | (Flag1,A)=>877%num | (Flag1,B)=>712%num | (Flag1,D)=>547%num | (Flag1,E)=>382%num | (Flag2,A)=>880%num | (Flag2,B)=>715%num | (Flag2,D)=>550%num | (Flag2,E)=>385%num | (Flag3,A)=>883%num | (Flag3,B)=>718%num | (Flag3,D)=>553%num | (Flag3,E)=>388%num | (Flag4,A)=>886%num | (Flag4,B)=>721%num | (Flag4,D)=>556%num | (Flag4,E)=>391%num | (Flag5,A)=>889%num | (Flag5,B)=>724%num | (Flag5,D)=>559%num | (Flag5,E)=>394%num | (Flag6,A)=>892%num | (Flag6,B)=>727%num | (Flag6,D)=>562%num | (Flag6,E)=>397%num | (Flag7,A)=>895%num | (Flag7,B)=>730%num | (Flag7,D)=>565%num | (Flag7,E)=>400%num | (Flag8,A)=>898%num | (Flag8,B)=>733%num | (Flag8,D)=>568%num | (Flag8,E)=>403%num | (Flag9,A)=>901%num | (Flag9,B)=>736%num | (Flag9,D)=>571%num | (Flag9,E)=>406%num | (Flag10,A)=>904%num | (Flag10,B)=>739%num | (Flag10,D)=>574%num | (Flag10,E)=>409%num | (Flag11,A)=>907%num | (Flag11,B)=>742%num | (Flag11,D)=>577%num | (Flag11,E)=>412%num | (Flag12,A)=>910%num | (Flag12,B)=>745%num | (Flag12,D)=>580%num | (Flag12,E)=>415%num | (Flag13,A)=>913%num | (Flag13,B)=>748%num | (Flag13,D)=>583%num | (Flag13,E)=>418%num | (Flag14,A)=>916%num | (Flag14,B)=>751%num | (Flag14,D)=>586%num | (Flag14,E)=>421%num | (Flag15,A)=>919%num | (Flag15,B)=>754%num | (Flag15,D)=>589%num | (Flag15,E)=>424%num | (Flag16,A)=>922%num | (Flag16,B)=>757%num | (Flag16,D)=>592%num | (Flag16,E)=>427%num | (Flag17,A)=>925%num | (Flag17,B)=>760%num | (Flag17,D)=>595%num | (Flag17,E)=>430%num | (Flag18,A)=>928%num | (Flag18,B)=>763%num | (Flag18,D)=>598%num | (Flag18,E)=>433%num | (Flag19,A)=>931%num | (Flag19,B)=>766%num | (Flag19,D)=>601%num | (Flag19,E)=>436%num | (Flag20,A)=>934%num | (Flag20,B)=>769%num | (Flag20,D)=>604%num | (Flag20,E)=>439%num | (Flag22,A)=>940%num | (Flag22,B)=>775%num | (Flag22,D)=>610%num | (Flag22,E)=>445%num | (Flag24,A)=>946%num | (Flag24,B)=>781%num | (Flag24,D)=>616%num | (Flag24,E)=>451%num | (Flag25,A)=>949%num | (Flag25,B)=>784%num | (Flag25,D)=>619%num | (Flag25,E)=>454%num | (Flag26,A)=>952%num | (Flag26,B)=>787%num | (Flag26,D)=>622%num | (Flag26,E)=>457%num | (Flag27,A)=>955%num | (Flag27,B)=>790%num | (Flag27,D)=>625%num | (Flag27,E)=>460%num end.
Definition data (b:bank):=match b with
 (Flag0,A)=>873%num | (Flag0,B)=>708%num | (Flag0,D)=>543%num | (Flag0,E)=>378%num | (Flag1,A)=>876%num | (Flag1,B)=>711%num | (Flag1,D)=>546%num | (Flag1,E)=>381%num | (Flag2,A)=>879%num | (Flag2,B)=>714%num | (Flag2,D)=>549%num | (Flag2,E)=>384%num | (Flag3,A)=>882%num | (Flag3,B)=>717%num | (Flag3,D)=>552%num | (Flag3,E)=>387%num | (Flag4,A)=>885%num | (Flag4,B)=>720%num | (Flag4,D)=>555%num | (Flag4,E)=>390%num | (Flag5,A)=>888%num | (Flag5,B)=>723%num | (Flag5,D)=>558%num | (Flag5,E)=>393%num | (Flag6,A)=>891%num | (Flag6,B)=>726%num | (Flag6,D)=>561%num | (Flag6,E)=>396%num | (Flag7,A)=>894%num | (Flag7,B)=>729%num | (Flag7,D)=>564%num | (Flag7,E)=>399%num | (Flag8,A)=>897%num | (Flag8,B)=>732%num | (Flag8,D)=>567%num | (Flag8,E)=>402%num | (Flag9,A)=>900%num | (Flag9,B)=>735%num | (Flag9,D)=>570%num | (Flag9,E)=>405%num | (Flag10,A)=>903%num | (Flag10,B)=>738%num | (Flag10,D)=>573%num | (Flag10,E)=>408%num | (Flag11,A)=>906%num | (Flag11,B)=>741%num | (Flag11,D)=>576%num | (Flag11,E)=>411%num | (Flag12,A)=>909%num | (Flag12,B)=>744%num | (Flag12,D)=>579%num | (Flag12,E)=>414%num | (Flag13,A)=>912%num | (Flag13,B)=>747%num | (Flag13,D)=>582%num | (Flag13,E)=>417%num | (Flag14,A)=>915%num | (Flag14,B)=>750%num | (Flag14,D)=>585%num | (Flag14,E)=>420%num | (Flag15,A)=>918%num | (Flag15,B)=>753%num | (Flag15,D)=>588%num | (Flag15,E)=>423%num | (Flag16,A)=>921%num | (Flag16,B)=>756%num | (Flag16,D)=>591%num | (Flag16,E)=>426%num | (Flag17,A)=>924%num | (Flag17,B)=>759%num | (Flag17,D)=>594%num | (Flag17,E)=>429%num | (Flag18,A)=>927%num | (Flag18,B)=>762%num | (Flag18,D)=>597%num | (Flag18,E)=>432%num | (Flag19,A)=>930%num | (Flag19,B)=>765%num | (Flag19,D)=>600%num | (Flag19,E)=>435%num | (Flag20,A)=>933%num | (Flag20,B)=>768%num | (Flag20,D)=>603%num | (Flag20,E)=>438%num | (Flag22,A)=>939%num | (Flag22,B)=>774%num | (Flag22,D)=>609%num | (Flag22,E)=>444%num | (Flag24,A)=>945%num | (Flag24,B)=>780%num | (Flag24,D)=>615%num | (Flag24,E)=>450%num | (Flag25,A)=>948%num | (Flag25,B)=>783%num | (Flag25,D)=>618%num | (Flag25,E)=>453%num | (Flag26,A)=>951%num | (Flag26,B)=>786%num | (Flag26,D)=>621%num | (Flag26,E)=>456%num | (Flag27,A)=>954%num | (Flag27,B)=>789%num | (Flag27,D)=>624%num | (Flag27,E)=>459%num end.
Definition decl (b:bank):=match b with
 (Flag0,A)=>99634 | (Flag0,B)=>99689 | (Flag0,D)=>99744 | (Flag0,E)=>99799 | (Flag1,A)=>99633 | (Flag1,B)=>99688 | (Flag1,D)=>99743 | (Flag1,E)=>99798 | (Flag2,A)=>99632 | (Flag2,B)=>99687 | (Flag2,D)=>99742 | (Flag2,E)=>99797 | (Flag3,A)=>99631 | (Flag3,B)=>99686 | (Flag3,D)=>99741 | (Flag3,E)=>99796 | (Flag4,A)=>99630 | (Flag4,B)=>99685 | (Flag4,D)=>99740 | (Flag4,E)=>99795 | (Flag5,A)=>99629 | (Flag5,B)=>99684 | (Flag5,D)=>99739 | (Flag5,E)=>99794 | (Flag6,A)=>99628 | (Flag6,B)=>99683 | (Flag6,D)=>99738 | (Flag6,E)=>99793 | (Flag7,A)=>99627 | (Flag7,B)=>99682 | (Flag7,D)=>99737 | (Flag7,E)=>99792 | (Flag8,A)=>99626 | (Flag8,B)=>99681 | (Flag8,D)=>99736 | (Flag8,E)=>99791 | (Flag9,A)=>99625 | (Flag9,B)=>99680 | (Flag9,D)=>99735 | (Flag9,E)=>99790 | (Flag10,A)=>99624 | (Flag10,B)=>99679 | (Flag10,D)=>99734 | (Flag10,E)=>99789 | (Flag11,A)=>99623 | (Flag11,B)=>99678 | (Flag11,D)=>99733 | (Flag11,E)=>99788 | (Flag12,A)=>99622 | (Flag12,B)=>99677 | (Flag12,D)=>99732 | (Flag12,E)=>99787 | (Flag13,A)=>99621 | (Flag13,B)=>99676 | (Flag13,D)=>99731 | (Flag13,E)=>99786 | (Flag14,A)=>99620 | (Flag14,B)=>99675 | (Flag14,D)=>99730 | (Flag14,E)=>99785 | (Flag15,A)=>99619 | (Flag15,B)=>99674 | (Flag15,D)=>99729 | (Flag15,E)=>99784 | (Flag16,A)=>99618 | (Flag16,B)=>99673 | (Flag16,D)=>99728 | (Flag16,E)=>99783 | (Flag17,A)=>99617 | (Flag17,B)=>99672 | (Flag17,D)=>99727 | (Flag17,E)=>99782 | (Flag18,A)=>99616 | (Flag18,B)=>99671 | (Flag18,D)=>99726 | (Flag18,E)=>99781 | (Flag19,A)=>99615 | (Flag19,B)=>99670 | (Flag19,D)=>99725 | (Flag19,E)=>99780 | (Flag20,A)=>99614 | (Flag20,B)=>99669 | (Flag20,D)=>99724 | (Flag20,E)=>99779 | (Flag22,A)=>99612 | (Flag22,B)=>99667 | (Flag22,D)=>99722 | (Flag22,E)=>99777 | (Flag24,A)=>99610 | (Flag24,B)=>99665 | (Flag24,D)=>99720 | (Flag24,E)=>99775 | (Flag25,A)=>99609 | (Flag25,B)=>99664 | (Flag25,D)=>99719 | (Flag25,E)=>99774 | (Flag26,A)=>99608 | (Flag26,B)=>99663 | (Flag26,D)=>99718 | (Flag26,E)=>99773 | (Flag27,A)=>99607 | (Flag27,B)=>99662 | (Flag27,D)=>99717 | (Flag27,E)=>99772 end.
Definition drive (b:bank):=match b with
 (Flag0,A)=>102529 | (Flag0,B)=>102584 | (Flag0,D)=>102639 | (Flag0,E)=>102694 | (Flag1,A)=>102528 | (Flag1,B)=>102583 | (Flag1,D)=>102638 | (Flag1,E)=>102693 | (Flag2,A)=>102527 | (Flag2,B)=>102582 | (Flag2,D)=>102637 | (Flag2,E)=>102692 | (Flag3,A)=>102526 | (Flag3,B)=>102581 | (Flag3,D)=>102636 | (Flag3,E)=>102691 | (Flag4,A)=>102525 | (Flag4,B)=>102580 | (Flag4,D)=>102635 | (Flag4,E)=>102690 | (Flag5,A)=>102524 | (Flag5,B)=>102579 | (Flag5,D)=>102634 | (Flag5,E)=>102689 | (Flag6,A)=>102523 | (Flag6,B)=>102578 | (Flag6,D)=>102633 | (Flag6,E)=>102688 | (Flag7,A)=>102522 | (Flag7,B)=>102577 | (Flag7,D)=>102632 | (Flag7,E)=>102687 | (Flag8,A)=>102521 | (Flag8,B)=>102576 | (Flag8,D)=>102631 | (Flag8,E)=>102686 | (Flag9,A)=>102520 | (Flag9,B)=>102575 | (Flag9,D)=>102630 | (Flag9,E)=>102685 | (Flag10,A)=>102519 | (Flag10,B)=>102574 | (Flag10,D)=>102629 | (Flag10,E)=>102684 | (Flag11,A)=>102518 | (Flag11,B)=>102573 | (Flag11,D)=>102628 | (Flag11,E)=>102683 | (Flag12,A)=>102517 | (Flag12,B)=>102572 | (Flag12,D)=>102627 | (Flag12,E)=>102682 | (Flag13,A)=>102516 | (Flag13,B)=>102571 | (Flag13,D)=>102626 | (Flag13,E)=>102681 | (Flag14,A)=>102515 | (Flag14,B)=>102570 | (Flag14,D)=>102625 | (Flag14,E)=>102680 | (Flag15,A)=>102514 | (Flag15,B)=>102569 | (Flag15,D)=>102624 | (Flag15,E)=>102679 | (Flag16,A)=>102513 | (Flag16,B)=>102568 | (Flag16,D)=>102623 | (Flag16,E)=>102678 | (Flag17,A)=>102512 | (Flag17,B)=>102567 | (Flag17,D)=>102622 | (Flag17,E)=>102677 | (Flag18,A)=>102511 | (Flag18,B)=>102566 | (Flag18,D)=>102621 | (Flag18,E)=>102676 | (Flag19,A)=>102510 | (Flag19,B)=>102565 | (Flag19,D)=>102620 | (Flag19,E)=>102675 | (Flag20,A)=>102509 | (Flag20,B)=>102564 | (Flag20,D)=>102619 | (Flag20,E)=>102674 | (Flag22,A)=>102507 | (Flag22,B)=>102562 | (Flag22,D)=>102617 | (Flag22,E)=>102672 | (Flag24,A)=>102505 | (Flag24,B)=>102560 | (Flag24,D)=>102615 | (Flag24,E)=>102670 | (Flag25,A)=>102504 | (Flag25,B)=>102559 | (Flag25,D)=>102614 | (Flag25,E)=>102669 | (Flag26,A)=>102503 | (Flag26,B)=>102558 | (Flag26,D)=>102613 | (Flag26,E)=>102668 | (Flag27,A)=>102502 | (Flag27,B)=>102557 | (Flag27,D)=>102612 | (Flag27,E)=>102667 end.
Definition ref v:=@Eref VarOrder.T v.
Definition body b := @Emux VarOrder.T (ref (rst b)) (ref (initial b)) (ref (data b)).
Definition banks:=[::(Flag0,A);(Flag0,B);(Flag0,D);(Flag0,E);(Flag1,A);(Flag1,B);(Flag1,D);(Flag1,E);(Flag2,A);(Flag2,B);(Flag2,D);(Flag2,E);(Flag3,A);(Flag3,B);(Flag3,D);(Flag3,E);(Flag4,A);(Flag4,B);(Flag4,D);(Flag4,E);(Flag5,A);(Flag5,B);(Flag5,D);(Flag5,E);(Flag6,A);(Flag6,B);(Flag6,D);(Flag6,E);(Flag7,A);(Flag7,B);(Flag7,D);(Flag7,E);(Flag8,A);(Flag8,B);(Flag8,D);(Flag8,E);(Flag9,A);(Flag9,B);(Flag9,D);(Flag9,E);(Flag10,A);(Flag10,B);(Flag10,D);(Flag10,E);(Flag11,A);(Flag11,B);(Flag11,D);(Flag11,E);(Flag12,A);(Flag12,B);(Flag12,D);(Flag12,E);(Flag13,A);(Flag13,B);(Flag13,D);(Flag13,E);(Flag14,A);(Flag14,B);(Flag14,D);(Flag14,E);(Flag15,A);(Flag15,B);(Flag15,D);(Flag15,E);(Flag16,A);(Flag16,B);(Flag16,D);(Flag16,E);(Flag17,A);(Flag17,B);(Flag17,D);(Flag17,E);(Flag18,A);(Flag18,B);(Flag18,D);(Flag18,E);(Flag19,A);(Flag19,B);(Flag19,D);(Flag19,E);(Flag20,A);(Flag20,B);(Flag20,D);(Flag20,E);(Flag22,A);(Flag22,B);(Flag22,D);(Flag22,E);(Flag24,A);(Flag24,B);(Flag24,D);(Flag24,E);(Flag25,A);(Flag25,B);(Flag25,D);(Flag25,E);(Flag26,A);(Flag26,B);(Flag26,D);(Flag26,E);(Flag27,A);(Flag27,B);(Flag27,D);(Flag27,E)].
Lemma listed b : List.In b banks.
Proof. destruct b as [z f];destruct z,f.
 - do 0 right;by left.
 - do 1 right;by left.
 - do 2 right;by left.
 - do 3 right;by left.
 - do 4 right;by left.
 - do 5 right;by left.
 - do 6 right;by left.
 - do 7 right;by left.
 - do 8 right;by left.
 - do 9 right;by left.
 - do 10 right;by left.
 - do 11 right;by left.
 - do 12 right;by left.
 - do 13 right;by left.
 - do 14 right;by left.
 - do 15 right;by left.
 - do 16 right;by left.
 - do 17 right;by left.
 - do 18 right;by left.
 - do 19 right;by left.
 - do 20 right;by left.
 - do 21 right;by left.
 - do 22 right;by left.
 - do 23 right;by left.
 - do 24 right;by left.
 - do 25 right;by left.
 - do 26 right;by left.
 - do 27 right;by left.
 - do 28 right;by left.
 - do 29 right;by left.
 - do 30 right;by left.
 - do 31 right;by left.
 - do 32 right;by left.
 - do 33 right;by left.
 - do 34 right;by left.
 - do 35 right;by left.
 - do 36 right;by left.
 - do 37 right;by left.
 - do 38 right;by left.
 - do 39 right;by left.
 - do 40 right;by left.
 - do 41 right;by left.
 - do 42 right;by left.
 - do 43 right;by left.
 - do 44 right;by left.
 - do 45 right;by left.
 - do 46 right;by left.
 - do 47 right;by left.
 - do 48 right;by left.
 - do 49 right;by left.
 - do 50 right;by left.
 - do 51 right;by left.
 - do 52 right;by left.
 - do 53 right;by left.
 - do 54 right;by left.
 - do 55 right;by left.
 - do 56 right;by left.
 - do 57 right;by left.
 - do 58 right;by left.
 - do 59 right;by left.
 - do 60 right;by left.
 - do 61 right;by left.
 - do 62 right;by left.
 - do 63 right;by left.
 - do 64 right;by left.
 - do 65 right;by left.
 - do 66 right;by left.
 - do 67 right;by left.
 - do 68 right;by left.
 - do 69 right;by left.
 - do 70 right;by left.
 - do 71 right;by left.
 - do 72 right;by left.
 - do 73 right;by left.
 - do 74 right;by left.
 - do 75 right;by left.
 - do 76 right;by left.
 - do 77 right;by left.
 - do 78 right;by left.
 - do 79 right;by left.
 - do 80 right;by left.
 - do 81 right;by left.
 - do 82 right;by left.
 - do 83 right;by left.
 - do 84 right;by left.
 - do 85 right;by left.
 - do 86 right;by left.
 - do 87 right;by left.
 - do 88 right;by left.
 - do 89 right;by left.
 - do 90 right;by left.
 - do 91 right;by left.
 - do 92 right;by left.
 - do 93 right;by left.
 - do 94 right;by left.
 - do 95 right;by left.
 - do 96 right;by left.
 - do 97 right;by left.
 - do 98 right;by left.
 - do 99 right;by left.
 - do 100 right;by left.
 - do 101 right;by left.
 - do 102 right;by left.
 - do 103 right;by left.
Qed.
Definition before i := take i lo_module_0_stmts.
Definition after i := drop i.+1 lo_module_0_stmts.
Lemma declarations : map (fun b=>nth (@Sskip VarOrder.T) lo_module_0_stmts (decl b)) banks =
 map (fun b=>@Sreg VarOrder.T (G.inactive_self_register (reg b) (width b) (clock b))) banks.
Proof. vm_compute. reflexivity. Qed.
Lemma drivers : map (fun b=>nth (@Sskip VarOrder.T) lo_module_0_stmts (drive b)) banks =
 map (fun b=>@Sfcnct VarOrder.T (reg b) (body b)) banks.
Proof. vm_compute. reflexivity. Qed.
Definition valid ss (regs:seq VarOrder.T) pending n b :=
 (decl b < n) && ((drive b < n) && ((reg b \in regs) &&
 (all (G.reg_outside (reg b)) (take (decl b) ss) &&
 (all (G.reg_outside (reg b)) (drop (decl b).+1 ss) &&
 (all (register_outside (reg b)) (drop (drive b).+1 ss) &&
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (reg b)) pending))))).
Lemma checked : all (valid lo_module_0_stmts (C.reg_ids lo_module_0_stmts) nut_pending (size lo_module_0_stmts)) banks.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp.
Lemma mapped (A B:Type) (f g:A->B) xs : map f xs = map g xs ->
 forall b, List.In b xs -> f b = g b.
Proof.
 elim: xs => [|x xs IH] Eq b; first by move=> [].
 injection Eq => Tail Head. move=> [<-|M]; first exact Head. exact (IH Tail b M).
Qed.
Lemma declared b : lo_module_0_stmts = before (decl b) ++
 @Sreg VarOrder.T (G.inactive_self_register (reg b) (width b) (clock b))::after (decl b).
Proof.
 have /andP [B _] := N.all_list_member _ _ _ _ checked (listed b).
 have A := mapped _ _ _ _ _ declarations b (listed b).
 rewrite (G.nth_split _ (@Sskip VarOrder.T) _ _ B) A. reflexivity.
Qed.
Lemma driven b : lo_module_0_stmts = before (drive b) ++
 @Sfcnct VarOrder.T (reg b) (body b)::after (drive b).
Proof.
 have /andP [_ /andP[B _]] := N.all_list_member _ _ _ _ checked (listed b).
 have A := mapped _ _ _ _ _ drivers b (listed b).
 rewrite (G.nth_split _ (@Sskip VarOrder.T) _ _ B) A. reflexivity.
Qed.
Section Runtime.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states).
Lemma next b :
 TE.vtyp (initial b) (view_types v) = Fuint (width b) ->
 TE.vtyp (data b) (view_types v) = Fuint (width b) ->
 Store.acc (reg b) (C.next_registers (view_state v)) =
 C.fit (Fuint (width b)) (if is_zero (Store.acc (rst b) (lane_store v))
 then Store.acc (data b) (lane_store v) else Store.acc (initial b) (lane_store v)).
Proof.
 move=> I D.
 have /andP[_ /andP[_ /andP[M /andP[P /andP[Q /andP[R _]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 have [word [Ev Eq]]:=lane_driver_value v _ _ _ _ _ _ _ _ (declared b) (driven b) M P Q R.
 rewrite (F.invalid_free_value (body b) choices phase [::] (F.ConnectionBody (reg b))
   (lane_store v) (view_types v) Logic.eq_refl) in Ev.
 rewrite Eq -(Some_inj Ev). unfold body,ref.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
   !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 cbn [LoFirrtl.type_of_fexpr]. rewrite I D ?Nat.max_id ?maxnn ?subnn ?zext0. by case: (is_zero _).
Qed.
Lemma carry b prior : C.state_at [::] previous = Some prior ->
 Store.acc (reg b) (lane_store v) = Store.acc (reg b) (C.next_registers prior).
Proof.
 move=> Root. have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 exact (lane_current_carry v _ _ _ _ _ prior Root (declared b) Q Frame).
Qed.
End Runtime.
End CSRPortEventQueueBanks.
