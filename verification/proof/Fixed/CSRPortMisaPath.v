From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CheckerRows.
From NutFixed Require Import CSRPortIRQCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CSRPortIRQPorts CSRPortIRQMasks CSRPortIRQPolicy.
Module CSRPortMisaPath.
Import CSRPortData.CSRPortData CSRPortIRQWriteCones CSRPortIRQPorts.CSRPortIRQPorts.
Lemma held choices phase te s v c x y a :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s v
 (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T x) (@Eref VarOrder.T y)) ->
 wire te s x a -> wire te s y a -> wire te s v a.
Proof.
 move=> Eq X Y. have H:=select choices phase te s v c x y _ _ Eq X Y.
 by rewrite /choose in H;case:(active s c) H.
Qed.
Lemma static choices phase te s v c x y a :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s v
 (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T x) (@Eref VarOrder.T y)) ->
 TE.vtyp x te = Fuint 64 -> wire te s y a -> active s c=false -> wire te s v a.
Proof.
 move=> Eq Tx [Ty Y] No. have [T A] := CSRZero.CSRZero.node choices phase [::] te s _ _ Eq Logic.eq_refl.
 have E : LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T x)
   (@Eref VarOrder.T y)) s te = choose s c (Store.acc x s) (Store.acc y s).
 { unfold LoCircuit.LoCircuit.value. simpl. rewrite Tx Ty. by rewrite /choose /active /= !zext0. }
 rewrite E /choose No Y in A. cbn [LoFirrtl.type_of_fexpr] in T,A. rewrite Tx Ty in T,A.
 split; first exact T. change (Store.acc v s = norm (norm a)) in A. by rewrite twice in A.
Qed.
Theorem paths choices phase te s :
 equations choices phase te s misa_slice -> widths te misa_widths ->
 TE.vtyp (11521%num) te = Fuint 64 ->
 Store.acc (11521%num) s = norm (Store.acc (11521%num) s) ->
 active s 10430%num=false -> CSRPortIRQMasks.CSRPortIRQMasks.misa_effects s ->
 wire te s 20533%num (Store.acc 11521%num s) /\
 wire te s 12071%num misa_reset /\ wire te s 12070%num (Store.acc 11521%num s).
Proof.
 move=> E T Tr R No [A [B [C0 [D [F [G _]]]]]].
 have H11521 : wire te s (11521%num) (Store.acc (11521%num) s) := conj Tr R.
 destruct T as [T9898 T].
 destruct T as [T9524 T].
 destruct T as [T8158 T].
 destruct T as [T8846 T].
 destruct T as [T76340 T].
 destruct T as [T10559 T].
 destruct T as [T12583 T].
 destruct T as [T41659 T].
 destruct T as [T41665 T].
 destruct T as [T41670 T].
 destruct T as [T41676 T].
 destruct T as [T41682 T].
 destruct T as [T41703 T].
 destruct T as [T11522 T].
 destruct T as [T10388 T].
 destruct T as [T79105 T].
 destruct E as [E76911 E].
 destruct E as [E76340 E].
 destruct E as [E8846 E].
 destruct E as [E8157 E].
 destruct E as [E8158 E].
 destruct E as [E9523 E].
 destruct E as [E9524 E].
 destruct E as [E9898 E].
 destruct E as [E41659 E].
 destruct E as [E41665 E].
 destruct E as [E41670 E].
 destruct E as [E41676 E].
 destruct E as [E41682 E].
 destruct E as [E41703 E].
 destruct E as [E11522 E].
 destruct E as [E20533 E].
 destruct E as [E41685 E].
 destruct E as [E41684 E].
 destruct E as [E41683 E].
 destruct E as [E41677 E].
 destruct E as [E41681 E].
 destruct E as [E41680 E].
 destruct E as [E41679 E].
 destruct E as [E41678 E].
 destruct E as [E41671 E].
 destruct E as [E41675 E].
 destruct E as [E41674 E].
 destruct E as [E41673 E].
 destruct E as [E41672 E].
 destruct E as [E41666 E].
 destruct E as [E41669 E].
 destruct E as [E41668 E].
 destruct E as [E41667 E].
 destruct E as [E41660 E].
 destruct E as [E41664 E].
 destruct E as [E41663 E].
 destruct E as [E41662 E].
 destruct E as [E41661 E].
 destruct E as [E41654 E].
 destruct E as [E41658 E].
 destruct E as [E41657 E].
 destruct E as [E41656 E].
 destruct E as [E41655 E].
 destruct E as [E41653 E].
 destruct E as [E41652 E].
 destruct E as [E13764 E].
 destruct E as [E12583 E].
 destruct E as [E10559 E].
 destruct E as [E10024 E].
 destruct E as [E13503 E].
 destruct E as [E13514 E].
 destruct E as [E13513 E].
 destruct E as [E13512 E].
 destruct E as [E13511 E].
 destruct E as [E13510 E].
 destruct E as [E13509 E].
 destruct E as [E13508 E].
 destruct E as [E13507 E].
 destruct E as [E13506 E].
 destruct E as [E13505 E].
 destruct E as [E13504 E].
 destruct E as [E13502 E].
 destruct E as [E13487 E].
 destruct E as [E13486 E].
 destruct E as [E13485 E].
 destruct E as [E12071 E].
 destruct E as [E10388 E].
 destruct E as [E12070 E].
 destruct E as [E79105 E].
 destruct E as [E76671 E].
 destruct E as [E79513 E].
 destruct E as [E79524 E].
 destruct E as [E79523 E].
 destruct E as [E79522 E].
 destruct E as [E79521 E].
 destruct E as [E79520 E].
 destruct E as [E79519 E].
 destruct E as [E79518 E].
 destruct E as [E79517 E].
 destruct E as [E79516 E].
 destruct E as [E79515 E].
 destruct E as [E79514 E].
 destruct E as [E79512 E].
 destruct E as [E76672 E].
 have H41659 := leaf choices phase te s (41659%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41699%num)) (@Eref VarOrder.T (41698%num))) E41659 T41659.
 have H41665 := leaf choices phase te s (41665%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41696%num)) (@Eref VarOrder.T (41695%num))) E41665 T41665.
 have H41670 := leaf choices phase te s (41670%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41693%num)) (@Eref VarOrder.T (41692%num))) E41670 T41670.
 have H41676 := leaf choices phase te s (41676%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41690%num)) (@Eref VarOrder.T (41689%num))) E41676 T41676.
 have H41682 := leaf choices phase te s (41682%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41687%num)) (@Eref VarOrder.T (41686%num))) E41682 T41682.
 have H41703 := leaf choices phase te s (41703%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41705%num)) (@Eref VarOrder.T (41704%num))) E41703 T41703.
 have H11522 := connect choices phase te s (11522%num) (11521%num) _ E11522 T11522 H11521.
 have H20533 := alias choices phase te s (20533%num) (11522%num) _ E20533 H11522.
 rewrite A (proj2 H20533) CSRPortIRQPolicy.CSRPortIRQPolicy.no_write -R in H41659.
 rewrite B (proj2 H20533) CSRPortIRQPolicy.CSRPortIRQPolicy.no_write -R in H41665.
 rewrite C0 (proj2 H20533) CSRPortIRQPolicy.CSRPortIRQPolicy.no_write -R in H41670.
 rewrite D (proj2 H20533) CSRPortIRQPolicy.CSRPortIRQPolicy.no_write -R in H41676.
 rewrite F (proj2 H20533) CSRPortIRQPolicy.CSRPortIRQPolicy.no_write -R in H41682.
 rewrite G (proj2 H20533) CSRPortIRQPolicy.CSRPortIRQPolicy.no_write -R in H41703.
 have H41685:=held choices phase te s 41685%num 41651%num 41703%num 20533%num _ E41685 H41703 H20533.
 have H41684:=held choices phase te s 41684%num 30706%num 41685%num 20533%num _ E41684 H41685 H20533.
 have H41683:=held choices phase te s 41683%num 30666%num 41684%num 20533%num _ E41683 H41684 H20533.
 have H41677:=held choices phase te s 41677%num 30588%num 41683%num 20533%num _ E41677 H41683 H20533.
 have H41681:=held choices phase te s 41681%num 29325%num 41682%num 41677%num _ E41681 H41682 H41677.
 have H41680:=held choices phase te s 41680%num 28545%num 41681%num 41677%num _ E41680 H41681 H41677.
 have H41679:=held choices phase te s 41679%num 28538%num 41680%num 41677%num _ E41679 H41680 H41677.
 have H41678:=held choices phase te s 41678%num 28500%num 41679%num 41677%num _ E41678 H41679 H41677.
 have H41671:=held choices phase te s 41671%num 28418%num 41678%num 41677%num _ E41671 H41678 H41677.
 have H41675:=held choices phase te s 41675%num 27155%num 41676%num 41671%num _ E41675 H41676 H41671.
 have H41674:=held choices phase te s 41674%num 26375%num 41675%num 41671%num _ E41674 H41675 H41671.
 have H41673:=held choices phase te s 41673%num 26368%num 41674%num 41671%num _ E41673 H41674 H41671.
 have H41672:=held choices phase te s 41672%num 26329%num 41673%num 41671%num _ E41672 H41673 H41671.
 have H41666:=held choices phase te s 41666%num 26247%num 41672%num 41671%num _ E41666 H41672 H41671.
 have H41669:=held choices phase te s 41669%num 24950%num 41670%num 41666%num _ E41669 H41670 H41666.
 have H41668:=held choices phase te s 41668%num 24168%num 41669%num 41666%num _ E41668 H41669 H41666.
 have H41667:=held choices phase te s 41667%num 24129%num 41668%num 41666%num _ E41667 H41668 H41666.
 have H41660:=held choices phase te s 41660%num 24051%num 41667%num 41666%num _ E41660 H41667 H41666.
 have H41664:=held choices phase te s 41664%num 22788%num 41665%num 41660%num _ E41664 H41665 H41660.
 have H41663:=held choices phase te s 41663%num 22008%num 41664%num 41660%num _ E41663 H41664 H41660.
 have H41662:=held choices phase te s 41662%num 22003%num 41663%num 41660%num _ E41662 H41663 H41660.
 have H41661:=held choices phase te s 41661%num 21965%num 41662%num 41660%num _ E41661 H41662 H41660.
 have H41654:=held choices phase te s 41654%num 21887%num 41661%num 41660%num _ E41654 H41661 H41660.
 have H41658:=held choices phase te s 41658%num 20456%num 41659%num 41654%num _ E41658 H41659 H41654.
 have H41657:=held choices phase te s 41657%num 19676%num 41658%num 41654%num _ E41657 H41658 H41654.
 have H41656:=held choices phase te s 41656%num 19670%num 41657%num 41654%num _ E41656 H41657 H41654.
 have H41655:=held choices phase te s 41655%num 19631%num 41656%num 41654%num _ E41655 H41656 H41654.
 have H41653:=held choices phase te s 41653%num 19553%num 41655%num 41654%num _ E41653 H41655 H41654.
 have H41652:=held choices phase te s 41652%num 11610%num 41653%num 20533%num _ E41652 H41653 H20533.
 have H13764 := alias choices phase te s (13764%num) (41652%num) _ E13764 H41652.
 have H12583 := connect choices phase te s (12583%num) (13764%num) _ E12583 T12583 H13764.
 have [CT13503 CV13503] := CSRZero.CSRZero.node choices phase [::] te s (13503%num) _ E13503 Logic.eq_refl.
 change (TE.vtyp (13503%num) te = Fuint 64) in CT13503.
 change ((Store.acc (13503%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV13503.
 have [CT13514 CV13514] := CSRZero.CSRZero.node choices phase [::] te s (13514%num) _ E13514 Logic.eq_refl.
 change (TE.vtyp (13514%num) te = Fuint 1) in CT13514.
 change ((Store.acc (13514%num) s) = [::true]) in CV13514.
 have [CT13513 CV13513] := CSRZero.CSRZero.node choices phase [::] te s (13513%num) _ E13513 Logic.eq_refl.
 rewrite value_binary in CV13513. cbn [LoFirrtl.type_of_fexpr] in CT13513,CV13513.
 rewrite CT13514 in CT13513,CV13513.
 rewrite !value_ref CV13514 in CV13513.
 change (TE.vtyp (13513%num) te = Fuint 1) in CT13513.
 change ((Store.acc (13513%num) s) = [::true]) in CV13513.
 have [CT13512 CV13512] := CSRZero.CSRZero.node choices phase [::] te s (13512%num) _ E13512 Logic.eq_refl.
 change (TE.vtyp (13512%num) te = Fuint 9) in CT13512.
 change ((Store.acc (13512%num) s) = [::false;false;false;false;false;false;false;false;true]) in CV13512.
 have [CT13511 CV13511] := CSRZero.CSRZero.node choices phase [::] te s (13511%num) _ E13511 Logic.eq_refl.
 rewrite value_binary in CV13511. cbn [LoFirrtl.type_of_fexpr] in CT13511,CV13511.
 rewrite CT13513 CT13512 in CT13511,CV13511.
 rewrite !value_ref CV13513 CV13512 in CV13511.
 change (TE.vtyp (13511%num) te = Fuint 9) in CT13511.
 change ((Store.acc (13511%num) s) = [::true;false;false;false;false;false;false;false;true]) in CV13511.
 have [CT13510 CV13510] := CSRZero.CSRZero.node choices phase [::] te s (13510%num) _ E13510 Logic.eq_refl.
 change (TE.vtyp (13510%num) te = Fuint 13) in CT13510.
 change ((Store.acc (13510%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV13510.
 have [CT13509 CV13509] := CSRZero.CSRZero.node choices phase [::] te s (13509%num) _ E13509 Logic.eq_refl.
 rewrite value_binary in CV13509. cbn [LoFirrtl.type_of_fexpr] in CT13509,CV13509.
 rewrite CT13511 CT13510 in CT13509,CV13509.
 rewrite !value_ref CV13511 CV13510 in CV13509.
 change (TE.vtyp (13509%num) te = Fuint 13) in CT13509.
 change ((Store.acc (13509%num) s) = [::true;false;false;false;false;false;false;false;true;false;false;false;true]) in CV13509.
 have [CT13508 CV13508] := CSRZero.CSRZero.node choices phase [::] te s (13508%num) _ E13508 Logic.eq_refl.
 change (TE.vtyp (13508%num) te = Fuint 3) in CT13508.
 change ((Store.acc (13508%num) s) = [::false;false;true]) in CV13508.
 have [CT13507 CV13507] := CSRZero.CSRZero.node choices phase [::] te s (13507%num) _ E13507 Logic.eq_refl.
 rewrite value_binary in CV13507. cbn [LoFirrtl.type_of_fexpr] in CT13507,CV13507.
 rewrite CT13509 CT13508 in CT13507,CV13507.
 rewrite !value_ref CV13509 CV13508 in CV13507.
 change (TE.vtyp (13507%num) te = Fuint 13) in CT13507.
 change ((Store.acc (13507%num) s) = [::true;false;true;false;false;false;false;false;true;false;false;false;true]) in CV13507.
 have [CT13506 CV13506] := CSRZero.CSRZero.node choices phase [::] te s (13506%num) _ E13506 Logic.eq_refl.
 change (TE.vtyp (13506%num) te = Fuint 19) in CT13506.
 change ((Store.acc (13506%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV13506.
 have [CT13505 CV13505] := CSRZero.CSRZero.node choices phase [::] te s (13505%num) _ E13505 Logic.eq_refl.
 rewrite value_binary in CV13505. cbn [LoFirrtl.type_of_fexpr] in CT13505,CV13505.
 rewrite CT13507 CT13506 in CT13505,CV13505.
 rewrite !value_ref CV13507 CV13506 in CV13505.
 change (TE.vtyp (13505%num) te = Fuint 19) in CT13505.
 change ((Store.acc (13505%num) s) = [::true;false;true;false;false;false;false;false;true;false;false;false;true;false;false;false;false;false;true]) in CV13505.
 have [CT13504 CV13504] := CSRZero.CSRZero.node choices phase [::] te s (13504%num) _ E13504 Logic.eq_refl.
 change (TE.vtyp (13504%num) te = Fuint 21) in CT13504.
 change ((Store.acc (13504%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV13504.
 have [CT13502 CV13502] := CSRZero.CSRZero.node choices phase [::] te s (13502%num) _ E13502 Logic.eq_refl.
 rewrite value_binary in CV13502. cbn [LoFirrtl.type_of_fexpr] in CT13502,CV13502.
 rewrite CT13505 CT13504 in CT13502,CV13502.
 rewrite !value_ref CV13505 CV13504 in CV13502.
 change (TE.vtyp (13502%num) te = Fuint 21) in CT13502.
 change ((Store.acc (13502%num) s) = [::true;false;true;false;false;false;false;false;true;false;false;false;true;false;false;false;false;false;true;false;true]) in CV13502.
 have [CT13487 CV13487] := CSRZero.CSRZero.node choices phase [::] te s (13487%num) _ E13487 Logic.eq_refl.
 rewrite value_binary in CV13487. cbn [LoFirrtl.type_of_fexpr] in CT13487,CV13487.
 rewrite CT13503 CT13502 in CT13487,CV13487.
 rewrite !value_ref CV13503 CV13502 in CV13487.
 change (TE.vtyp (13487%num) te = Fuint 64) in CT13487.
 change ((Store.acc (13487%num) s) = [::true;false;true;false;false;false;false;false;true;false;false;false;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true]) in CV13487.
 have H13487 : wire te s (13487%num) misa_reset := conj CT13487 CV13487.
 have H13486 := alias choices phase te s (13486%num) (13487%num) _ E13486 H13487.
 have H13485 := alias choices phase te s (13485%num) (13486%num) _ E13485 H13486.
 have H12071 := alias choices phase te s (12071%num) (13485%num) _ E12071 H13485.
 split; first exact H20533. split; first exact H12071.
 exact (static choices phase te s _ _ _ _ _ E12070 T10388 H12583 No).
Qed.
Print Assumptions paths.
End CSRPortMisaPath.
