From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceJumpAlignmentWhenC ReferenceImmediateMuxSemantics.
From NutProof Require IMCExceptionReferenceOrigin IMCExceptionReferenceJumpImmediate.
Module IMCExceptionReferenceJump.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ReferenceJumpAlignmentWhenC.ReferenceJumpAlignmentWhenC.
Import IMCExceptionReferenceOrigin.IMCExceptionReferenceOrigin.
Import IMCExceptionReferenceJumpImmediate.IMCExceptionReferenceJumpImmediate.
Local Notation valid_position := ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position.
Local Opaque lo_module_0_stmts TE.vtyp Store.acc.

(* Eight-byte and four-byte arms remain arbitrary when C is set.
   The final alignment check uses only bit zero of the actual sum. *)
Inductive branch := BEQ | BNE | BLT | BGE | BLTU | BGEU. 
Inductive gate := CBit | CTest | Alignment | EightBytes | FullSum | Target | LowThree | MaskThree | FourBytes | LowTwo | MaskTwo | TwoBytes | LowOne | MaskOne | PickOne | PickTwo | Success. 
Definition guard b : VarOrder.T := match b with
 | BEQ => 32868%num
 | BNE => 32843%num
 | BLT => 32818%num
 | BGE => 32768%num
 | BLTU => 32793%num
 | BGEU => 32743%num
 end.
Definition index g := match g with
 | CBit => 0
 | CTest => 1
 | Alignment => 2
 | EightBytes => 3
 | FullSum => 4
 | Target => 5
 | LowThree => 6
 | MaskThree => 7
 | FourBytes => 8
 | LowTwo => 9
 | MaskTwo => 10
 | TwoBytes => 11
 | LowOne => 12
 | MaskOne => 13
 | PickOne => 14
 | PickTwo => 15
 | Success => 16
 end.
Definition id b g := nth 0%num (match b with
 | BEQ => [::36149%num;36148%num;36144%num;36136%num;36147%num;36143%num;36146%num;36135%num;36139%num;36145%num;36138%num;36141%num;36142%num;36140%num;36137%num;36134%num;32884%num]
 | BNE => [::36167%num;36166%num;36162%num;36154%num;36165%num;36161%num;36164%num;36153%num;36157%num;36163%num;36156%num;36159%num;36160%num;36158%num;36155%num;36152%num;32859%num]
 | BLT => [::36185%num;36184%num;36180%num;36172%num;36183%num;36179%num;36182%num;36171%num;36175%num;36181%num;36174%num;36177%num;36178%num;36176%num;36173%num;36170%num;32834%num]
 | BGE => [::36223%num;36222%num;36218%num;36210%num;36221%num;36217%num;36220%num;36209%num;36213%num;36219%num;36212%num;36215%num;36216%num;36214%num;36211%num;36208%num;32784%num]
 | BLTU => [::36205%num;36204%num;36200%num;36192%num;36203%num;36199%num;36202%num;36191%num;36195%num;36201%num;36194%num;36197%num;36198%num;36196%num;36193%num;36190%num;32809%num]
 | BGEU => [::36243%num;36242%num;36238%num;36230%num;36241%num;36237%num;36240%num;36229%num;36233%num;36239%num;36232%num;36235%num;36236%num;36234%num;36231%num;36228%num;32759%num]
 end) (index g).
Definition place b g := nth (0,0) (match b with
 | BEQ => [::(225,46);(225,47);(225,48);(225,49);(225,50);(225,51);(225,52);(225,53);(225,54);(225,55);(225,56);(225,57);(225,58);(225,59);(225,60);(225,61);(225,62)]
 | BNE => [::(225,26);(225,27);(225,28);(225,29);(225,30);(225,31);(225,32);(225,33);(225,34);(225,35);(225,36);(225,37);(225,38);(225,39);(225,40);(225,41);(225,42)]
 | BLT => [::(225,6);(225,7);(225,8);(225,9);(225,10);(225,11);(225,12);(225,13);(225,14);(225,15);(225,16);(225,17);(225,18);(225,19);(225,20);(225,21);(225,22)]
 | BGE => [::(224,92);(224,93);(224,94);(224,95);(224,96);(224,97);(224,98);(224,99);(224,100);(224,101);(224,102);(224,103);(224,104);(224,105);(224,106);(224,107);(224,108)]
 | BLTU => [::(224,112);(224,113);(224,114);(224,115);(224,116);(224,117);(224,118);(224,119);(224,120);(224,121);(224,122);(224,123);(224,124);(224,125);(224,126);(224,127);(225,0)]
 | BGEU => [::(224,69);(224,70);(224,71);(224,72);(224,74);(224,75);(224,76);(224,77);(224,78);(224,79);(224,80);(224,81);(224,82);(224,83);(224,84);(224,85);(224,86)]
 end) (index g).
Definition expr b g : fexpr VarOrder.T := match g with
 | CBit => (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (14662%num)))
 | CTest => (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (id b CBit)))
 | Alignment => (@Emux VarOrder.T (@Eref VarOrder.T (id b CTest)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Econst VarOrder.T (Fuint 2) [:: false; true]))
 | EightBytes => (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (id b Alignment)))
 | FullSum => (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (14718%num)) (@Eref VarOrder.T (23896%num)))
 | Target => (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (id b FullSum)))
 | LowThree => (@Eprim_unop VarOrder.T (Uextr 2 0) (@Eref VarOrder.T (id b Target)))
 | MaskThree => (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (id b LowThree)) (@Econst VarOrder.T (Fuint 1) [:: false]))
 | FourBytes => (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (id b Alignment)))
 | LowTwo => (@Eprim_unop VarOrder.T (Uextr 1 0) (@Eref VarOrder.T (id b Target)))
 | MaskTwo => (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (id b LowTwo)) (@Econst VarOrder.T (Fuint 1) [:: false]))
 | TwoBytes => (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (id b Alignment)))
 | LowOne => (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (id b Target)))
 | MaskOne => (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (id b LowOne)) (@Econst VarOrder.T (Fuint 1) [:: false]))
 | PickOne => (@Emux VarOrder.T (@Eref VarOrder.T (id b TwoBytes)) (@Eref VarOrder.T (id b MaskOne)) (@Econst VarOrder.T (Fuint 1) [:: true]))
 | PickTwo => (@Emux VarOrder.T (@Eref VarOrder.T (id b FourBytes)) (@Eref VarOrder.T (id b MaskTwo)) (@Eref VarOrder.T (id b PickOne)))
 | Success => (@Emux VarOrder.T (@Eref VarOrder.T (id b EightBytes)) (@Eref VarOrder.T (id b MaskThree)) (@Eref VarOrder.T (id b PickTwo)))
 end.
Lemma layout b g :
 reference_type_position_statement (place b g)=@Snode VarOrder.T (id b g) (expr b g) /\
 valid_position (place b g)=true.
Proof. destruct b,g; split; reflexivity. Qed.
Lemma transfer b : guard b \in transfer_keys.
Proof. destruct b; reflexivity. Qed.

(* The carry out of the low position may be discarded here. The only
   relevant input pair is (false,false) with initial carry zero. *)
Lemma even_zip pairs :
 even_word (let '(c,r):=full_adder_zip false ((false,false)::pairs) in rcons r c).
Proof.
 change (even_word (let '(c,r):=(let '(d,t):=full_adder_zip false pairs in (d,false::t)) in rcons r c)).
 case:(full_adder_zip false pairs)=>[carry tail]. by exists (rcons tail carry).
Qed.
Lemma even_sum x y : extract 0 0 x=[::false] -> even_word y -> even_word (LoFirrtl.addB_ext x y).
Proof.
 move=>H [ys ->]. rewrite extract_lsb in H.
 unfold LoFirrtl.addB_ext,LoFirrtl.adcB_ext,LoFirrtl.full_adder_ext.
 destruct x as [|b xs].
 - exact (even_zip (zip (nseq (size ys) false) ys)).
 destruct b; first discriminate H. exact (even_zip (extzip0 xs ys)).
Qed.
Lemma low_bit x : even_word x -> extract 0 0 (low 64 x)=[::false].
Proof. move=>[xs ->]. by rewrite low_cons extract_lsb. Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).
Local Notation eqn := (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view).
Local Notation final := (LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s).
Lemma branch_equation b g : final (id b g) (expr b g).
Proof. have [E V]:=layout b g. exact (eqn (place b g) _ _ E V). Qed.

(* JAL and every branch have separate add and tail nodes. *)
Lemma target_even a t :
 final a (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T 14718%num) (@Eref VarOrder.T 23896%num)) ->
 final t (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T a)) ->
 extract 0 0 (Store.acc 14718%num s)=[::false] ->
 even_word (Store.acc 23896%num s) ->
 extract 0 0 (Store.acc t s)=[::false].
Proof.
 move=>N D PC Off.
 have [TA Add]:=node_legacy _ _ _ _ _ _ _ N Logic.eq_refl.
 rewrite value_binary in Add. cbn[LoFirrtl.type_of_fexpr] in TA,Add.
 have TP:=field view 14718%num 64 Logic.eq_refl.
 have TI:=field view 23896%num 64 Logic.eq_refl.
 rewrite TP TI in TA. rewrite TP TI !value_ref in Add.
 have [_ Tail]:=node_legacy _ _ _ _ _ _ _ D Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in Tail. rewrite TA in Tail.
 have W:size (Store.acc a s)= 65 by rewrite Add fit_uint_low size_low.
 change (Store.acc t s=LoCircuit.LoCircuit.fit (Fuint 64)
   (low (size (Store.acc a s)-1) (Store.acc a s))) in Tail.
 rewrite Tail W Add !fit_uint_low !(low_low _ (leqnn 64)) (low_low _ (Logic.eq_refl true:64<=65)).
 exact (low_bit _ (even_sum _ _ PC Off)).
Qed.

Lemma jal_bit :
 extract 0 0 (Store.acc 14718%num s)=[::false] ->
 is_zero (Store.acc 33018%num s)=false ->
 extract 0 0 (Store.acc 36108%num s)=[::false].
Proof.
 move=>PC Active. refine (target_even 36112%num 36108%num _ _ PC (immediate_even view 33018%num Logic.eq_refl Active)).
 - exact (eqn (225,87) _ _ Logic.eq_refl Logic.eq_refl).
 - exact (eqn (225,88) _ _ Logic.eq_refl Logic.eq_refl).
Qed.
Lemma jalr_bit : extract 0 0 (Store.acc 36124%num s)=[::false].
Proof.
 have T:=proj1 (eqn (225,70) 36128%num _ Logic.eq_refl Logic.eq_refl).
 change (TE.vtyp 36128%num te=Fuint 63) in T.
 have [_ W]:=node_legacy _ _ _ _ _ _ _ (eqn (225,71) 36124%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in W. cbn[LoFirrtl.type_of_fexpr] in W.
 rewrite T in W.
 change (Store.acc 36124%num s=LoCircuit.LoCircuit.fit (Fuint 64) ([::false] ++ Store.acc 36128%num s)) in W.
 rewrite W fit_uint_low. apply low_bit. by eexists.
Qed.
Lemma branch_bit b :
 extract 0 0 (Store.acc 14718%num s)=[::false] ->
 is_zero (Store.acc (guard b) s)=false ->
 extract 0 0 (Store.acc (id b Target) s)=[::false].
Proof.
 move=>PC Active. exact (target_even _ _ (branch_equation b FullSum) (branch_equation b Target)
   PC (immediate_even view (guard b) (transfer b) Active)).
Qed.
Lemma branch_success b :
 extract 2 2 (Store.acc 14662%num s)=[::true] ->
 extract 0 0 (Store.acc 14718%num s)=[::false] ->
 is_zero (Store.acc (guard b) s)=false ->
 Store.acc (id b Success) s=[::true].
Proof.
 move=>CEnabled PC Active. have Aligned:=branch_bit b PC Active.
 have [TCBit VCBit]:=node_legacy _ _ _ _ _ _ _ (branch_equation b CBit) Logic.eq_refl.
 cbn[expr] in TCBit,VCBit.
 change (TE.vtyp (id b CBit) te=Fuint 1) in TCBit.
 change (Store.acc (id b CBit) s=LoCircuit.LoCircuit.fit (Fuint 1) (extract 2 2 (Store.acc 14662%num s))) in VCBit.
 rewrite CEnabled in VCBit.
 change (Store.acc (id b CBit) s=[::true]) in VCBit.
 have [TCTest VCTest]:=node_legacy _ _ _ _ _ _ _ (branch_equation b CTest) Logic.eq_refl.
 cbn[expr] in TCTest,VCTest.
 change (TE.vtyp (id b CTest) te=Fuint 1) in TCTest.
 rewrite value_binary value_ref value_literal in VCTest. cbn[LoFirrtl.type_of_fexpr] in VCTest.
 rewrite TCBit VCBit in VCTest.
 change (Store.acc (id b CTest) s=[::true]) in VCTest.
 have [TAlignment VAlignment]:=node_legacy _ _ _ _ _ _ _ (branch_equation b Alignment) Logic.eq_refl.
 cbn[expr] in TAlignment,VAlignment.
 change (TE.vtyp (id b Alignment) te=Fuint 2) in TAlignment.
 rewrite value_mux value_ref !value_literal in VAlignment. cbn[LoFirrtl.type_of_fexpr] in VAlignment.
 rewrite VCTest in VAlignment.
 change (Store.acc (id b Alignment) s=[::true;false]) in VAlignment.
 have [TEightBytes VEightBytes]:=node_legacy _ _ _ _ _ _ _ (branch_equation b EightBytes) Logic.eq_refl.
 cbn[expr] in TEightBytes,VEightBytes.
 change (TE.vtyp (id b EightBytes) te=Fuint 1) in TEightBytes.
 rewrite value_binary value_ref value_literal in VEightBytes. cbn[LoFirrtl.type_of_fexpr] in VEightBytes.
 rewrite TAlignment VAlignment in VEightBytes.
 change (Store.acc (id b EightBytes) s=[::false]) in VEightBytes.
 have [TFourBytes VFourBytes]:=node_legacy _ _ _ _ _ _ _ (branch_equation b FourBytes) Logic.eq_refl.
 cbn[expr] in TFourBytes,VFourBytes.
 change (TE.vtyp (id b FourBytes) te=Fuint 1) in TFourBytes.
 rewrite value_binary value_ref value_literal in VFourBytes. cbn[LoFirrtl.type_of_fexpr] in VFourBytes.
 rewrite TAlignment VAlignment in VFourBytes.
 change (Store.acc (id b FourBytes) s=[::false]) in VFourBytes.
 have [TTwoBytes VTwoBytes]:=node_legacy _ _ _ _ _ _ _ (branch_equation b TwoBytes) Logic.eq_refl.
 cbn[expr] in TTwoBytes,VTwoBytes.
 change (TE.vtyp (id b TwoBytes) te=Fuint 1) in TTwoBytes.
 rewrite value_binary value_ref value_literal in VTwoBytes. cbn[LoFirrtl.type_of_fexpr] in VTwoBytes.
 rewrite TAlignment VAlignment in VTwoBytes.
 change (Store.acc (id b TwoBytes) s=[::true]) in VTwoBytes.
 have [TLowOne VLowOne]:=node_legacy _ _ _ _ _ _ _ (branch_equation b LowOne) Logic.eq_refl.
 cbn[expr] in TLowOne,VLowOne.
 change (TE.vtyp (id b LowOne) te=Fuint 1) in TLowOne.
 change (Store.acc (id b LowOne) s=LoCircuit.LoCircuit.fit (Fuint 1) (extract 0 0 (Store.acc (id b Target) s))) in VLowOne.
 rewrite Aligned in VLowOne.
 change (Store.acc (id b LowOne) s=[::false]) in VLowOne.
 have [TMaskOne VMaskOne]:=node_legacy _ _ _ _ _ _ _ (branch_equation b MaskOne) Logic.eq_refl.
 cbn[expr] in TMaskOne,VMaskOne.
 change (TE.vtyp (id b MaskOne) te=Fuint 1) in TMaskOne.
 rewrite value_binary value_ref value_literal in VMaskOne. cbn[LoFirrtl.type_of_fexpr] in VMaskOne.
 rewrite TLowOne VLowOne in VMaskOne.
 change (Store.acc (id b MaskOne) s=[::true]) in VMaskOne.
 have [TPickOne VPickOne]:=node_legacy _ _ _ _ _ _ _ (branch_equation b PickOne) Logic.eq_refl.
 cbn[expr] in TPickOne,VPickOne.
 rewrite value_mux !value_ref value_literal in VPickOne. cbn[LoFirrtl.type_of_fexpr] in TPickOne,VPickOne.
 rewrite TMaskOne in TPickOne. rewrite TMaskOne VTwoBytes VMaskOne in VPickOne.
 change (Store.acc (id b PickOne) s=[::true]) in VPickOne.
 have [TMaskTwo VMaskTwo]:=node_legacy _ _ _ _ _ _ _ (branch_equation b MaskTwo) Logic.eq_refl.
 cbn[expr] in TMaskTwo,VMaskTwo.
 change (TE.vtyp (id b MaskTwo) te=Fuint 1) in TMaskTwo.
 have [TPickTwo VPickTwo]:=node_legacy _ _ _ _ _ _ _ (branch_equation b PickTwo) Logic.eq_refl.
 cbn[expr] in TPickTwo,VPickTwo.
 rewrite value_mux !value_ref in VPickTwo. cbn[LoFirrtl.type_of_fexpr] in TPickTwo,VPickTwo.
 rewrite TMaskTwo TPickOne in TPickTwo. rewrite TMaskTwo TPickOne VFourBytes VPickOne in VPickTwo.
 change (Store.acc (id b PickTwo) s=[::true]) in VPickTwo.
 have [TMaskThree VMaskThree]:=node_legacy _ _ _ _ _ _ _ (branch_equation b MaskThree) Logic.eq_refl.
 cbn[expr] in TMaskThree,VMaskThree.
 change (TE.vtyp (id b MaskThree) te=Fuint 1) in TMaskThree.
 have [TSuccess VSuccess]:=node_legacy _ _ _ _ _ _ _ (branch_equation b Success) Logic.eq_refl.
 cbn[expr] in TSuccess,VSuccess.
 rewrite value_mux !value_ref in VSuccess. cbn[LoFirrtl.type_of_fexpr] in TSuccess,VSuccess.
 rewrite TMaskThree TPickTwo in TSuccess. rewrite TMaskThree TPickTwo VEightBytes VPickTwo in VSuccess.
 change (Store.acc (id b Success) s=[::true]) in VSuccess.
 exact VSuccess.
Qed.

Lemma no_failure key flag : (is_zero (Store.acc key s)=false -> Store.acc flag s=[::true]) ->
 enabled s key && ~~ enabled s flag=false.
Proof. move=>H. unfold enabled. case K:(is_zero (Store.acc key s)); first reflexivity. by rewrite (H K). Qed.
Lemma no_branch_failure b taken :
 extract 2 2 (Store.acc 14662%num s)=[::true] ->
 extract 0 0 (Store.acc 14718%num s)=[::false] ->
 enabled s (guard b) && enabled s taken && ~~ enabled s (id b Success)=false.
Proof.
 move=>CEnabled PC. unfold enabled.
 case K:(is_zero (Store.acc (guard b) s)); first reflexivity.
 rewrite (branch_success b CEnabled PC K). by case:(is_zero (Store.acc taken s)).
Qed.
Theorem jump_clear :
 extract 2 2 (Store.acc 14662%num s)=[::true] ->
 extract 0 0 (Store.acc 14718%num s)=[::false] ->
 jump_or_branch view=false.
Proof.
 move=>CEnabled PC.
 have Jal:=no_failure 33018%num 33088%num (fun A=>jal_when_C view CEnabled (jal_bit PC A)).
 have Jalr:=no_failure 32893%num 32968%num (fun _=>jalr_when_C view CEnabled jalr_bit).
 unfold jump_or_branch. rewrite Jal Jalr.
 have F32868:=no_branch_failure BEQ 32880%num CEnabled PC.
 change (enabled s 32868%num && enabled s 32880%num && ~~ enabled s 32884%num=false) in F32868.
 rewrite F32868.
 have F32843:=no_branch_failure BNE 32855%num CEnabled PC.
 change (enabled s 32843%num && enabled s 32855%num && ~~ enabled s 32859%num=false) in F32843.
 rewrite F32843.
 have F32818:=no_branch_failure BLT 32830%num CEnabled PC.
 change (enabled s 32818%num && enabled s 32830%num && ~~ enabled s 32834%num=false) in F32818.
 rewrite F32818.
 have F32768:=no_branch_failure BGE 32780%num CEnabled PC.
 change (enabled s 32768%num && enabled s 32780%num && ~~ enabled s 32784%num=false) in F32768.
 rewrite F32768.
 have F32793:=no_branch_failure BLTU 32805%num CEnabled PC.
 change (enabled s 32793%num && enabled s 32805%num && ~~ enabled s 32809%num=false) in F32793.
 rewrite F32793.
 have F32743:=no_branch_failure BGEU 32755%num CEnabled PC.
 change (enabled s 32743%num && enabled s 32755%num && ~~ enabled s 32759%num=false) in F32743.
 rewrite F32743.
 reflexivity.
Qed.

End Actual.
Print Assumptions layout.
Print Assumptions jal_bit.
Print Assumptions jalr_bit.
Print Assumptions branch_bit.
Print Assumptions branch_success.
Print Assumptions jump_clear.
End IMCExceptionReferenceJump.
