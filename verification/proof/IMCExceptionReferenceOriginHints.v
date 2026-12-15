From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceBitwiseGuardExclusion ReferenceImmediateMuxSemantics
  DecoderMaskProjection DecoderMaskExtract MscratchWriteOwnerZero.
From NutProof Require IMCExceptionReferenceOriginBreak.
Module IMCExceptionReferenceOriginHints.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Import ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Import IMCExceptionReferenceOriginDefault.IMCExceptionReferenceOriginDefault.
Import IMCExceptionReferenceOriginBreak.IMCExceptionReferenceOriginBreak.
Import MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Local Opaque TE.vtyp Store.acc.
Local Notation valid_position := ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position.

(* Decoded low-halfword patterns with no handler. The extra side conditions
   distinguish C.NOP, the zero LUI immediate, C.EBREAK and reserved C.JR. *)
Inductive family := AddiZero | LiX0 | LuiX0 | SrliZero | SraiZero | SlliX0 | SlliZero | MoveOrAddX0.
Definition mask f : bits := match f with
 | AddiZero => [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true;true] (* 0xf07f *)
 | LiX0 => [::true;true;false;false;false;false;false;true;true;true;true;true;false;true;true;true] (* 0xef83 *)
 | LuiX0 => [::true;true;false;false;false;false;false;true;true;true;true;true;false;true;true;true] (* 0xef83 *)
 | SrliZero => [::true;true;true;true;true;true;true;false;false;false;true;true;true;true;true;true] (* 0xfc7f *)
 | SraiZero => [::true;true;true;true;true;true;true;false;false;false;true;true;true;true;true;true] (* 0xfc7f *)
 | SlliX0 => [::true;true;false;false;false;false;false;true;true;true;true;true;false;true;true;true] (* 0xef83 *)
 | SlliZero => [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true;true] (* 0xf07f *)
 | MoveOrAddX0 => [::true;true;false;false;false;false;false;true;true;true;true;true;false;true;true;true] (* 0xef83 *)
 end.
Definition value f : bits := match f with
 | AddiZero => [::true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false] (* 0x0001 *)
 | LiX0 => [::true;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false] (* 0x4001 *)
 | LuiX0 => [::true;false;false;false;false;false;false;false;false;false;false;false;false;true;true;false] (* 0x6001 *)
 | SrliZero => [::true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true] (* 0x8001 *)
 | SraiZero => [::true;false;false;false;false;false;false;false;false;false;true;false;false;false;false;true] (* 0x8401 *)
 | SlliX0 => [::false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false] (* 0x0002 *)
 | SlliZero => [::false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false] (* 0x0002 *)
 | MoveOrAddX0 => [::false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;true] (* 0x8002 *)
 end.
Definition remaining f : seq VarOrder.T := match f with
 | AddiZero => [::25087%num;26383%num]
 | LiX0 => [::26604%num]
 | LuiX0 => [::26510%num]
 | SrliZero => [::26061%num]
 | SraiZero => [::25944%num]
 | SlliX0 => [::26176%num]
 | SlliZero => [::26176%num]
 | MoveOrAddX0 => [::25679%num;25755%num;26790%num;26805%num]
 end.
Definition immediate_zero h := extract 12 12 h=zeros 1 /\ extract 6 2 h=zeros 5.
Definition hint f h := andB h (mask f)=value f /\
 match f with
 | AddiZero=>extract 11 7 h<>zeros 5
 | LuiX0=>~immediate_zero h
 | MoveOrAddX0=>extract 6 2 h<>zeros 5
 | _=>True
 end.
Lemma masks f : all (possible (mask f) (value f) (remaining f)) all_rows=true.
Proof. destruct f; vm_compute; reflexivity. Qed.
Lemma mask_size f : size (mask f)= 16.
Proof. destruct f; reflexivity. Qed.
Lemma masked_field hi lo word m v :
 extract hi lo m=ones (hi-lo+1) -> andB word m=v ->
 extract hi lo word=extract hi lo v.
Proof.
 move=>Field Match. rewrite -Match DecoderMaskExtract.DecoderMaskExtract.extract_andB Field.
 have Keep:=andB1 (extract hi lo word). rewrite size_extract in Keep. exact (Logic.eq_sym Keep).
Qed.
Lemma masked_immediate word m v :
 extract 12 12 m=ones 1 -> extract 6 2 m=ones 5 ->
 extract 12 12 v=zeros 1 -> extract 6 2 v=zeros 5 ->
 andB word m=v -> immediate_zero word.
Proof.
 move=>A B C D E. split.
 - by rewrite (masked_field 12 12 word m v A E).
 - by rewrite (masked_field 6 2 word m v B E).
Qed.
Lemma has_25087 : List.In row_25087 all_rows.
Proof. unfold all_rows. do 40 right; by left. Qed.
Lemma has_25755 : List.In row_25755 all_rows.
Proof. unfold all_rows. do 43 right; by left. Qed.
Lemma has_25944 : List.In row_25944 all_rows.
Proof. unfold all_rows. do 45 right; by left. Qed.
Lemma has_26061 : List.In row_26061 all_rows.
Proof. unfold all_rows. do 46 right; by left. Qed.
Lemma has_26176 : List.In row_26176 all_rows.
Proof. unfold all_rows. do 47 right; by left. Qed.
Lemma has_26383 : List.In row_26383 all_rows.
Proof. unfold all_rows. do 50 right; by left. Qed.
Lemma has_26510 : List.In row_26510 all_rows.
Proof. unfold all_rows. do 51 right; by left. Qed.
Lemma has_26604 : List.In row_26604 all_rows.
Proof. unfold all_rows. do 52 right; by left. Qed.
Lemma has_26805 : List.In row_26805 all_rows.
Proof. unfold all_rows. do 56 right; by left. Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).
Local Notation decoded := (low 16 (Store.acc 14936%num s)).
Local Notation eqn := (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view).
Definition low_bit n := TE.vtyp n te=Fuint 1 /\ is_zero (Store.acc n s)=true.
Lemma immediate_test ph pl pc pt h l c t :
 reference_type_position_statement ph=@Snode VarOrder.T h
   (@Eprim_unop VarOrder.T (Uextr 12 12) (@Eref VarOrder.T 14936%num)) ->
 reference_type_position_statement pl=@Snode VarOrder.T l
   (@Eprim_unop VarOrder.T (Uextr 6 2) (@Eref VarOrder.T 14936%num)) ->
 reference_type_position_statement pc=@Snode VarOrder.T c
   (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T h) (@Eref VarOrder.T l)) ->
 reference_type_position_statement pt=@Snode VarOrder.T t
   (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T c) (@Econst VarOrder.T (Fuint 1) [::false])) ->
 valid_position ph=true -> valid_position pl=true -> valid_position pc=true -> valid_position pt=true ->
 immediate_zero decoded -> low_bit t.
Proof.
 move=>H L C T VH VL VC VT [A B].
 have HBound:12+1<=16 by reflexivity. have LBound:6+1<=16 by reflexivity.
 unfold extract in A,B. rewrite (low_low _ HBound) in A. rewrite (low_low _ LBound) in B.
 have [TH V]:=node_legacy _ _ _ _ _ _ _ (eqn ph h _ H VH) Logic.eq_refl.
 have [TL W]:=node_legacy _ _ _ _ _ _ _ (eqn pl l _ L VL) Logic.eq_refl.
 have [TC X]:=node_legacy _ _ _ _ _ _ _ (eqn pc c _ C VC) Logic.eq_refl.
 have [TT Y]:=node_legacy _ _ _ _ _ _ _ (eqn pt t _ T VT) Logic.eq_refl.
 change (TE.vtyp h te=Fuint 1) in TH. change (TE.vtyp l te=Fuint 5) in TL.
 change (Store.acc h s=LoCircuit.LoCircuit.fit (Fuint 1) (extract 12 12 (Store.acc 14936%num s))) in V.
 change (Store.acc l s=LoCircuit.LoCircuit.fit (Fuint 5) (extract 6 2 (Store.acc 14936%num s))) in W.
 unfold extract in V,W. rewrite A in V. rewrite B in W.
 rewrite value_binary !value_ref in X. cbn[LoFirrtl.type_of_fexpr] in TC,X.
 rewrite TH TL in TC. rewrite TH TL V W in X.
 rewrite value_binary value_ref value_literal in Y. cbn[LoFirrtl.type_of_fexpr] in Y.
 split; first exact TT. by rewrite Y TC X.
Qed.
Lemma one_right position dst a :
 reference_type_position_statement position=@Snode VarOrder.T dst
   (@Eprim_binop VarOrder.T Band (@Econst VarOrder.T (Fuint 1) [::true]) (@Eref VarOrder.T a)) ->
 valid_position position=true -> low_bit a -> low_bit dst.
Proof.
 move=>E Valid [T Off].
 have [U V]:=node_legacy _ _ _ _ _ _ _ (eqn position dst _ E Valid) Logic.eq_refl.
 rewrite value_binary value_ref in V. cbn[LoFirrtl.type_of_fexpr] in U,V.
 rewrite T in U. rewrite T in V.
 split; first exact U. rewrite V. apply zero_fit. apply zero_band_uint_right. exact Off.
Qed.
Lemma right_clear position dst a b :
 reference_type_position_statement position=@Snode VarOrder.T dst
   (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T a) (@Eref VarOrder.T b)) ->
 valid_position position=true -> TE.vtyp a te=Fuint 1 -> low_bit b ->
 is_zero (Store.acc dst s)=true.
Proof.
 move=>E Valid T [U Off].
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (eqn position dst _ E Valid) Logic.eq_refl.
 rewrite value_binary !value_ref in V. cbn[LoFirrtl.type_of_fexpr] in V.
 rewrite V T U. apply zero_fit. apply zero_band_uint_right. exact Off.
Qed.
Lemma nop_excluded :
 extract 11 7 decoded<>zeros 5 -> is_zero (Store.acc 25087%num s)=true.
Proof.
 move=>NotZero. case G:(is_zero (Store.acc 25087%num s)); first reflexivity.
 have Pattern:=selected_pattern row_25087 view has_25087 G.
 have Low:=f_equal (low 16) Pattern.
 have Bound:16<=32 by reflexivity.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB (low_low _ Bound) in Low.
 exfalso. apply NotZero.
 exact (masked_field 11 7 decoded (low 16 (mask32 row_25087)) (low 16 (literal32 row_25087))
   Logic.eq_refl Low).
Qed.
Lemma rd_26604 : extract 11 7 decoded=zeros 5 -> is_zero (Store.acc 26604%num s)=true.
Proof.
 move=>RD. apply (other_clear view row_26604 40428%num has_26604 Logic.eq_refl).
 exact (rd_test view (187,59) (187,60) 40430%num 40428%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl RD).
Qed.
Lemma rd_26510 : extract 11 7 decoded=zeros 5 -> is_zero (Store.acc 26510%num s)=true.
Proof.
 move=>RD. apply (other_clear view row_26510 40432%num has_26510 Logic.eq_refl).
 apply (left_clear view (187,51) 40432%num 40435%num 40434%num Logic.eq_refl Logic.eq_refl).
 apply (left_clear view (187,46) 40435%num 40440%num 40439%num Logic.eq_refl Logic.eq_refl).
 exact (rd_test view (187,42) (187,43) 40442%num 40440%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl RD).
Qed.
Lemma rd_26176 : extract 11 7 decoded=zeros 5 -> is_zero (Store.acc 26176%num s)=true.
Proof.
 move=>RD. apply (other_clear view row_26176 40459%num has_26176 Logic.eq_refl).
 apply (left_clear view (187,9) 40459%num 40462%num 40461%num Logic.eq_refl Logic.eq_refl).
 exact (rd_test view (187,2) (187,3) 40467%num 40462%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl RD).
Qed.
Lemma rd_25755 : extract 11 7 decoded=zeros 5 -> is_zero (Store.acc 25755%num s)=true.
Proof.
 move=>RD. apply (other_clear view row_25755 40469%num has_25755 Logic.eq_refl).
 apply (left_clear view (186,123) 40469%num 40472%num 40471%num Logic.eq_refl Logic.eq_refl).
 exact (rd_test view (186,119) (186,120) 40474%num 40472%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl RD).
Qed.
Lemma rd_26805 : extract 11 7 decoded=zeros 5 -> is_zero (Store.acc 26805%num s)=true.
Proof.
 move=>RD. apply (other_clear view row_26805 40420%num has_26805 Logic.eq_refl).
 exact (rd_test view (187,76) (187,77) 40422%num 40420%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl RD).
Qed.
Lemma imm_26383 : immediate_zero decoded -> is_zero (Store.acc 26383%num s)=true.
Proof.
 move=>Imm. apply (other_clear view row_26383 40444%num has_26383 Logic.eq_refl).
 apply (right_clear (187,34) 40444%num 40447%num 40446%num Logic.eq_refl Logic.eq_refl).
 - exact (proj1 (eqn (187,29) 40447%num _ Logic.eq_refl Logic.eq_refl)).
 exact (immediate_test (187,30) (187,31) (187,32) (187,33) 40450%num 40449%num 40448%num 40446%num
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Imm).
Qed.
Lemma imm_26061 : immediate_zero decoded -> is_zero (Store.acc 26061%num s)=true.
Proof.
 move=>Imm. apply (other_clear view row_26061 39941%num has_26061 Logic.eq_refl).
 exact (proj2 (one_right (192,88) 39941%num 39943%num Logic.eq_refl Logic.eq_refl
    (immediate_test (192,84) (192,85) (192,86) (192,87) 39946%num 39945%num 39944%num 39943%num
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Imm))).
Qed.
Lemma imm_25944 : immediate_zero decoded -> is_zero (Store.acc 25944%num s)=true.
Proof.
 move=>Imm. apply (other_clear view row_25944 39958%num has_25944 Logic.eq_refl).
 exact (proj2 (one_right (192,69) 39958%num 39960%num Logic.eq_refl Logic.eq_refl
    (immediate_test (192,65) (192,66) (192,67) (192,68) 39963%num 39962%num 39961%num 39960%num
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Imm))).
Qed.
Lemma imm_26176 : immediate_zero decoded -> is_zero (Store.acc 26176%num s)=true.
Proof.
 move=>Imm. apply (other_clear view row_26176 40459%num has_26176 Logic.eq_refl).
 apply (right_clear (187,9) 40459%num 40462%num 40461%num Logic.eq_refl Logic.eq_refl).
 - exact (proj1 (eqn (187,3) 40462%num _ Logic.eq_refl Logic.eq_refl)).
 exact (one_right (187,8) 40461%num 40463%num Logic.eq_refl Logic.eq_refl
    (immediate_test (187,4) (187,5) (187,6) (187,7) 40466%num 40465%num 40464%num 40463%num
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Imm)).
Qed.
Theorem hint_no_handler f : hint f decoded ->
 forall id, List.In id guards -> is_zero (Store.acc id s)=true.
Proof.
 move=>[Pattern Side]. apply (all_clear view _ _ _ (mask_size f) (masks f) Pattern).
 destruct f; cbn[remaining].
 - have Imm:=masked_immediate decoded (mask AddiZero) (value AddiZero) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Pattern.
   move=>id [E|[E|[]]]; subst id; [exact (nop_excluded Side)|exact (imm_26383 Imm)].
 - have RD:=masked_field 11 7 decoded (mask LiX0) (value LiX0) Logic.eq_refl Pattern.
   move=>id [E|[]]; subst id; [exact (rd_26604 RD)].
 - have RD:=masked_field 11 7 decoded (mask LuiX0) (value LuiX0) Logic.eq_refl Pattern.
   move=>id [E|[]]; subst id; [exact (rd_26510 RD)].
 - have Imm:=masked_immediate decoded (mask SrliZero) (value SrliZero) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Pattern.
   move=>id [E|[]]; subst id; [exact (imm_26061 Imm)].
 - have Imm:=masked_immediate decoded (mask SraiZero) (value SraiZero) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Pattern.
   move=>id [E|[]]; subst id; [exact (imm_25944 Imm)].
 - have RD:=masked_field 11 7 decoded (mask SlliX0) (value SlliX0) Logic.eq_refl Pattern.
   move=>id [E|[]]; subst id; [exact (rd_26176 RD)].
 - have Imm:=masked_immediate decoded (mask SlliZero) (value SlliZero) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Pattern.
   move=>id [E|[]]; subst id; [exact (imm_26176 Imm)].
 - have RD:=masked_field 11 7 decoded (mask MoveOrAddX0) (value MoveOrAddX0) Logic.eq_refl Pattern.
   move=>id [E|[E|[E|[E|[]]]]]; subst id; [exact (add_clear view RD)|exact (rd_25755 RD)|exact (jalr_clear view RD)|exact (rd_26805 RD)].
Qed.
Theorem hint_event f :
 is_zero (Store.acc 9772%num s)=false -> hint f decoded ->
 is_zero (Store.acc 22229%num s)=false /\ Store.acc 14810%num s=[::true].
Proof. move=>Valid Hint. exact (unhandled view Valid (hint_no_handler f Hint)). Qed.
End Actual.
Print Assumptions hint_no_handler.
Print Assumptions hint_event.
End IMCExceptionReferenceOriginHints.
