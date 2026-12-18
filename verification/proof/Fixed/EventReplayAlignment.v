From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 MemoryDataAddressTypes MemoryDataAddressReference MemoryPayloadAddress
 ForwardNodes RFPortJointBits RFPortJointReportBit.
Module EventReplayAlignment.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryDataAddressReference.MemoryDataAddressReference RFJointReportBit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Inductive scale:=Byte|Half|Word|Double.
Definition label w:=match w with Byte=>ForwardNodes.CSRRead.num 4 (from_nat 4 8)|Half=>ForwardNodes.CSRRead.num 5 (from_nat 5 16)
 |Word=>ForwardNodes.CSRRead.num 6 (from_nat 6 32)|Double=>ForwardNodes.CSRRead.num 7 (from_nat 7 64) end.
Definition aligned w a:=match w with Byte=>true|Half=>is_zero (extract 0 0 a)
 |Word=>is_zero (extract 1 0 a)|Double=>is_zero (extract 2 0 a) end.
Definition size_of r:=
 if decode r==52573%num then Double else
 if decode r==53286%num then Double else
 if decode r==56287%num then Word else
 if decode r==57044%num then Word else
 if decode r==58815%num then Double else
 if decode r==62106%num then Word else
 if decode r==62369%num then Half else
 if decode r==62631%num then Byte else
 if decode r==52876%num then Double else
 if decode r==53552%num then Double else
 if decode r==56615%num then Word else
 if decode r==57309%num then Word else
 if decode r==59078%num then Double else
 if decode r==59479%num then Word else
 if decode r==62891%num then Half else
 if decode r==63291%num then Byte else
 if decode r==63691%num then Word else
 if decode r==64094%num then Half else
 if decode r==64497%num then Byte else
 Byte.
Definition flag r:=
 if decode r==52573%num then 52868%num else
 if decode r==53286%num then 53545%num else
 if decode r==56287%num then 56582%num else
 if decode r==57044%num then 57302%num else
 if decode r==58815%num then 59072%num else
 if decode r==62106%num then 62363%num else
 if decode r==62369%num then 62626%num else
 if decode r==62631%num then 62885%num else
 if decode r==52876%num then 53278%num else
 if decode r==53552%num then 53951%num else
 if decode r==56615%num then 57035%num else
 if decode r==57309%num then 57707%num else
 if decode r==59078%num then 59473%num else
 if decode r==59479%num then 59873%num else
 if decode r==62891%num then 63285%num else
 if decode r==63291%num then 63685%num else
 if decode r==63691%num then 64088%num else
 if decode r==64094%num then 64491%num else
 if decode r==64497%num then 64878%num else
 0%num.
Definition off r n:=BinNat.N.sub (sum r) n.
Definition compare x a b:=ForwardNodes.CSRRead.hit x (ForwardNodes.CSRRead.bin (Bcomp Beq) (label a) (label b)).
Definition test x y a k:=ForwardNodes.CSRRead.hit y (RFJointBits.ext k 0 a) && ForwardNodes.CSRRead.hit x (neg y).
Definition step x c y z:=ForwardNodes.CSRRead.hit x (ForwardNodes.CSRRead.gate (ForwardNodes.CSRRead.ref c) (ForwardNodes.CSRRead.ref y) (ForwardNodes.CSRRead.ref z)).
Definition shape r:=let n:=off r in let w:=size_of r in
 [&& compare (n 11%num) Double w,compare (n 8%num) Word w,compare (n 5%num) Half w,
 compare (n 4%num) Byte w & [&& test (n 12%num) (n 1%num) (raw r) 2,
 test (n 9%num) (n 2%num) (raw r) 1,test (n 6%num) (n 3%num) (raw r) 0 &
 [&& ForwardNodes.CSRRead.hit (n 7%num) (ForwardNodes.CSRRead.gate (ForwardNodes.CSRRead.ref (n 4%num)) one ForwardNodes.CSRRead.blank),
 step (n 10%num) (n 5%num) (n 6%num) (n 7%num),
 step (n 13%num) (n 8%num) (n 9%num) (n 10%num) &
 step (flag r) (n 11%num) (n 12%num) (n 13%num)]]].
Lemma table:all shape (st++ld).
Proof. vm_compute;reflexivity. Qed.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma address xs fallback :
 (forall v,List.In v (tree xs fallback) ->List.In v cone) ->
 (forall v,List.In v (fields xs) ->List.In v Types.targets) ->
 forall r,List.In r xs ->Store.acc (raw r) s=MemoryPayloadAddress.operands r s.
Proof.
 elim:xs=>[|x tl IH] All Fields r;first by [].
 move=> [<-|Later].
 - exact (proj2 (addition snap x (All _ ltac:(do 4 right;by left)) (All _ ltac:(do 3 right;by left))
     (Types.typed snap _ (Fields _ ltac:(by left))))).
 exact (IH ltac:(move=> v M;apply All;do 5 right;exact M)
     ltac:(move=> v M;apply Fields;do 3 right;exact M) _ Later).
Qed.
Lemma operands r:List.In r (st++ld) ->Store.acc (raw r) s=MemoryPayloadAddress.operands r s.
Proof.
 move=> M. case:(List.in_app_or st ld r M)=>In.
 - exact (address st 41159%num ltac:(move=> v H;apply List.in_or_app;by left)
   ltac:(move=> v H;rewrite layout;apply List.in_or_app;right;apply List.in_or_app;by left) r In).
 exact (address ld 41156%num ltac:(move=> v H;apply List.in_or_app;right;apply List.in_or_app;by left)
   ltac:(move=> v H;rewrite layout;apply List.in_or_app;right;apply List.in_or_app;by right) r In).
Qed.
Definition same a b:=match a,b with
 |Byte,Byte|Half,Half|Word,Word|Double,Double=>true|_,_=>false end.
Lemma constant x a b:compare x a b ->ForwardNodes.CSRRead.enabled s x=same a b.
Proof.
 move=> H. have [_ V]:=ForwardNodes.CSRRead.read snap _ _ H ltac:(destruct a,b;reflexivity).
 rewrite /ForwardNodes.CSRRead.enabled V. by destruct a,b.
Qed.
Lemma checked x y a k:k<3 -> test x y a k ->
 bit te s x (is_zero (extract k 0 (Store.acc a s))).
Proof.
 move=> Small /andP[H J]. have [T [B L]]:=RFJointBits.raw snap _ _ _ _ H.
 have [Ty V]:=ForwardNodes.CSRRead.read snap _ _ J Logic.eq_refl. split;first exact Ty.
 rewrite /neg /ForwardNodes.CSRRead.bin /ForwardNodes.CSRRead.ref value_binary value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite V T B.
 move:L Small. clear H T B. generalize (extract k 0 (Store.acc a s)).
 move=> [|[] [|[] [|[] [|q qs]]]];case:k=>[|[|[|n]]];try discriminate;reflexivity.
Qed.
Lemma stage x c y z a b:step x c y z ->bit te s y a ->bit te s z b ->
 bit te s x (if ForwardNodes.CSRRead.enabled s c then a else b).
Proof.
 move=> H A B. exact (RFJointReportBit.mux snap _ _ _ _ _ _ H Logic.eq_refl
   (@via state te _ _ A) (@via state te _ _ B)).
Qed.
Theorem actual r:List.In r (st++ld) ->
 bit te s (flag r) (aligned (size_of r) (MemoryPayloadAddress.operands r s)).
Proof.
 move=> M. have /andP[A /andP[B /andP[C0 /andP[D0 /andP[E /andP[F /andP[G /andP[H /andP[I /andP[J K]]]]]]]]]]:=N.all_list_member _ _ _ _ table M.
 have T:=RFJointReportBit.mux snap _ _ _ _ true false H Logic.eq_refl (@literal state te) (conj Logic.eq_refl Logic.eq_refl).
 have U:=stage _ _ _ _ _ _ I (checked _ _ _ 0 Logic.eq_refl G) T.
 have V:=stage _ _ _ _ _ _ J (checked _ _ _ 1 Logic.eq_refl F) U.
 have W:=stage _ _ _ _ _ _ K (checked _ _ _ 2 Logic.eq_refl E) V.
 rewrite (constant _ _ _ A) (constant _ _ _ B) (constant _ _ _ C0) (constant _ _ _ D0) (operands r M) in W.
 by case:(size_of r) in W |- *.
Qed.
End Current.
Print Assumptions actual.
End EventReplayAlignment.
