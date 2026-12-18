From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import RFPortLoadReference.
Module RFJointReadRows.
Import ReferenceLoads.
(* The operation keys below are frozen output IDs, including the four
   legacy C labels. Selection uses actual guard nodes, not these names. *)
Definition ref:=@Eref VarOrder.T.
Definition node:=@Snode VarOrder.T.
Definition lit (b:bits):=@Econst VarOrder.T (Fuint (size b)) b.
Definition zero:=lit [::false].
Definition invert n:=@Eprim_binop VarOrder.T (Bcomp Beq) (ref n) zero.
Definition mux c a b:=@Emux VarOrder.T (ref c) (ref a) (ref b).
Definition gate k:=match k with
|CLDSP=>52876%num
|CLD=>53552%num
|CLWSP=>56615%num
|CLW=>57309%num
|LD=>59078%num
|LWU=>59479%num
|LHU=>62891%num
|LBU=>63291%num
|LW=>63691%num
|LH=>64094%num
|LB=>64497%num
end.
Definition cmp k:=match k with
|CLDSP=>52876%num
|CLD=>75455%num
|CLWSP=>56615%num
|CLW=>75254%num
|LD=>59078%num
|LWU=>59479%num
|LHU=>62891%num
|LBU=>63291%num
|LW=>63691%num
|LH=>64094%num
|LB=>64497%num
end.
Definition mask k:=match k with
|CLDSP=>75727%num
|CLD=>75457%num
|CLWSP=>75711%num
|CLW=>75256%num
|LD=>75632%num
|LWU=>75631%num
|LHU=>75618%num
|LBU=>75617%num
|LW=>75616%num
|LH=>75615%num
|LB=>75614%num
end.
Definition pattern_bits k:=match k with
|CLDSP=>[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true]
|CLD=>[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true]
|CLWSP=>[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true]
|CLW=>[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true]
|LD=>[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true]
|LWU=>[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true]
|LHU=>[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true]
|LBU=>[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true]
|LW=>[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true]
|LH=>[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true]
|LB=>[:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true]
end.
Definition literal k:=match k with
|CLDSP=>[:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true]
|CLD=>[:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true]
|CLWSP=>[:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]
|CLW=>[:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true]
|LD=>[:: true; true; false; false; false; false; false; false; false; false; false; false; true; true]
|LWU=>[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true]
|LHU=>[:: true; true; false; false; false; false; false; false; false; false; false; false; true; false; true]
|LBU=>[:: true; true; false; false; false; false; false; false; false; false; false; false; false; false; true]
|LW=>[:: true; true; false; false; false; false; false; false; false; false; false; false; false; true]
|LH=>[:: true; true; false; false; false; false; false; false; false; false; false; false; true]
|LB=>[:: true; true]
end.
Definition guard k:=match k with
|CLDSP=>52989%num
|CLD=>53664%num
|CLWSP=>56726%num
|CLW=>57418%num
|LD=>59186%num
|LWU=>59587%num
|LHU=>62999%num
|LBU=>63399%num
|LW=>63799%num
|LH=>64202%num
|LB=>64589%num
end.
Definition allow k:=match k with
|CLDSP=>52948%num
|CLD=>53624%num
|CLWSP=>56687%num
|CLW=>57381%num
|LD=>59150%num
|LWU=>59551%num
|LHU=>62963%num
|LBU=>63363%num
|LW=>63763%num
|LH=>64166%num
|LB=>64566%num
end.
Definition exc k:=match k with
|CLDSP=>53061%num
|CLD=>53735%num
|CLWSP=>56819%num
|CLW=>57491%num
|LD=>59257%num
|LWU=>59657%num
|LHU=>63069%num
|LBU=>63469%num
|LW=>63872%num
|LH=>64275%num
|LB=>64662%num
end.
Definition head k:=match k with
|CLDSP=>19187%num
|CLD=>52947%num
|CLWSP=>53623%num
|CLW=>56686%num
|LD=>57380%num
|LWU=>59149%num
|LHU=>59550%num
|LBU=>62962%num
|LW=>63362%num
|LH=>63762%num
|LB=>64165%num
end.
Definition tail k:=match k with
|CLDSP=>52947%num
|CLD=>53623%num
|CLWSP=>56686%num
|CLW=>57380%num
|LD=>59149%num
|LWU=>59550%num
|LHU=>62962%num
|LBU=>63362%num
|LW=>63762%num
|LH=>64165%num
|LB=>19186%num
end.
Definition extra k:=match k with
|CLDSP=>None
|CLD=>Some (75454%num,75456%num)
|CLWSP=>None
|CLW=>Some (75253%num,75255%num)
|LD=>None
|LWU=>None
|LHU=>None
|LBU=>None
|LW=>None
|LH=>None
|LB=>None
end.
Definition positions k:=match k with
|CLDSP=>[::26310;26311;51557;51556;51683]
|CLD=>[::26723;26724;50707;50706;50832;26726;26727]
|CLWSP=>[::26391;26392;47509;47508;47660]
|CLW=>[::26943;26944;46654;46653;46781;26946;26947]
|LD=>[::26525;26526;44734;44733;44857]
|LWU=>[::26528;26529;44244;44243;44366]
|LHU=>[::26567;26568;40532;40531;40654]
|LBU=>[::26570;26571;40042;40041;40164]
|LW=>[::26573;26574;39549;39548;39674]
|LH=>[::26576;26577;39056;39055;39181]
|LB=>[::26579;26580;38560;38559;38686]
end.
Definition lanes:=[::CLDSP;CLD;CLWSP;CLW;LD;LWU;LHU;LBU;LW;LH;LB].
Definition more k := match extra k with
 | None=>[::]
 | Some (flag,id)=>[::node flag (@Eprim_binop VarOrder.T (Bcomp Bneq) (ref id) zero);
    node (gate k) (@Eprim_binop VarOrder.T Band (ref (cmp k)) (ref flag))]
 end.
Definition gates k := [::node (mask k) (@Eprim_binop VarOrder.T Band (ref 19145%num) (lit (pattern_bits k)));
 node (cmp k) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (literal k)) (ref (mask k)));
 node (guard k) (invert (exc k));node (allow k) (invert (exc k));
 node (head k) (mux (gate k) (allow k) (tail k))] ++ more k.
Lemma locations k:select (positions k)=gates k.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma bounds k:all (fun i=>i<size lo_module_0_stmts) (positions k).
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma small k:size (pattern_bits k)<=32 /\ size (literal k)<=32.
Proof. destruct k;split;reflexivity. Qed.
Lemma direct k:extra k=None -> gate k=cmp k.
Proof. by destruct k. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp positions.
Lemma member k st : List.In st (gates k) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations k). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions k)).
 move=> i X. exact (N.all_list_member _ _ _ _ (bounds k) X).
Qed.
Print Assumptions member.
End RFJointReadRows.
