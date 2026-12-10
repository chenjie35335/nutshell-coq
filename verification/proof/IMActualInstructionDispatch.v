From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceIMMaskAlias ReferenceIMActualSelection IMRegisterArithmeticCapture IMImmediateArithmeticCapture IMBaseAddCapture WordAddCaptureCausality ReferenceMInstructionFields ReferenceRFBitwiseInstruction.
Module IMActualInstructionDispatch.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module G:=ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module I:=IMRegisterArithmeticCapture.IMRegisterArithmeticCapture.
Module J:=IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.
Module A0:=IMBaseAddCapture.IMBaseAddCapture.
Module W:=WordAddCaptureCausality.WordAddCaptureCausality.
Module M:=MInstructionFamilyDecode.MInstructionFamilyDecode.
Inductive dispatch:=DM: M.operation->dispatch|DWordAdd:W.operation->dispatch|DRegister:I.operation->dispatch|DImmediate:J.operation->dispatch|DBase:A0.operation->dispatch|DBitwise:ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.family->dispatch|DBranch:nat->dispatch|DStore:nat->dispatch|DFence|DLoad:nat->dispatch|DPC:nat->dispatch|DSystem:nat->dispatch.
Definition guard code:VarOrder.T:=match code with
|DM op=>ReferenceMInstructionFields.ReferenceMInstructionFields.guard op
|DWordAdd op=>W.guard op|DRegister op=>I.guard op|DImmediate op=>J.guard op|DBase op=>A0.guard op
|DBitwise op=>ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard op
|DBranch n=>nth 32868%num[::32868%num;32843%num;32818%num;32768%num;32793%num;32743%num]n
|DStore n=>nth 30795%num[::30795%num;30547%num;30298%num;28098%num]n
|DFence=>30269%num
|DLoad n=>nth 32400%num[::32400%num;32041%num;31682%num;28347%num;31377%num;31021%num;28704%num]n
|DPC n=>nth 33911%num[::33911%num;33018%num;32893%num]n
|DSystem n=>nth 30276%num[::30276%num;30289%num]n end.
Definition catalogue:seq(B.mask_row*dispatch):=[::(B.row_33445,DBitwise ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F0);(B.row_33522,DBitwise ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F1);(B.row_33599,DBitwise ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F2);(B.row_34278,DBitwise ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3);(B.row_34352,DBitwise ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4);(B.row_34426,DBitwise ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5);(B.row_22386,DM M.OpREMUW);(B.row_22472,DM M.OpREMW);(B.row_22568,DM M.OpDIVUW);(B.row_22654,DM M.OpDIVW);(B.row_22754,DM M.OpMULW);(B.row_22838,DM M.OpREMU);(B.row_22919,DM M.OpREM);(B.row_23013,DM M.OpDIVU);(B.row_23094,DM M.OpDIV);(B.row_23191,DM M.OpMULHU);(B.row_23269,DM M.OpMULHSU);(B.row_23352,DM M.OpMULH);(B.row_23433,DM M.OpMUL);(B.row_28098,DStore 3);(B.row_28347,DLoad 3);(B.row_28704,DLoad 6);(B.row_29060,DRegister I.OpSRAW);(B.row_29145,DRegister I.OpSUBW);(B.row_29230,DRegister I.OpSRLW);(B.row_29314,DRegister I.OpSLLW);(B.row_29398,DWordAdd W.OpADDW);(B.row_29483,DRegister I.OpSRA);(B.row_29563,DRegister I.OpSRL);(B.row_29641,DRegister I.OpSLL);(B.row_29719,DImmediate J.OpSRAIW);(B.row_29801,DImmediate J.OpSRLIW);(B.row_29881,DImmediate J.OpSLLIW);(B.row_29962,DImmediate J.OpSRAI);(B.row_30039,DImmediate J.OpSRLI);(B.row_30114,DImmediate J.OpSLLI);(B.row_30189,DWordAdd W.OpADDIW);(B.row_30269,DFence);(B.row_30276,DSystem 0);(B.row_30289,DSystem 1);(B.row_30298,DStore 2);(B.row_30547,DStore 1);(B.row_30795,DStore 0);(B.row_31021,DLoad 5);(B.row_31377,DLoad 4);(B.row_31682,DLoad 2);(B.row_32041,DLoad 1);(B.row_32400,DLoad 0);(B.row_32743,DBranch 5);(B.row_32768,DBranch 3);(B.row_32793,DBranch 4);(B.row_32818,DBranch 2);(B.row_32843,DBranch 1);(B.row_32868,DBranch 0);(B.row_32893,DPC 2);(B.row_33018,DPC 1);(B.row_33131,DRegister I.OpSRA);(B.row_33211,DRegister I.OpSUB);(B.row_33289,DRegister I.OpSRL);(B.row_33367,DRegister I.OpSLL);(B.row_33676,DRegister I.OpSLTU);(B.row_33754,DRegister I.OpSLT);(B.row_33834,DBase A0.OpADD);(B.row_33911,DPC 0);(B.row_33982,DImmediate J.OpLUI);(B.row_34051,DImmediate J.OpSRAI);(B.row_34128,DImmediate J.OpSRLI);(B.row_34203,DImmediate J.OpSLLI);(B.row_34500,DImmediate J.OpSLTIU);(B.row_34575,DImmediate J.OpSLTI);(B.row_34651,DBase A0.OpADDI)].
Lemma catalogue_rows:map fst catalogue=G.im_rows.
Proof. reflexivity. Qed.
Theorem actual_dispatch {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)row:
 List.In row G.im_rows ->is_zero(Store.acc(B.class_id row)(A.lane_store view))=false ->
 exists code,List.In(row,code)catalogue /\is_zero(Store.acc(guard code)(A.lane_store view))=false.
Proof.
 move=>Member Active.
 have InMap:List.In row(map fst catalogue)by rewrite catalogue_rows.
 apply List.in_map_iff in InMap as[[r code][Same Entry]]. cbn[fst]in Same. subst r.
 exists code. split;first exact Entry.
 cbn[catalogue List.In]in Entry.
 destruct Entry as[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|Absent]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];last contradiction.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact(ReferenceIMMaskAlias.ReferenceIMMaskAlias.selected_alias view B.row_33131 B.row_29483 ltac:(unfold G.im_rows;do 56 right;left;reflexivity)ltac:(unfold G.im_rows;do 27 right;left;reflexivity)Logic.eq_refl Logic.eq_refl Active).
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact(ReferenceIMMaskAlias.ReferenceIMMaskAlias.selected_alias view B.row_33289 B.row_29563 ltac:(unfold G.im_rows;do 58 right;left;reflexivity)ltac:(unfold G.im_rows;do 28 right;left;reflexivity)Logic.eq_refl Logic.eq_refl Active).
 - injection Same as Row Code. subst row code.
   exact(ReferenceIMMaskAlias.ReferenceIMMaskAlias.selected_alias view B.row_33367 B.row_29641 ltac:(unfold G.im_rows;do 59 right;left;reflexivity)ltac:(unfold G.im_rows;do 29 right;left;reflexivity)Logic.eq_refl Logic.eq_refl Active).
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact(ReferenceIMMaskAlias.ReferenceIMMaskAlias.selected_alias view B.row_34051 B.row_29962 ltac:(unfold G.im_rows;do 65 right;left;reflexivity)ltac:(unfold G.im_rows;do 33 right;left;reflexivity)Logic.eq_refl Logic.eq_refl Active).
 - injection Same as Row Code. subst row code.
   exact(ReferenceIMMaskAlias.ReferenceIMMaskAlias.selected_alias view B.row_34128 B.row_30039 ltac:(unfold G.im_rows;do 66 right;left;reflexivity)ltac:(unfold G.im_rows;do 34 right;left;reflexivity)Logic.eq_refl Logic.eq_refl Active).
 - injection Same as Row Code. subst row code.
   exact(ReferenceIMMaskAlias.ReferenceIMMaskAlias.selected_alias view B.row_34203 B.row_30114 ltac:(unfold G.im_rows;do 67 right;left;reflexivity)ltac:(unfold G.im_rows;do 35 right;left;reflexivity)Logic.eq_refl Logic.eq_refl Active).
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
Qed.
Print Assumptions actual_dispatch.
End IMActualInstructionDispatch.
