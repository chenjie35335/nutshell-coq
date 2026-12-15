From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceIMMaskAlias IMRegisterArithmeticCapture IMImmediateArithmeticCapture IMBaseAddCapture WordAddCaptureCausality ReferenceMInstructionFields ReferenceRFBitwiseInstruction.
Module IMActualInstructionDispatch.









Inductive dispatch:=DM: NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.operation->dispatch|DWordAdd:NutProof.WordAddCaptureCausality.WordAddCaptureCausality.operation->dispatch|DRegister:NutProof.IMRegisterArithmeticCapture.IMRegisterArithmeticCapture.operation->dispatch|DImmediate:NutProof.IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.operation->dispatch|DBase:NutProof.IMBaseAddCapture.IMBaseAddCapture.operation->dispatch|DBitwise:ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.family->dispatch|DBranch:nat->dispatch|DStore:nat->dispatch|DFence|DLoad:nat->dispatch|DPC:nat->dispatch|DSystem:nat->dispatch.
Definition guard code:VarOrder.T:=match code with
|DM op=>ReferenceMInstructionFields.ReferenceMInstructionFields.guard op
|DWordAdd op=>NutProof.WordAddCaptureCausality.WordAddCaptureCausality.guard op|DRegister op=>NutProof.IMRegisterArithmeticCapture.IMRegisterArithmeticCapture.guard op|DImmediate op=>NutProof.IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.guard op|DBase op=>NutProof.IMBaseAddCapture.IMBaseAddCapture.guard op
|DBitwise op=>ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard op
|DBranch n=>nth 32868%num[::32868%num;32843%num;32818%num;32768%num;32793%num;32743%num]n
|DStore n=>nth 30795%num[::30795%num;30547%num;30298%num;28098%num]n
|DFence=>30269%num
|DLoad n=>nth 32400%num[::32400%num;32041%num;31682%num;28347%num;31377%num;31021%num;28704%num]n
|DPC n=>nth 33911%num[::33911%num;33018%num;32893%num]n
|DSystem n=>nth 30276%num[::30276%num;30289%num]n end.
Definition catalogue:seq(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_row*dispatch):=[::(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33445,DBitwise ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F0);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33522,DBitwise ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F1);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33599,DBitwise ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F2);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34278,DBitwise ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F3);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34352,DBitwise ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F4);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34426,DBitwise ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F5);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_22386,DM NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpREMUW);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_22472,DM NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpREMW);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_22568,DM NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpDIVUW);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_22654,DM NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpDIVW);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_22754,DM NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpMULW);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_22838,DM NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpREMU);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_22919,DM NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpREM);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23013,DM NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpDIVU);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23094,DM NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpDIV);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23191,DM NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpMULHU);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23269,DM NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpMULHSU);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23352,DM NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpMULH);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23433,DM NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.OpMUL);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098,DStore 3);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28347,DLoad 3);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28704,DLoad 6);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_29060,DRegister NutProof.IMRegisterArithmeticCapture.IMRegisterArithmeticCapture.OpSRAW);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_29145,DRegister NutProof.IMRegisterArithmeticCapture.IMRegisterArithmeticCapture.OpSUBW);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_29230,DRegister NutProof.IMRegisterArithmeticCapture.IMRegisterArithmeticCapture.OpSRLW);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_29314,DRegister NutProof.IMRegisterArithmeticCapture.IMRegisterArithmeticCapture.OpSLLW);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_29398,DWordAdd NutProof.WordAddCaptureCausality.WordAddCaptureCausality.OpADDW);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_29483,DRegister NutProof.IMRegisterArithmeticCapture.IMRegisterArithmeticCapture.OpSRA);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_29563,DRegister NutProof.IMRegisterArithmeticCapture.IMRegisterArithmeticCapture.OpSRL);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_29641,DRegister NutProof.IMRegisterArithmeticCapture.IMRegisterArithmeticCapture.OpSLL);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_29719,DImmediate NutProof.IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.OpSRAIW);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_29801,DImmediate NutProof.IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.OpSRLIW);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_29881,DImmediate NutProof.IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.OpSLLIW);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_29962,DImmediate NutProof.IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.OpSRAI);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30039,DImmediate NutProof.IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.OpSRLI);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30114,DImmediate NutProof.IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.OpSLLI);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30189,DWordAdd NutProof.WordAddCaptureCausality.WordAddCaptureCausality.OpADDIW);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30269,DFence);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30276,DSystem 0);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30289,DSystem 1);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30298,DStore 2);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30547,DStore 1);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30795,DStore 0);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31021,DLoad 5);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31377,DLoad 4);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31682,DLoad 2);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32041,DLoad 1);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32400,DLoad 0);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743,DBranch 5);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768,DBranch 3);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793,DBranch 4);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818,DBranch 2);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843,DBranch 1);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32868,DBranch 0);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893,DPC 2);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33018,DPC 1);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33131,DRegister NutProof.IMRegisterArithmeticCapture.IMRegisterArithmeticCapture.OpSRA);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33211,DRegister NutProof.IMRegisterArithmeticCapture.IMRegisterArithmeticCapture.OpSUB);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33289,DRegister NutProof.IMRegisterArithmeticCapture.IMRegisterArithmeticCapture.OpSRL);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33367,DRegister NutProof.IMRegisterArithmeticCapture.IMRegisterArithmeticCapture.OpSLL);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33676,DRegister NutProof.IMRegisterArithmeticCapture.IMRegisterArithmeticCapture.OpSLTU);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33754,DRegister NutProof.IMRegisterArithmeticCapture.IMRegisterArithmeticCapture.OpSLT);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33834,DBase NutProof.IMBaseAddCapture.IMBaseAddCapture.OpADD);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33911,DPC 0);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33982,DImmediate NutProof.IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.OpLUI);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34051,DImmediate NutProof.IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.OpSRAI);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34128,DImmediate NutProof.IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.OpSRLI);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34203,DImmediate NutProof.IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.OpSLLI);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34500,DImmediate NutProof.IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.OpSLTIU);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34575,DImmediate NutProof.IMImmediateArithmeticCapture.IMImmediateArithmeticCapture.OpSLTI);(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34651,DBase NutProof.IMBaseAddCapture.IMBaseAddCapture.OpADDI)].
Lemma catalogue_rows:map fst catalogue=NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows.
Proof. reflexivity. Qed.
Theorem actual_dispatch {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)row:
 List.In row NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows ->is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id row)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists code,List.In(row,code)catalogue /\is_zero(Store.acc(guard code)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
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
   exact(ReferenceIMMaskAlias.ReferenceIMMaskAlias.selected_alias view NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33131 NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_29483 ltac:(unfold NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows;do 56 right;left;reflexivity)ltac:(unfold NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows;do 27 right;left;reflexivity)Logic.eq_refl Logic.eq_refl Active).
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact(ReferenceIMMaskAlias.ReferenceIMMaskAlias.selected_alias view NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33289 NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_29563 ltac:(unfold NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows;do 58 right;left;reflexivity)ltac:(unfold NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows;do 28 right;left;reflexivity)Logic.eq_refl Logic.eq_refl Active).
 - injection Same as Row Code. subst row code.
   exact(ReferenceIMMaskAlias.ReferenceIMMaskAlias.selected_alias view NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33367 NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_29641 ltac:(unfold NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows;do 59 right;left;reflexivity)ltac:(unfold NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows;do 29 right;left;reflexivity)Logic.eq_refl Logic.eq_refl Active).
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
   exact(ReferenceIMMaskAlias.ReferenceIMMaskAlias.selected_alias view NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34051 NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_29962 ltac:(unfold NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows;do 65 right;left;reflexivity)ltac:(unfold NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows;do 33 right;left;reflexivity)Logic.eq_refl Logic.eq_refl Active).
 - injection Same as Row Code. subst row code.
   exact(ReferenceIMMaskAlias.ReferenceIMMaskAlias.selected_alias view NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34128 NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30039 ltac:(unfold NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows;do 66 right;left;reflexivity)ltac:(unfold NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows;do 34 right;left;reflexivity)Logic.eq_refl Logic.eq_refl Active).
 - injection Same as Row Code. subst row code.
   exact(ReferenceIMMaskAlias.ReferenceIMMaskAlias.selected_alias view NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34203 NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30114 ltac:(unfold NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows;do 67 right;left;reflexivity)ltac:(unfold NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows;do 35 right;left;reflexivity)Logic.eq_refl Logic.eq_refl Active).
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
 - injection Same as Row Code. subst row code.
   exact Active.
Qed.
Print Assumptions actual_dispatch.
End IMActualInstructionDispatch.
