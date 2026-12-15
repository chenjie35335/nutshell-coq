From NutProof Require OriginalALUAssertion OriginalLSUAssertion OriginalX0Assertion OriginalCSRIdAssertions OriginalTLBLevelZeroAssertion OriginalIBF101ProtocolConditional IMCLegalCSRWidthEventEndpoints IMCNormalNetGeneratedEndpoints.
Module IMCStageTwoCertificates.
(* Certificate bundle: eight unconditional assertions, the local input protocol
   assertion, 37 CSR/event/width assertions, and 35 joint PC/RF/memory assertions.
   Each certificate retains its own explicitly stated run conditions. This
   bundle introduces no new axiom and does not assert unconditional validity
   for an assertion proved under a program or observation boundary. *)
Definition all81_certificates :=
 (@OriginalCSRIdAssertions.OriginalCSRIdAssertions.nutcore_assert40,
  @OriginalCSRIdAssertions.OriginalCSRIdAssertions.nutcore_assert41,
  @OriginalCSRIdAssertions.OriginalCSRIdAssertions.nutcore_assert42,
  @OriginalCSRIdAssertions.OriginalCSRIdAssertions.nutcore_assert43,
  @NutProof.OriginalX0Assertion.nutcore_assert77,
  @OriginalTLBLevelZeroAssertion.OriginalTLBLevelZeroAssertion.nutcore_assert94,
  @NutProof.OriginalLSUAssertion.nutcore_assert98,
  @NutProof.OriginalALUAssertion.nutcore_assert99,
  @OriginalIBF101ProtocolConditional.OriginalIBF101ProtocolConditional.generated_assert101,
  @IMCLegalCSRWidthEventEndpoints.IMCLegalCSRWidthEventEndpoints.all37_certificates,
  @IMCNormalNetGeneratedEndpoints.IMCNormalNetGeneratedEndpoints.all35_certificates).
Print Assumptions all81_certificates.
End IMCStageTwoCertificates.
