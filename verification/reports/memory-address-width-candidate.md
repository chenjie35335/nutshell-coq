# Memory address-width alignment candidate (assertions 80 and 82)

Status: source-level proof obligation; **not** a proved reachable counterexample and not a discharged original assertion.

The configured core is XLEN=64, VAddrBits=39 and PAddrBits=32 (`src/main/scala/nutcore/NutCore.scala`). `UnpipelinedLSU.scala:370` uses `addr(VAddrBits-1,0)` for an XLEN64 memory request. The formal report in `NutCore.scala:181–229` stores that 39-bit request address and reports `SignExt(addr,64)` on a response. The checked `DUTMemoryRequestRouting.request_103_source` contract exposes the actual 39-bit route to node45254; the actual report-capture and old-RAM-head contracts preserve that reported value.

The original frontend assumption (`Frontend.scala:135–142`) restricts instruction classes. It does not add a canonical-address or low-address bound. Consequently, final equality with a full 64-bit reference effective address requires an actual proved architectural/address relation, or a reachable-counterexample analysis. A mathematical address such as 2^39 is not preserved by truncate39 followed by signextend64, but this observation alone does not establish a legal evaluated processor trace with a matching enabled checker event.

Remaining evidence needed:

- Bind DUT request address to the source operands and instruction of the same real owner token.
- Bind the corresponding reference request to that same instruction and prestate.
- Determine whether actual traps/environment semantics suppress the relevant enabled observation.
- If equality is violated, construct a successful generated run satisfying the existing assumptions and retain the affected original admission.

No new address-range, bus-protocol, privilege, or canonical-address assumption is added to a proof. Assertions80/82 remain open.
