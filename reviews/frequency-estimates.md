# Independent AI review of the test-function frequency estimates

An OpenAI Codex AI reviewer inspected the proofs in `FrequencyPackets.lean`, `PacketSums.lean` and `TestBesov.lean`. A different AI worker wrote these modules. This reviewer wrote the spatial slicing and dilation lemmas, which lie outside this independent review.

The inverse Fourier transform of the translated frequency envelope in `wavePacket_apply` gives the phase with a positive sign. The difference of the positive and negative packets, multiplied by $(2i)^{-1}$, therefore produces exactly the real sine with argument $2\pi 2^k x_1$. The source uses $k=1,\ldots,N$. Lean indexes the same list by the exponents $k+1$ for $0\le k<N$. The identity in `TestBesov.lean` uses the Fourier transform of the spatial cutoff, so Fourier inversion recovers the very cutoff used in the local oscillation proof.

For the band with support between $2^j$ and $4\cdot2^j$, modulation frequencies at least twice the outer radius leave a frequency gap of at least half the modulation frequency. The volume bound and Schwartz decay with exponent equal to the dimension give the source's large-modulation estimate. Below half the inner radius, the Lean proof uses Schwartz decay of order one higher than the dimension. Multiplication by the volume of the band then gives a factor $2^{-j}$. This replaces the gradient argument used for this range in the paper. The intermediate range uses the full Fourier-envelope L¹ mass. These three bounds suffice uniformly for every signed modulation in the finite sum. The geometric sum over the high blocks is bounded by four and the low-block estimate is summable. The constant in `testFunction_besov_uniform` is independent of $N$ and the high-block index.

The reviewer ran `lake env lean ../negative-dev/review.lean` in the project root with the pinned toolchain. The argument was a temporary file containing the following commands, which can also be run from any project-local Lean file.

```lean
import Mazya.TestBesov
#print axioms Mazya.norm_projection_packet_gap
#print axioms Mazya.wavePacket_apply
#print axioms Mazya.band_packet_below
#print axioms Mazya.band_packet_above
#print axioms Mazya.uniform_besov_sinePackets
#print axioms Mazya.testFunction_besov_uniform
```

Lean exited with status zero and reported the same three transitive axioms for each declaration.

```text
'Mazya.norm_projection_packet_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mazya.wavePacket_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mazya.band_packet_below' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mazya.band_packet_above' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mazya.uniform_besov_sinePackets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mazya.testFunction_besov_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
```
