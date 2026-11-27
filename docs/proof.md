# Proof of Theorem 1

Vjekoslav Kovač's Theorem 1 distinguishes two operators on the same concrete space in every positive dimension. Write $A_{x,r}$ for Lebesgue averaging over the open Euclidean ball $B(x,r)$. For a complex-valued input $f$, the operators are

$$
M^\diamond f(x)=\sup_{r>0}\left\| A_{x,r}\!\left[f(y)\frac{y-x}{|y-x|}\right]\right\|_{\mathbb C^n},
\qquad
M^\sharp f(x)=\sup_{r>0} A_{x,r}|f-A_{x,r}f|.
$$

The direction at zero is set to zero. Both suprema range over positive real radii and can take the value infinity. A bounded operator must admit a single finite constant controlling every input in the space, and the output must have a representative in the space that agrees almost everywhere with the actual nonnegative maximal function. [Original paper, §§1–3](https://arxiv.org/pdf/2605.17663v2)

## The space and its frequency projections

Fix $n\ge1$ and a nonincreasing $\varphi\in C^\infty(\mathbb R)$ equal to 1 on $(-\infty,1]$ and to 0 on $[2,\infty)$. Write $P_{\le0}$ for the multiplier $\varphi(|\xi|)$ and $P_j$ for the multiplier $\varphi(|\xi|/2^j)-\varphi(|\xi|/2^{j-1})$, $j\ge1$. For a Lebesgue $L^2(\mathbb R^n;\mathbb C)$ class, put

$$
b(f)=\|P_{\le0}f\|_\infty+\sup_{j\ge1}\|P_jf\|_\infty,
\qquad
B=\{f:b(f)<\infty\},\qquad
\|f\|_B=b(f)+\|f\|_2.
$$

Here each $L^\infty$ norm is an essential supremum. In Lean, band index $k=0,1,\ldots$ corresponds to $j=k+1$. The literal projections in the theorem are convolutions with the inverse Fourier transforms of the given symbols. Plancherel and approximation by Schwartz functions identify these with the corresponding $L^2$ multipliers. The partial sums converge to the input in $L^2$. Translation preserves the norm. For completeness, a $B$-Cauchy sequence has an $L^2$ limit, and continuity of each convolution evaluation passes the uniform bounds on its frequency pieces to the limit. [Definitions](../Mazya/Definitions.lean) · [Multipliers](../Mazya/Multipliers.lean) · [Reconstruction](../Mazya/Reconstruction.lean) · [Translations](../Mazya/Translations.lean) · [Completeness](../Mazya/Completeness.lean)

## The upper bound for $M^\diamond$

Let $K_r$ be the normalized signum kernel on the radius-$r$ ball. For the $k$-th Lean band, choose an auxiliary Schwartz kernel $h$ whose multiplier equals one on that band's support and vanishes at zero. Cancellation of $K_r$ bounds $\|K_r*h\|_1$ by $r\|\nabla h\|_1$. Cancellation of $h$ gives the complementary bound by integrating its first absolute moment against the translation estimate for $K_r$. Lean proves the needed estimate for the signum kernel directly. The contribution from crossing the unit sphere is controlled by the volume of a thin spherical shell. Inside the ball the change in direction is bounded using $|x|^{-1}$ in dimensions $n\ge2$. In dimension one the sign can change only near zero. Scaling the two estimates gives a constant $C=C(n,\varphi)$ such that

$$
\|A_{x,r}[P_{k+1}f(y)\operatorname{dir}(y-x)]\|
\le C\min\{2^kr,(2^kr)^{-1}\}\,b(f).
$$

The low block costs at most $b(f)$, and the sum of the displayed weights is at most 4 for every $r>0$. For fixed $x,r$ the vector average is a bounded linear map into $\mathbb C^n$ on $L^2$, so the estimates pass from partial sums to $f$. Taking the supremum in $r$ gives $M^\diamond f(x)\le(1+4C)b(f)$. The uniform L¹ bounds for the projection kernels give a finite $E=E(n,\varphi)$ with $b(g)\le E\|g\|_\infty$ for bounded $L^2$ inputs. [Kernel translation estimate](../Mazya/SignumBV.lean) · [Auxiliary kernel estimates](../Mazya/AuxiliaryEstimates.lean) · [Band estimate](../Mazya/BandEndpoint.lean) · [Summation](../Mazya/DiamondEndpoint.lean) · [Embedding](../Mazya/Embedding.lean)

For the $L^2$ term, $M^\diamond f$ is dominated by the uncentered Hardy–Littlewood maximal function $H(|f|)$. The formalization adapts the Vitali covering proof from the Carleson project. For $u\ge0$, the distribution at height $2t$ satisfies $t|\{Hu>2t\}|\le4^n\int_{u>t}u$. Integration in $t$ by the layer-cake formula gives $\|Hu\|_2^2\le8\,4^n\|u\|_2^2$. Fixed-radius signum averages are continuous in the center by dominated convergence away from the center and sphere, both null sets. Thus the supremum of their norms is measurable. The resulting $L^2$ representative, together with the previous endpoint estimate, gives a $B$-bound with constant $\max\{E(1+4C),\sqrt{8\,4^n}\}$. [Carleson covering proof](https://github.com/fpvandoorn/carleson/blob/f7487cc9da4d1e73f009dc0280cd5b958f3e2c78/Carleson/ToMathlib/HardyLittlewood.lean) · [Covering](../Mazya/Covering.lean) · [Hardy–Littlewood estimate](../Mazya/HardyLittlewood.lean) · [Diamond on L²](../Mazya/DiamondL2.lean) · [Combined bound](../Mazya/Boundedness.lean)

## Failure of boundedness for $M^\sharp$

Take a smooth compact cutoff $\psi$ equal to one on $B(0,2)$ and supported in the closed radius-three ball. Set $S_N(t)=\sum_{j=1}^N\sin(2\pi2^jt)$ and $F_N(x)=\psi(x)S_N(x_1)$. Each sine is a difference of two modulations. Away from a given frequency band the shifted Fourier transform of $\psi$ decays rapidly. The nearby bands admit a uniform bound. Summing the resulting dyadic estimates in both directions gives $b(F_N)\le C_0$ independently of $N$. The second moment of $S_N$ and a coordinate slice of the support give $\|F_N\|_2\le C_1\sqrt N$. [Frequency estimates](../Mazya/FrequencyPackets.lean) · [Summation](../Mazya/PacketSums.lean) · [Concrete test inputs](../Mazya/TestFunctions.lean) · [Uniform input bound](../Mazya/TestBesov.lean)

The paper invokes Zygmund for the $L^1$ size of $S_N$. Here a quarter-period translation negates its lowest-frequency term and preserves the others. Averaging the translated and original powers yields $\int_0^1 S_N^2=N/2$ and $\int_0^1 S_N^4\le2N^2$. These bounds, oddness and periodicity imply $\int_t^{t+1}|S_N-a|\ge\sqrt N/16$ for every $a,t\in\mathbb R$. For $x\in B(0,1)$ a coordinate cylinder of length one lies in $B(x,1)$, where $F_N=S_N(y_1)$. Taking $a$ to be the real part of the ball average gives $M^\sharp F_N(x)\ge c_n\sqrt N$ with $c_n>0$. [Lacunary moments](../Mazya/Lacunary.lean) · [Ball slicing and the lower bound](../Mazya/Negative.lean)

To detect this lower bound in $b$, use a fixed nonnegative Schwartz test $w$ with Fourier support in the unit ball and positive mass on the spatial unit ball. It is obtained by squaring the inverse transform of a real even frequency bump. If $g\in B$ has nonnegative real part almost everywhere and $\operatorname{Re}g\ge L$ almost everywhere on the unit ball, then

$$
L\int_{B(0,1)} w\le\operatorname{Re}\langle w,g\rangle
=\operatorname{Re}\langle w,P_{\le0}g\rangle
\le b(g)\int_{\mathbb R^n}w.
$$

This frequency-supported test replaces the paper's compactly supported spatial mollifier. The equality uses that the low multiplier is one on the Fourier support of $w$. [Construction of the test](../Mazya/PositiveTest.lean) · [Low-frequency pairing](../Mazya/DualTest.lean)

Finally choose $N=4^k$, $m=2k$, $f_k(x)=F_N(2^m x)$. This subsequence gives exactly $m=\lfloor\log_2 N\rfloor$. Positive dyadic dilation has uniformly bounded cost in $b$ and multiplies the $L^2$ norm by $2^{-mn/2}$, so $\sup_k\|f_k\|_B<\infty$ for $n\ge1$. Suppose $M^\sharp$ were bounded on $B$. Its outputs on $f_k$ would have uniformly bounded $B$-norms. The operator commutes with dilation. Undoing the dilation shifts $m$ high-frequency pieces into the low block and costs at most $m+1$ in $b$. The ball lower bound and the test inequality then force $c_n2^k\le D(2k+1)$ for all $k$, with fixed finite $D$, a contradiction. This proves the unboundedness conclusion of Theorem 1. The single-function assertion of Proposition 7 is outside the formalization's scope. [Positive dilation](../Mazya/BesovExpansion.lean) · [Reverse dilation](../Mazya/BesovDilation.lean) · [Scaled inputs](../Mazya/ScaledInput.lean) · [Contradiction](../Mazya/SharpUnbounded.lean)
