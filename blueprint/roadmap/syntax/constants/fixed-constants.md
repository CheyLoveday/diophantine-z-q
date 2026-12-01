# The prescribed fixed constants

The specification binds the following named fixed integer expressions, in this order:

| Constant | Definition |
| --- | --- |
| $P_s$ | $\prod_{p\le324,\ p\text{ prime}}p$ |
| $W$ | $4P_s$ |
| $H_{\rm cat}$ | $\mathrm{catalogue\_product}(W,22,324)$ |
| $H_{\max}$ | $\mathrm{catalogue\_max}(W,22,324)$ |
| $N_s$ | $P_sH_{\rm cat}$ |
| $M_0$ | $\mathrm{least\_formal\_multiple}(N_s)$ |
| $c_*$ | $4M_0$ |
| $\ell$ | $12\,P_s^{2916}H_{\rm cat}^{732}$ |
| $F$ | $324!$ |
| $D$ | $F\cdot3^{256F^4}$ |
| $G_0$ | $116064000000$ |
| $E_0$ | $10(DG_0)^2$ |
| $R$ | $\max(D,H_{\max},c_*,10^{12})$ |
| $Q$ | $R^{RE_0}$ |
| $B_{\rm cm}$ | $D^2\,3^{21000D^2}+1$ |
| $C_{\rm cm}$ | $2B_{\rm cm}+4096\bigl((1028+5D)+84000D^2\bigr)$ |
| $A_{\rm ht}$ | $2\cdot10^{13}\cdot\max(1,C_{\rm cm},Q^{17})$ |
| $T$ | $(48A_{\rm ht})^{13}$ |

The saved specification stores $P_s$ and $W$ as decimal literals; here they are defined by
the displayed products, and their decimal values are a separate finite check. The five
further constants $\mathrm{integer\_constant}_0,\dots,\mathrm{integer\_constant}_4$ are the
nontrivial integer constants of the natural precision polynomial, bound by the
model-evaluation translation (they are $4$, $2$, $3$, the program literal $c_3$, and $1399$).
Here $c_3$ is the code of the wrapper program written for this construction, with
$1399<c_3<2^{2^{24}}$ ([size of the program literal](../../compiler/natural/universal/wrapper-code-size.md));
it is not the saved literal of the manuscript.

$A_{\rm ht}$ is $H_6(S;R)$ of the six-contact estimate at this $R$, and $T$ is the cutoff of
the finite guard. No constant in the table except $G_0$ is evaluated in the proof; the
size chapter bounds them symbolically.

This is a definition.

## Names in the saved specification

| Constant | Saved specification |
| --- | --- |
| $P_s$ | `P0` |
| $W$ | `W` |
| $H_{\rm cat}$ | `Hproduct` |
| $H_{\max}$ | `Hmax` |
| $N_s$ | `Ns` |
| $M_0$ | `M` |
| $c_*$ | `cstar` |
| $\ell$ | `ell` |
| $F$ | `F` |
| $D$ | `D` |
| $G_0$ | `G0` |
| $E_0$ | `E0` |
| $R$ | `R` |
| $Q$ | `Q` |
| $B_{\rm cm}$ | `Bcm` |
| $C_{\rm cm}$ | `Ccm` |
| $A_{\rm ht}$ | `Aheight` |
| $T$ | `T` |

## Depends on

- [Fixed integer expressions](fixed-integer-expressions.md)

## Sources

- [Appendix C.1](../../../sources/syntax-locators.md#appendix-c1-scalar-nodes)
- [Section 2.2](../../../sources/syntax-locators.md#section-22-catalogue-and-formal-multiple)
- [Saved specification](../../../sources/syntax-locators.md#saved-specification)
