# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bala’s supercongruence conjecture for OEIS A347857

## Original statement

    For each nonnegative integer $m$, define
    $$a(m)=\frac{(6m)!}{(3m)!\,(2m)!}\,\frac{\Gamma(1+3m/2)}{\Gamma(1+5m/2)}.$$
    Show that for every prime $p\ge 5$ and all positive integers $n$ and $k$,
    $$a(np^k)\equiv a(np^{k-1})\pmod{p^{3k}}.$$

## Source or original work

    Peter Bala proposed the supercongruence in the original text of OEIS A347857 on September 18, 2021. Roberto Blanco Gómez proves it for the full range in Corollary 1.4(a) of his October 2026 preprint. Corollary 1.5 of that preprint establishes the integrality of the sequence.

## Definitions and assumptions

    The factorials $(6m)!$, $(3m)!$, and $(2m)!$ are ordinary factorials. The fractional factorials use the real Gamma function via $x!=\Gamma(1+x)$. Both quotients in $a(m)$ are exact real quotients. The congruence compares the exact integer values of the two terms and asserts $p^{3k}\mid a(np^k)-a(np^{k-1})$ in $\mathbb{Z}$.
