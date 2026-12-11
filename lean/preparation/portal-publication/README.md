# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Heralding rate bounds under photon distinguishability

## Original statement

    For every admissible Fourier or Hadamard protocol and every integer \(0\le k\le n\), take any one-photon-per-mode input \(\lvert\eta\rangle\) with exactly \(k\) distinguishability errors and any such input \(\lvert\Delta\rangle\) whose \(n\) internal labels are pairwise distinct and nonzero. The conjecture asserts
    \[
    h_n(\Phi_0)\le h_n(\lvert\eta_+\rangle\langle\eta_+\rvert)
        \le h_n(\lvert\Delta_+\rangle\langle\Delta_+\rvert).
    \]
    In particular, for the uniform random-source model with any positive number of error labels and for its orthogonal bad-bits limit, the corresponding mixture with exactly \(k\) errors satisfies
    \[
    \frac{1}{n}h_n(\Phi_0)\le h_n(\Phi_k)
        \le \frac{\gcd(k,n)}{n}\,h_n(\lvert\Delta_+\rangle\langle\Delta_+\rvert).
    \]

## Source or original work

    Jason Saied, Jeffrey Marshall, Namit Anand, and Eleanor G. Rieffel. General protocols for the efficient distillation of indistinguishable photons. Physical Review Applied, volume 23, article 034079, 2025. Section Three, subsection D, Conjecture Three dot Fourteen, equations Three dot Seventeen and Three dot Eighteen, page 18 of arXiv version four.

## Definitions and assumptions

    Use the \(n\)-point discrete Fourier transform \(F_n\) when \(n=p^d>2\), where \(p\) is prime and \(d\ge 1\). Its group \(G\) acts by cyclic translations of the mode indices. For the Sylvester Hadamard transform \(H_n=H^{\otimes d}\), use \(n=2^d\) with \(d\ge 2\), where \(H\) is the normalized two-mode Hadamard matrix. Here \(G\) acts by bitwise addition modulo two on the \(d\)-bit mode indices.
    
    A pure input of the specified form has one photon in each mode, with an internal basis label \(a_i\) in mode \(i\). The internal basis is orthonormal, label \(0\) is ideal, and the number of errors is \(\#\{i:a_i\ne 0\}\). Error labels may repeat in \(\lvert\eta\rangle\). For any such pure state \(\lvert\psi\rangle\), \(\lvert\psi_+\rangle\) is its normalized projection onto the \(G\)-invariant subspace, obtained by summing the translated input vectors and normalizing the sum.
    
    The heralding rate \(h_n(\rho)\) is the probability, after the transform, of observing an ideal output occupation pattern. A pattern is ideal if its occupation in output mode \(0\) is \(1\) and its amplitude from the input with every label equal to \(0\) is nonzero. That error-free input has density matrix \(\Phi_0\).
    
    For \(R\ge 1\), the uniform random-source mixture \(\Phi_k\) puts equal weight on all assignments with exactly \(k\) nonzero labels drawn from \(\{1,\ldots,R\}\). In the orthogonal bad-bits limit, each mode has its own distinct nonzero error label, and \(\Phi_k\) puts equal weight on all choices of the \(k\) error modes.
