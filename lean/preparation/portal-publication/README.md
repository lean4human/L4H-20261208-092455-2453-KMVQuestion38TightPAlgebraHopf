# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kaygorodov–Martín González–Viruel Question 38 (first part) on faithful tight p-algebras and automorphism Hopf algebras

## Original statement

    Let $K$ be a field and $A$ a finite-dimensional evolution $K$-algebra. Thus $A$ has a bilinear multiplication and a natural basis $(e_i)$ with $e_i e_j=0$ for $i\ne j$. Assume $A$ is perfect, meaning $A^2=\operatorname{span}_K\{ab\mid a,b\in A\}=A$.
    
    On an associative commutative $K$-algebra $B$ with a $K$-linear multiplicative involution $x\mapsto x^*$, an ordered quadruple $p=(\lambda_0,\lambda_1,\lambda_2,\lambda_3)\in K^4$ defines the product
    
    $$
    p_B(x,y)=\lambda_0 xy+\lambda_1 xy^*+\lambda_2 x^*y+\lambda_3 x^*y^*.
    $$
    
    A representation for $p$ is a $K$-linear map $\rho\colon A\to B$ satisfying $\rho(ab)=p_B(\rho(a),\rho(b))$ for all $a,b\in A$. It is faithful if $\rho$ is injective. A tight universal $p$-algebra $T_p$ carries an involution and a representation $\rho_p\colon A\to T_p$. Each representation for the same $p$ factors through $\rho_p$ by a unique $K$-linear multiplicative map commuting with the involutions. The tight algebra is faithful if $\rho_p$ is injective.
    
    Write $\mathbf{Aut}(A)$ for the group functor with $\mathbf{Aut}(A)(R)=\operatorname{Aut}_{R\text{-alg}}(R\otimes_K A)$ for each commutative unital $K$-algebra $R$. A commutative Hopf $K$-algebra $H$ represents this functor when its unital algebra maps $\operatorname{Hom}_{K\text{-alg}}(H,R)$ identify naturally with these full automorphism groups, with convolution corresponding to composition.
    
    If $A$ admits a faithful representation for some $p$, must there exist a choice of coefficients $q\in K^4$ for which $T_q$ is faithful and there is a bijective $K$-linear multiplicative map from $T_q$ to a representing Hopf algebra $H$?

## Source or original work

    Ivan Kaygorodov, Cándido Martín González and Antonio Viruel, Evolution algebras: a survey of results and a list of open problems, arXiv:2610.22248v1 (2026). §2.2.5, Question 38 (Hopf algebras and representations), first sentence, p. 25.

## Definitions and assumptions

    The field $K$ has arbitrary characteristic and the natural basis may have any finite size. The four coefficients are independent. Representation algebras and tight universal algebras may lack a unit. The comparison is on the underlying $K$-algebras and transports the unit of $H$ to $T_q$. The Lean target takes $K$, $A$, $H$, and all representation and scalar extension algebras in $\mathrm{Type}\,0$. This formalizes the existential reading of the first sentence of Question 38 under the stated faithful representation hypothesis.
