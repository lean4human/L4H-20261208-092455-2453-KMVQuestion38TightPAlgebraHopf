import Mathlib.RingTheory.HopfAlgebra.Convolution

open scoped TensorProduct

universe u

/-- A linear, multiplicative involution on a possibly nonunital scalar algebra. -/
structure KMVQ38TightHopf.Involution (K : Type) (B : Type u) [Field K]
    [NonUnitalCommRing B] [Module K B] where
  hom : B →ₙₐ[K] B
  involutive : Function.Involutive hom

/-- The product with four ordered coefficients from the cited representation law. -/
def KMVQ38TightHopf.pProduct {K : Type} {B : Type u} [Field K]
    [NonUnitalCommRing B] [Module K B]
    (p : Fin 4 → K) (s : KMVQ38TightHopf.Involution K B) (x y : B) : B :=
  p 0 • (x * y) + p 1 • (x * s.hom y) +
    p 2 • (s.hom x * y) + p 3 • (s.hom x * s.hom y)

/-- The representing map takes source multiplication to the chosen product. -/
def KMVQ38TightHopf.RepresentsProduct {K A : Type} {B : Type u} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [NonUnitalCommRing B] [Module K B]
    (p : Fin 4 → K) (s : KMVQ38TightHopf.Involution K B) (ρ : A →ₗ[K] B) : Prop :=
  ∀ a b, ρ (a * b) = KMVQ38TightHopf.pProduct p s (ρ a) (ρ b)

/-- The tight universal map is initial among representations for the same coefficients. -/
def KMVQ38TightHopf.IsTight {K A B : Type} [Field K]
    [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalCommRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (p : Fin 4 → K) (s : KMVQ38TightHopf.Involution K B) (ρ : A →ₗ[K] B) : Prop :=
  KMVQ38TightHopf.RepresentsProduct p s ρ ∧
    ∀ (C : Type) [NonUnitalCommRing C] [Module K C]
      [IsScalarTower K C C] [SMulCommClass K C C]
      (t : KMVQ38TightHopf.Involution K C) (σ : A →ₗ[K] C),
      KMVQ38TightHopf.RepresentsProduct p t σ → ∃! f : B →ₙₐ[K] C,
        (∀ x, f (s.hom x) = t.hom (f x)) ∧ ∀ a, f (ρ a) = σ a

/-- Some choice of coefficients gives an injective associative commutative representation. -/
def KMVQ38TightHopf.AdmitsFaithfulRepresentation (K A : Type) [Field K]
    [NonUnitalNonAssocRing A] [Module K A] : Prop :=
  ∃ (p : Fin 4 → K) (B : Type) (_ : NonUnitalCommRing B) (_ : Module K B)
    (_ : IsScalarTower K B B) (_ : SMulCommClass K B B)
    (s : KMVQ38TightHopf.Involution K B) (ρ : A →ₗ[K] B),
    KMVQ38TightHopf.RepresentsProduct p s ρ ∧ Function.Injective ρ

/-- Natural group isomorphisms between the Hopf points and all automorphisms after base change. -/
structure KMVQ38TightHopf.RepresentsAut (K A H : Type) [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [CommRing H] [HopfAlgebra K H] where
  points : ∀ (R : Type) [CommRing R] [Algebra K R],
    (H →ₐ[K] R) ≃ {g : R ⊗[K] A →ₙₐ[R] R ⊗[K] A // Function.Bijective g}
  map_mul : ∀ (R : Type) [CommRing R] [Algebra K R] (χ ψ : H →ₐ[K] R)
    (x : R ⊗[K] A),
    (points R ((WithConv.toConv χ * WithConv.toConv ψ).ofConv)).val x =
      (points R χ).val ((points R ψ).val x)
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (χ : H →ₐ[K] R) (x : R ⊗[K] A),
    let baseChange := TensorProduct.map f.toLinearMap (LinearMap.id : A →ₗ[K] A)
    (points S (f.comp χ)).val (baseChange x) = baseChange ((points R χ).val x)

/-- Perfection means that the pair products span the entire algebra. -/
def KMVQ38TightHopf.IsPerfect (K A : Type) [Field K] [NonUnitalNonAssocRing A]
    [Module K A] : Prop :=
  Submodule.span K (Set.range fun pair : A × A => pair.1 * pair.2) = ⊤

/-- Question 38, first sentence, on the affirmative existence interpretation in Type 0. -/
def wishpool_target_prop : Prop :=
  ∀ (K A : Type) [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (n : ℕ) (b : Module.Basis (Fin n) K A),
    (∀ i j, i ≠ j → b i * b j = 0 ∧ b j * b i = 0) →
    KMVQ38TightHopf.IsPerfect K A → KMVQ38TightHopf.AdmitsFaithfulRepresentation K A →
    ∃ (H : Type) (_ : CommRing H) (_ : HopfAlgebra K H)
      (_ : KMVQ38TightHopf.RepresentsAut K A H)
      (p : Fin 4 → K) (T : Type) (_ : NonUnitalCommRing T) (_ : Module K T)
      (_ : IsScalarTower K T T) (_ : SMulCommClass K T T)
      (s : KMVQ38TightHopf.Involution K T) (ρ : A →ₗ[K] T),
      KMVQ38TightHopf.IsTight p s ρ ∧ Function.Injective ρ ∧
        ∃ f : T →ₙₐ[K] H, Function.Bijective f
