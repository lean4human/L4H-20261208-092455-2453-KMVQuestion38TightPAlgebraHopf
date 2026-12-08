-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.QuadraticForms.EvolutionAlgebras.TightPAlgebraHopfRefutation

open D5.S3.QuadraticForms.EvolutionAlgebras.TightPAlgebraHopfRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro affirmative
  apply result
  intro K A _ _ _ _ _ n b natural perfect faithful
  have faithfulTarget : KMVQ38TightHopf.AdmitsFaithfulRepresentation K A := by
    obtain ⟨p, B, ring, space, tower, commute, star, ρ, represents, injective⟩ := faithful
    exact ⟨p, B, ring, space, tower, commute, ⟨star.hom, star.involutive⟩, ρ,
      represents, injective⟩
  obtain ⟨H, hopfRing, hopf, aut, p, T, ring, space, tower, commute, star, ρ,
    tight, injective, iso⟩ :=
    affirmative K A n b natural perfect faithfulTarget
  refine ⟨H, hopfRing, hopf, ⟨aut.points, aut.map_mul, aut.natural⟩,
    p, T, ring, space, tower, commute, ⟨star.hom, star.involutive⟩, ρ, ?_, injective, iso⟩
  refine ⟨tight.1, ?_⟩
  intro C _ _ _ _ involution σ represents
  exact tight.2 C ⟨involution.hom, involution.involutive⟩ σ represents
