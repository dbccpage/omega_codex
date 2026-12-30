import Gln.Results.Clauses.EtaleCohomology.SmoothProper.LFunctionSteps
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.DeRhamPure
import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilConjectures

set_option autoImplicit false

open Filter MainClauses.ArithmeticGeometry.PureGeometricRepresentations

namespace MainClauses.ArithmeticGeometry.Proper

theorem motive : St_Summand → St_Motive := fun summand k _ X f d hf ℓ prime i => by
  have : IsAlgClosure k CharactersWithLocalConditions.Qb := ⟨inferInstance, .tower_top (K := ℚ) k⟩
  obtain ⟨Y, g, var, sum⟩ := summand k f d hf.1 hf.2
  obtain ⟨b, P, W⟩ := Etale.weilConjectures k Y g d var
  obtain ⟨ρ', coh'⟩ := W.cohomology ℓ i
  refine (sum CharactersWithLocalConditions.Qb ℓ i _ ρ' coh').imp_right fun sum r ρ coh => ⟨⟨fun c => ?_, ?_⟩, fun above => ?_⟩
  · obtain ⟨σ⟩ := Etale.nonempty_ringEquiv ℓ
    exact ((st_image k c ℓ r _ ρ ρ').2 (sum r ρ coh).isImage).1 ((pureMotives.2.2.2.2.1 k c Y g d var ℓ σ i).2 _ ρ' coh').1
  · filter_upwards [W.good, ReciprocityAllWeights.EtaleCohomologyOfVarieties.GoodReductionPurity.eventually_away k prime.out.ne_zero] with v good away s ⟨𝔓, max, lies, frob⟩ α root σ
    have root := ((sum r ρ coh).isImage.isRoot _ root).map (f := σ.toRingHom)
    rw [((W.independent ℓ i _ ρ' coh').2.2 v good away 𝔓 max lies).2 s frob, Polynomial.map_map, RingHom.ext_int (.comp _ _) (algebraMap ℤ ℂ)] at root
    have := W.pure i v good (σ α) ((Polynomial.mem_roots ((W.monic i v good).1.map _).ne_zero).2 root)
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  · obtain ⟨S, T, one, -⟩ := sum r ρ coh
    have le := (Matrix.rank_mul_le_left T S).trans T.rank_le_width
    rw [one, Matrix.rank_one, Fintype.card_fin, W.above i above] at le
    exact Nat.le_zero.1 le

theorem hasseWeilSerre_of : St_Motive → St_Frobenius → St_System → HasseWeilSerre := fun mot frob sys k _ X f d hf i => by
  obtain ⟨P, has⟩ := frob k X f d hf i
  obtain ⟨b, ρ₀, coh₀⟩ := (mot k X f d hf 2 i).1
  have rank (ℓ : ℕ) [Fact ℓ.Prime] (r) (ρ : Rep k ℓ r) (coh : ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i ρ) : r = b := by
    obtain ⟨σ₀⟩ := Etale.nonempty_ringEquiv 2
    obtain ⟨σ⟩ := Etale.nonempty_ringEquiv ℓ
    have := Etale.infinite_places k
    obtain ⟨v, e₀, e⟩ := (Eventually.and (has 2 σ₀ b ρ₀ coh₀) (has ℓ σ r ρ coh)).exists
    obtain ⟨g, frob⟩ := Projector.exists_isFrobenius v
    simpa only [Polynomial.natDegree_map, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using congrArg Polynomial.natDegree ((e g frob).trans (e₀ g frob).symm)
  have ex (ℓ : ℕ) [Fact ℓ.Prime] : ∃ ρ : Rep k ℓ b, ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i ρ := by
    obtain ⟨r, ρ, coh⟩ := (mot k X f d hf ℓ i).1
    obtain rfl := rank ℓ r ρ coh
    exact ⟨ρ, coh⟩
  obtain ⟨S, A, U, D, m, side, all⟩ := sys k i b P (fun _ _ => ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i) ex (fun ℓ _ ρ coh => ((mot k X f d hf ℓ i).2 b ρ coh).1) fun ℓ _ σ => has ℓ σ b
  exact ⟨b, fun ℓ _ => ⟨ex ℓ, rank ℓ⟩, ((mot k X f d hf 2 i).2 b ρ₀ coh₀).2, A, U, D, m, S, P, side, all⟩

end MainClauses.ArithmeticGeometry.Proper
