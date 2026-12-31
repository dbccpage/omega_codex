import Gln.Results.AllFields.NonSemisimple.Steps
import Gln.Results.AllFields.NonSemisimple.DpstExactness
import Gln.Results.AllFields.WeilDeligne.Main
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Subquotients

set_option autoImplicit false

open NumberField Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties

noncomputable section
namespace SectionsAndComplements.Close.Gs
open LocalCorrespondence (LF lf)
open LocalCorrespondence.LF (deg)
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Place
open MainClauses.ArithmeticGeometry.Model (Geometric)

namespace Exact
variable {ℓ r s : ℕ} [Fact ℓ.Prime] {d : Fin s → ℕ} {e : (Σ i, Fin (d i)) ≃ Fin r}

theorem away {x : LF} {R : Gal(x.Kb/x.K) →* GL (Fin r) (PadicAlgCl ℓ)} {τ : ∀ i, _ →* GL (Fin (d i)) _} {V} :
    HasPieces e R τ → IsGrothendieck R V → ∃ U, (∀ i, IsGrothendieck (τ i) (U i)) ∧ Filtered e V U := by
  rintro ⟨T, hT⟩ ⟨Φ, t, frob, add, cont, ⟨s₀, d₀, ne⟩, eq⟩
  replace hT (g) := (blocks_iff e).1 (hT g)
  obtain ⟨V₁, N₁, ρ₁, eq⟩ : ∃ V₁ : WeilDeligne x (PadicAlgCl ℓ) r, T.val * V.N * T⁻¹.val = V₁.N ∧ (∀ w, T.val * V.ρ w * T⁻¹.val = V₁.ρ w) ∧
      ∀ (a : ℤ) s, deg s = 0 → (T * R (Φ ^ a * s).1.1 * T⁻¹).val = V₁.ρ (Φ ^ a * s) * IsNilpotent.exp (t s • V₁.N) := by
    refine ⟨Fontaine.conj T V, rfl, fun _ => rfl, fun a s k => (congrArg (WeightMonodromyEveryPrime.ConjugatePrimes.cj T) (eq a s k)).trans ?_⟩
    rw [map_mul, (V.nil.smul _).map_exp, WeightMonodromyEveryPrime.ConjugatePrimes.matrixConjRingHom_smul]
    rfl
  have pow (m : ℕ) : t (s₀ ^ (m + 1)) = (m + 1 : ℕ) * t s₀ := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, add _ _ (Hodge.deg_pow d₀ _) d₀, ih]; push_cast; ring
  have triN : IsTri (lev e) (lev e) V₁.N := by
    obtain ⟨m, pos, one⟩ := Hodge.finite_order V₁.smooth d₀
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
    have h := (hT (Φ ^ (0 : ℤ) * s₀ ^ (m + 1)).1.1).1
    rw [eq 0 _ (Hodge.deg_pow d₀ _), zpow_zero, one_mul, map_pow, one, one_mul, pow] at h
    exact fun a b lt => (mul_eq_zero.1 (tri_of_exp (V₁.nil.smul _) h a b lt)).resolve_left (mul_ne_zero (Nat.cast_ne_zero.2 pos.ne') ne)
  have triρ (w) : IsTri (lev e) (lev e) (V₁.ρ w) := by
    have z : deg ((Φ ^ (-deg w))⁻¹ * w) = 0 := by
      have : deg ((Φ ^ (-deg w))⁻¹ * w) = -((-deg w) • deg Φ) + deg w := rfl
      rw [this, frob]
      simp
    have h := (hT (Φ ^ (-deg w) * ((Φ ^ (-deg w))⁻¹ * w)).1.1).1.mul (tri_exp (triN.smul (t ((Φ ^ (-deg w))⁻¹ * w))).neg)
    rwa [eq _ _ z, mul_assoc, (V₁.nil.smul _).exp_mul_exp_neg_self, mul_one, mul_inv_cancel_left] at h
  have L := lists_row e
  refine ⟨fun i => ⟨blockHom (L i) V₁.ρ triρ, V₁.N.submatrix (row e i) (row e i), Subgroup.isOpen_mono (H₁ := V₁.ρ.ker) (H₂ := (blockHom (L i) V₁.ρ triρ).ker)
    (fun w m => (congrArg (submatrix · _ _) m).trans (submatrix_one _ (L i).inj)) V₁.smooth, block_nil (L i) triN V₁.nil, fun w => block_rel (L i) (triρ w) triN (V₁.rel w)⟩,
    fun i => ⟨Φ, t, frob, add, cont, ⟨s₀, d₀, ne⟩, fun a s k => ?_⟩, T,
    by rw [N₁]; exact (blocks_iff e).2 ⟨triN, fun _ => rfl⟩, fun w => by rw [ρ₁]; exact (blocks_iff e).2 ⟨triρ w, fun _ => rfl⟩⟩
  rw [← (hT _).2 i, eq a s k, block_mul (L i) (L i) (L i) (triρ _) (tri_exp (triN.smul _)), block_exp (L i) (triN.smul _) (V₁.nil.smul _)]
  rfl

variable {F : Type} [Field F] [NumberField F] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {τ : ∀ i, Gal(AlgebraicClosure F/F) →* GL (Fin (d i)) (PadicAlgCl ℓ)}

theorem geometric (p : HasPieces e ρ τ) (geo : Geometric ρ) (i) : Geometric (τ i) := by
  obtain ⟨T, hT⟩ := p
  have h : PureGeometricRepresentations.IsImage (τ i) ρ := ⟨(⟨⟨(submatrix · (row e i) (row e i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩ : _ →ₗ[PadicAlgCl ℓ] _) ∘ₗ
    LinearMap.mulRight _ (T⁻¹).val ∘ₗ LinearMap.mulLeft _ T.val, fun g => (((blocks_iff e).1 (hT g)).2 i).symm⟩
  exact ⟨h.continuous geo.1, geo.2.subset fun 𝔭 ⟨𝔓, a, b, g, c, ne⟩ => ⟨𝔓, a, b, g, c, mt h.eq_one ne⟩,
    h.isDeRham ((FontaineMazurTheory.Checks.DeRhamExamples.geometric_iff _).2 ⟨geo.1, geo.2, geo.3⟩)⟩

theorem exact (p : HasPieces e ρ τ) (geo : Geometric ρ) (v V) : IsWeilDeligneAt ρ v V → ∃ U, (∀ i, IsWeilDeligneAt (τ i) v (U i)) ∧ Filtered e V U := by
  rintro ⟨R, res, wd⟩
  by_cases m : (ℓ : 𝓞 F) ∈ v.asIdeal
  · have G := Field.st_galois
    obtain ⟨k, _, ⟨σ⟩⟩ := Words.exists_model F
    obtain ⟨c⟩ := Etale.nonempty_equiv k
    obtain ⟨⟨M, h, o⟩, all⟩ := (st_frame F ℓ r ρ v).2.2 k σ
    obtain ⟨θ, t, along⟩ := (all M h o).1 R res
    obtain ⟨V', f⟩ := (Words.flat st_flat h).1 V
    have m' := (Field.Galois.natCast_mem_plE σ v ℓ).2 m
    have hV := (Words.weilDeligne_agrees_on_model st_flat st_grothendieck reading_holds st_congr st_fontaine h along (Words.continuous_chart t geo.1) f).1 wd
    have cont (i) := Words.continuous_chart t (geometric p geo i).1
    obtain ⟨U', X, fo, N, w⟩ := above c (n := e) (p.imp fun _ h g => h (θ g)) cont (fun i => ((Field.geometric_iff G t c).1 (geometric p geo i)).3)
      (hV.resolve_left fun k => k.1 m').2
    choose U fl using fun i => (Words.flat st_flat h).2 (U' i)
    refine ⟨U, fun i => ?_, X, ?_, fun g => ?_⟩
    · obtain ⟨S, res, along⟩ := (((st_frame F ℓ _ (τ i) v).2.2 k σ).2 M h o).2 θ t
      exact ⟨S, res, (Words.weilDeligne_agrees_on_model st_flat st_grothendieck reading_holds st_congr st_fontaine h along (cont i) (fl i)).2 (.inr ⟨m', fo i⟩)⟩
    · rwa [f.1, funext fun i => (fl i).1] at N
    · obtain ⟨g', k⟩ := (st_flat _ M _ h).2.1 g
      have := w g'
      rwa [f.2 g g' k, funext fun i => (fl i).2 g g' k] at this
  · obtain ⟨j, h, eq⟩ := res
    obtain ⟨φ, -, c⟩ := LocalGaloisReading.restrict j h
    obtain ⟨U, gr, fil⟩ := away (e := e) (τ := fun i => (τ i).comp φ) (p.imp fun _ h g => eq g _ (c g) ▸ h (φ g)) (wd.resolve_right fun k => m k.1).2
    exact ⟨U, fun i => ⟨_, ⟨j, h, fun s g k => congrArg (τ i) (AlgEquiv.ext fun z => j.injective ((c s z).trans (k z).symm))⟩, .inl ⟨m, gr i⟩⟩, fil⟩

end Exact

theorem st_exact : St_exact := fun _ _ _ _ _ _ ρ => ⟨Exact.exists_pieces ρ, fun _ _ e _ p =>
  ⟨fun g => p.elim fun T h => by
    rw [← Exact.charpoly_blocks e (h g), Units.val_mul, Units.val_mul, charpoly_mul_comm, Units.inv_mul_cancel_left], fun geo => ⟨Exact.geometric p geo, Exact.exact p geo⟩⟩⟩

end SectionsAndComplements.Close.Gs
