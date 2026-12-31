import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.ConditionalStates
import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.ModuleField
import Gln.GaussianModel.MaassForms.RichFields.GenericMaps

noncomputable section
namespace RankTwoForms.Algebraicity₂.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.DeFinettiTheory Maass GaussianFoundations.Flag Finset MatrixExtension
open Remote.DeFinettiTheory (System next test rising_test)

variable {K L : Lin} [Tensor K] [Tensor L] [Complete K] [Complete L] [IsRich K] [IsRich L] {e : SitedFieldEmbedding K L} {P : Spins} {b c θ : ℝ} {r : ℕ} {Z : L.Sub Unit}

theorem exists_swap {e : SitedFieldEmbedding (FieldUltrapower (Filter.hyperfilter ℕ) K) L} {σ} (h : System e P b c σ) :
    ∃ Θ, IsPacking Θ ∧ On (P.sites (Set.Ici 1))ᶜ Θ ∧ ∀ n A t, On (P.sites {0})ᶜ (turn (e Θ) ((next P)^[n] σ A t)) := by
  choose y q using fun n => (h.iterate n).mem
  obtain ⟨g, f, d⟩ := exists_perm_disjoint (P.countable_sites (.Ici 1)) (P.countable_sites .univ) (P.countable_sites {0}) (P.disjoint_sites (by simp))
  obtain ⟨Θ, -, o, p, k⟩ := ((rich_top (Ω := K)).upow _).exists_swap_countable
    (X := fun a : ℕ × Finset ℕ × ℚ => y a.1 a.2.1 a.2.2) (by simp) g (P.countable_sites _) f
  refine ⟨Θ, p, o, fun n A t => (isClosed_turn _ _).mem_of_frequently_of_tendsto ((nhdsLT_basis t).frequently_iff.2 fun s l => ?_) (Flag.tendsto_lt _ t)⟩
  obtain ⟨r, m⟩ := exists_rat_btwn l
  have := congrArg (e ·) (k (n, A, r))
  simp only [map_turn, SitedFieldEmbedding.map_perm, show e (y n A r) = _ from congrArg (· r) (q n A)] at this
  exact ⟨r, m, (congrArg _ this).mpr (On.compl (On.image (P.on_mono (((h.iterate n).state A).on r) (Set.subset_univ _)) g) d)⟩

theorem exists_module {σ Θ} (h : System e P b c σ) (p : IsPacking Θ) (off : On (P.sites (Set.Ici 1))ᶜ Θ)
    (old : ∀ n A t, On (P.sites {0})ᶜ (turn (e Θ) ((next P)^[n] σ A t))) (b0 : 0 < b) (c0 : 0 < c) (o : On (P.sites (Set.Ici r))ᶜ Z)
    (le : ∀ m ≥ r, θ ≤ (σ (range m)).meanOn Z) :
    ∃ (E : Extension K) (_ : IsRich E.Ω) (ρ : RankOneConstantFlag E.Ω) (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (A : SitedFieldEmbedding E.Ω (MatrixExtension (FieldUltrapower 𝒰 K))),
      A.comp E.j = (scalar _).comp (udiag 𝒰 K) ∧ IsState (P.sites {0}) ρ ∧ (∀ t, ρ t = ⊥ ∨ ρ (t / b / c) = ⊤) ∧
        θ ≤ (img ((MatrixExtension.map (e.upow 𝒰)).comp A).toEmb (P.statePower ρ r)).meanOn (scalar _ (udiag 𝒰 L Z)) := by
  obtain ⟨ν, low, mean, k, pr⟩ := exists_law h (p.hom e.toHom) (e.on off) old c0 o le
  obtain ⟨F, face, mem, mod, pow⟩ := law_face (by simp) mean k r
  obtain ⟨t, l⟩ := MeasureTheory.exists_integral_le (ν.integrable (rising_test r Z).1)
  obtain ⟨M, m, ⟨-, old⟩, le, free, field⟩ := exists_field face mod (mem t) (p.hom e.toHom) (low t).norm (rising_test r Z)
  obtain ⟨E, rich, τ, ρ, U, i, y, has⟩ : ∃ (E : Extension K) (_ : IsRich E.Ω) (τ : SitedFieldEmbedding E.Ω M.N) (ρ : _) (U : Chart e M.i), τ.comp E.j = M.i.comp e ∧
      img τ.toEmb ρ = M.y (some 1) ∧ ∀ ⦃ι : Type⦄ [Finite ι] (X : E.Ω.Sub ι), U.has (τ X) := by
    obtain ⟨E, τ, ρ, U, i, y, has⟩ := field
    obtain ⟨E', σ, q, range, same⟩ := Constants.exists_extension_hasNoNewConstants IsRich.out E.j
    obtain ⟨ρ, rfl⟩ := Shadow.exists_img (C := ρ) σ.toEmb fun t => σ.range_apply.1 <| range ▸
      Constants.baseConstant_of_on_of_follows (P.countable_sites {0}) (τ.on_iff.1 (by simpa only [← y] using! M.on_one t)) <| by
        have o : On (P.sites {0})ᶜ (turn (E.j Θ) (ρ t)) := τ.on_iff.1 <| by
          simpa [← y, show τ (E.j Θ) = _ from fEmb_congr i Θ] using (M.near _).isIn (isClosed_turn _ _) old t
        have := (Constants.Follows E.j.range _).unpack (Class.packAlong _ (Constants.follows_of_mem (E.j.range_self Θ))) (Constants.follows_of_on o)
        rw [unpack_turn (p.hom _)] at this
        convert Class.comap (f := .pull Prod.fst) _ this using 1; ext; simp
    exact ⟨E', ⟨same.rich IsRich.out⟩, τ.comp σ, ρ, U, i ▸ q ▸ rfl, y, fun _ _ _ => has _⟩
  obtain ⟨τ, rfl⟩ := exists_fEmb_lift U.σ τ fun _ _ X => let ⟨Y, _, y, _⟩ := has X; ⟨Y, y⟩
  obtain ⟨A, a⟩ := exists_fEmb_lift (MatrixExtension.map (e.upow U.𝒰)) (U.φ.comp τ) fun _ _ X =>
    let ⟨Y, A, y, a⟩ := has X; ⟨A, a.symm.trans (congrArg (U.φ ·) (U.σ.eq_iff.1 y))⟩
  have emb := Map.isEmb_ofEmb (ι := Unit) (U.σ.comp τ).toEmb
  have st : IsState (P.sites {0}) ρ := ⟨fun s => (U.σ.comp τ).on_iff.1 (by simpa only [← y] using! M.on_one s),
    (M.pos (some 1)).isWeight.imp fun _ s => by rwa [← y, LawSupportedIn, emb.law] at s, by rw [← emb.mean]; exact (congrArg _ y).trans (mod M m).mean⟩
  refine ⟨E, rich, ρ, _, U.𝒰, inferInstance, A, SitedFieldEmbedding.ext fun _ _ X => (MatrixExtension.map (e.upow U.𝒰)).eq_iff.1 ((fEmb_congr a _).trans ?_), st, fun t => ?_,
    (pr.trans (l.trans le)).trans_eq ?_⟩
  · simp [show τ (E.j X) = U.k (e X) from U.σ.eq_iff.1 ((fEmb_congr i X).trans (U.comm _).symm), U.scalar]
  · have key {X Y : M.N.Sub Unit} (l : X ≤ Y) (h : rk (X ⊓ Y) = rk X * rk Y) : X = ⊥ ∨ Y = ⊤ := or_iff_not_imp_left.2 fun n => by
      rw [inf_eq_left.2 l, left_eq_mul₀ (by simpa)] at h; exact eq_of_le_of_rk_le le_top (by simp [h])
    simp only [← (U.σ.comp τ).eq_iff (X := ρ _), Lax.map_bot, Lax.map_top, show ∀ t, (U.σ.comp τ) (ρ t) = M.y (some 1) t from fun _ => y ▸ rfl]
    refine (key ((M.rel (.inl ⟨rfl, rfl, rfl⟩) t).trans (Flag.smul_apply _ b0 _).le) (by rw [inf_comm, free, mul_comm])).imp_right fun w => ?_
    exact top_unique (w ▸ (M.rel (.inr ⟨rfl, rfl, rfl⟩) _).trans (Flag.smul_apply _ c0 _).le)
  rw [test, pow M m ⟨_, _, inferInstance, _, ρ, y⟩ r r.le_succ, ← y, ← P.img_statePower st.bounded, a, ← U.comm, ← U.scalar]
  exact ((Map.isEmb_ofEmb U.σ.toEmb).meanOn (img τ.toEmb _) _).trans ((Map.isEmb_ofEmb U.φ.toEmb).meanOn (img τ.toEmb _) _).symm

end RankTwoForms.Algebraicity₂.DeFinettiTheory
