import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Points.Module
import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.FlatPoints
import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.PointLaw

namespace SteinbergRankThree.Descent.Matrices.Points

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Lin.Sub Equiv Set Spectrum Filter MeasureTheory
open RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality (support_flat good_turn)

variable {K F L M : Lin} [Tensor K] [Complete K] [IsRich K] [Tensor F] [Sited L] [Complete L] [Sited M] [Complete M] {α κ : Type} [Finite α] [Finite κ]
  {x : L.Sub κ} {j : SitedFieldEmbedding K L} {i : SitedFieldEmbedding F M}

theorem exists_high {f : Stone L → ℝ} (c : Continuous f) (m : Measurable f) :
    ∃ p, ClusterPt p (ae (stone L).law) ∧ ∫ x, f x ∂pieceLaw (whole L) ≤ f p := by
  have e : pieceLaw (whole L) = (stone L).law := Measure.ext fun W w => (measureReal_eq_measureReal_iff).1 (by simp [pieceLaw_apply, w, rk_bot, Label.rk_eq])
  have := frequently_mem_iff_neBot.1 (frequently_ae_mem_iff.2 (measure_integral_le_pos (e ▸ integrable_stone (whole L) c m)).ne')
  obtain ⟨p, l, h⟩ := (isClosed_le continuous_const c).isCompact (f := ae (stone L).law ⊓ 𝓟 {p | ∫ x, f x ∂(stone L).law ≤ f p}) inf_le_right
  exact ⟨p, h.mono inf_le_left, e ▸ l⟩

theorem exists_point [Complete F] [IsRich F] {e : SitedFieldEmbedding K F} (flat : FlatExt j) (s : Scalars i) (σ : SitedFieldEmbedding L M) (square : σ.comp j = i.comp e)
    {Z : K.Sub κ} (c : IsCompl x (j Z)) (comm : Commutes x) (swap : ∀ g, ∃ Θ, IsPacking Θ ∧ turn (j Θ) x = perm g x) (g : α → Perm Site) (Y) :
    ∃ (c : FlatAmalgam e) (X : c.N.Sub κ), (∀ S, On S x → On S X) ∧ IsCompl X (c.base Z) ∧
      (∀ f g, σ x ≤ (perm g (σ x)).comap f → X ≤ (perm g X).comap f) ∧
      rk (.pi (fun a => perm (g a) (σ x)) ⊓ i Y) ≤ rk (copies g (c.left X) ⊓ c.right Y) := by
  have small := isModule ⟨rich_top.packings, flat.free⟩ c comm
  rw [← isCompl_emb σ.toEmb, show σ (j Z) = i (e Z) from fEmb_congr square Z] at c
  have k := Spectrum.isModule (isModule s c ((commutes_emb σ).2 comm))
  obtain ⟨N, _, _, τ, i, r, rfl, s, -, inv, free, -⟩ := exists_submodules k
  have mem : Member (members (τ.comp i) (σ x)) (σ x) :=
    ⟨_, .inr (Finite.equivFin κ), 1, (Finite.equivFin κ).symm, by rw [perm_one]; exact reindex_toFin _⟩
  replace inv := inv (tight_of_member k.1 mem); replace free := free mem
  generalize r (σ x) = y at inv free
  have sq {ι : Type} [Finite ι] (X : K.Sub ι) : σ (j X) = τ (i (e X)) := fEmb_congr square X
  obtain ⟨f, _, near, mean⟩ := nears_inf s (free_pi fun a => free.perm (g a)) (s.free Y)
  obtain ⟨p, supp, high⟩ := exists_high near.continuous near.measurable
  obtain ⟨Ω, _, _, φ, h⟩ := exists_at s p
  obtain ⟨m, -, hm⟩ := s.good h.1
  have on {S} (o : On S x) : On S (φ y) := h.on (τ.on_iff.1 (inv ▸ σ.on o))
  have flat : Flat (m.comp e) (singletonFamily₂ (φ y)) := by
    obtain ⟨S, count, o⟩ := exists_on x
    have s' : Scalars (i.comp e) := ⟨rich_top.packings, fun _ => s.free _⟩
    have b : ∀ n a, Free (members (i.comp e) y n a)
      | _, .inl _ => s'.free _
      | _, .inr _ => fun _ _ _ d => by simpa [singletonFamily₂, rk_reindex_tens] using free (indep_of_reindex d)
    have law : (spec j (members j x)).image σ.toEmb = (label (members (i.comp e) y)).image τ.toEmb := by
      obtain ⟨V, _, _, ρ, j, C, rfl, eq, t, a, -⟩ := exists_model small
      rw [← spec_eq s' b, map_members (i := σ.comp (ρ.comp j)) fun _ => sq, inv, ← map_members (j := ρ.comp j) fun _ _ => rfl,
        show τ.comp (i.comp e) = _ from square.symm, ← eq]
      exact (congrArg (Label.image · _) (spec_eq t a ρ)).trans (spec_eq t a (σ.comp ρ)).symm
    rw [flat_iff (B := singletonFamily₂ _) count fun _ _ => Class.reindex _ (on o), closure_matrixTypes, typeOver, ← members,
      ← map_members (j := i.comp e) fun _ _ => hm _, isTypeAt s' b p h.1 h.eq]
    refine support_flat (B := singletonFamily₂ x) rich_top flat (fun _ _ => count) (fun _ _ => Class.reindex _ o) small (RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality.mem_support.2 ?_)
    rw [show (spec j (members j x)).law = (label (members (i.comp e) y)).law from congrArg Label.law law, label_eq s' b]
    exact supp.map (continuous_typeAt s' b).continuousAt (Measure.tendsto_ae_map (measurable_typeAt s' b).aemeasurable)
  obtain ⟨a, X, u, rfl, hX⟩ := exists_amalgam e m flat <| exchangeable_of_dist_turn_perm_lt fun g ε pos => by
    obtain ⟨Θ, p, t⟩ := swap g
    have l := good_turn s h.1 (p.hom e.toHom) free
    rw [← hm, show turn (i (e Θ)) y = perm g y from τ.eq_iff.1 (by simpa [inv, sq] using congr(σ $t)), h.map_perm] at l
    refine ⟨_, SitedFieldEmbedding.range_self _ Θ, ?_⟩
    rw [SitedFieldEmbedding.comp_apply, eq_of_le_of_rk_le l (by simp [← turnEmb_apply ((p.hom e.toHom).hom m.toHom)])]; simpa
  refine ⟨a, X, fun S o => by simpa [← hX] using on o, ?_, fun f g l => ?_, ?_⟩
  · rw [← inv, SitedFieldEmbedding.comp_apply, isCompl_emb] at c
    have t := h.map_sup free (s.free (e Z)) (c.sup_eq_top ▸ s.top) (c.inf_eq_bot ▸ s.bot)
    have q := rk_sup_add_inf (φ y) (φ (i (e Z))); have r := (isCompl_iff_rk.1 c).1
    rw [← isCompl_emb a.left.toEmb, ← isCompl_emb u.toEmb, hX, show u (a.left (a.base Z)) = _ from congr(u $(fEmb_congr a.comm Z)).trans (hm (e Z)),
      isCompl_iff_rk]
    simp only [← t, c.sup_eq_top, φ.map_top, rk_top, h.rk_eq free, h.rk_eq (s.free _)] at q ⊢
    exact ⟨r, by linarith⟩
  · rw [← inv, ← τ.map_perm, ← Hom.map_comap, τ.le_iff] at l
    rw [← a.left.le_iff, ← u.le_iff]
    simpa [hX, h.map_perm] using φ.le_comap l
  convert mean.trans (high.trans (near.point h).ge) using 1
  · rw [← τ.rk_eq]; simp [copies, inv]
  · rw [← u.rk_eq, ← hm]; simp [copies, hX, h.map_perm]

end SteinbergRankThree.Descent.Matrices.Points
