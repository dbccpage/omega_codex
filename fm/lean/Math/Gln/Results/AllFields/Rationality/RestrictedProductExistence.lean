import Gln.Results.AllFields.Rationality.Steps
import Gln.Reciprocity.LocalLanglands.Conjugates.FixedLine
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.IrreducibleSubquotients
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter

noncomputable section
namespace SectionsAndComplements.Close.RationalityOfParameters
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp FiniteAdelicGLAwayFrom finitePlaceEmbeddingGL)
open AutomorphicTensorProduct (Pl)
open SymplecticTransfer (rt)
open LocalLanglandsTheory.ConjugatesUnderAutComplex.FinPart (pr em pr_em_self pr_em_of_ne continuous_pr₆)

namespace Exists
theorem cyclic {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {f : H → ℂ} (f0 : f ≠ 0) (sm : SymplecticTransfer.FSmooth f) :
    ∃ A : Submodule ℂ (H → ℂ), SymplecticTransfer.IsRightInvariantSpace A ∧ f ∈ A ∧ ∃ (ρ : Rp H) (T : (H → ℂ) →ₗ[ℂ] ρ.Y), ρ.Good ∧ T f ≠ 0 ∧ ∀ g, ∀ u ∈ A, T (rt g u) = ρ.π g (T u) := by
  let A : Submodule ℂ (H → ℂ) := Submodule.span ℂ (Set.range fun g => rt g f)
  have hA : SymplecticTransfer.IsRightInvariantSpace A := SymplecticTransfer.isRightInvariantSpace_span (by rintro h _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨h * g, (AutomorphicComparison.rightTranslate_rightTranslate₂ h g f).symm⟩)
  have hf : f ∈ A := Submodule.subset_span ⟨1, AutomorphicComparison.rt_one f⟩
  obtain ⟨ρ, p, g, hp, hq⟩ := AutomorphicComparison.irr_quot (AutomorphicComparison.invariantSubrepresentation _ hA) (AutomorphicComparison.smooth_sub hA fun y => SymplecticTransfer.smooth_of_mem_span (by rintro _ ⟨g, rfl⟩; exact sm.rt g))
    (⟨f, hf⟩ : A) (fun e => f0 (congrArg Subtype.val e)) fun W hW hx => by
      let W' : Submodule ℂ A := W
      have : A ≤ W'.map A.subtype := Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact ⟨_, hW g _ hx, rfl⟩)
      refine eq_top_iff.2 ?_
      rintro ⟨y, hy⟩ -
      obtain ⟨w, hw, e⟩ := this hy
      exact (Subtype.ext e : w = ⟨y, hy⟩) ▸ hw
  obtain ⟨T, t1, t2⟩ := AutomorphicComparison.quo_of hA p hp hq
  refine ⟨A, hA, hf, ρ, T, g, fun e => ?_, t2⟩
  obtain ⟨y, y0⟩ := @exists_ne _ g.2.1 0
  obtain ⟨u, hu, rfl⟩ : y ∈ A.map T := t1 ▸ Submodule.mem_top
  exact y0 ((Submodule.span_le (p := LinearMap.ker T)).2 (by rintro _ ⟨k, rfl⟩; exact (t2 k f hf).trans (by rw [e, map_zero])) hu)

theorem copy {I V M Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M] [AddCommGroup Y] [Module ℂ Y] [Nontrivial Y]
    (oV : I → V →ₗ[ℂ] V) (oM : I → M →ₗ[ℂ] M) (oY : I → Y →ₗ[ℂ] Y) (hM : ∀ W : Submodule ℂ M, (∀ i, ∀ m ∈ W, oM i m ∈ W) → W = ⊥ ∨ W = ⊤)
    (𝓣 : Set (M →ₗ[ℂ] V)) (hT : ∀ T ∈ 𝓣, ∀ i m, T (oM i m) = oV i (T m)) (j : Y →ₗ[ℂ] V) (inj : Function.Injective j) (hj : ∀ i y, j (oY i y) = oV i (j y))
    (hs : ∀ y, j y ∈ Submodule.span ℂ {x | ∃ T ∈ 𝓣, x ∈ T.range}) : ∃ p : M →ₗ[ℂ] Y, p ≠ 0 ∧ ∀ i m, p (oM i m) = oY i (p m) := by
  let St : Submodule ℂ V → Prop := fun N => ∀ i, ∀ y ∈ N, oV i y ∈ N
  obtain ⟨N, -, hN⟩ := zorn_le_nonempty₀ {N : Submodule ℂ V | St N ∧ ∀ y, j y ∈ N → y = 0} (fun c hc hch N0 h0 =>
    ⟨sSup c, ⟨fun i y hy => by
      obtain ⟨N, a, b⟩ := (Submodule.mem_sSup_of_directed ⟨_, h0⟩ hch.directedOn).1 hy
      exact le_sSup a ((hc a).1 i y b), fun y hy => by
      obtain ⟨N, a, b⟩ := (Submodule.mem_sSup_of_directed ⟨_, h0⟩ hch.directedOn).1 hy
      exact (hc a).2 y b⟩, fun _ => le_sSup⟩) ⊥ ⟨fun i y hy => by simp_all, fun y hy => inj (by simpa using hy)⟩
  obtain ⟨T, h, hn⟩ : ∃ T ∈ 𝓣, ¬ T.range ≤ N := by
    by_contra! hc
    obtain ⟨y, y0⟩ := exists_ne (0 : Y)
    exact y0 (hN.1.2 y (Submodule.span_le.2 (by rintro y ⟨T, h, hy⟩; exact hc T h hy) (hs y)))
  have top : (N ⊔ j.range).comap T = ⊤ := (hM _ fun i m hm => by
      obtain ⟨a, ha, _, ⟨y, rfl⟩, e⟩ := Submodule.mem_sup.1 hm
      rw [Submodule.mem_comap, hT T h, ← e, map_add, ← hj]
      exact Submodule.add_mem_sup (hN.1.1 i a ha) ⟨_, rfl⟩).resolve_left fun z => hn (le_sup_right.trans (hN.2 (y := N ⊔ T.range) ⟨fun i y hy => by
        obtain ⟨a, ha, _, ⟨m, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
        rw [map_add, ← hT T h]
        exact Submodule.add_mem_sup (hN.1.1 i a ha) ⟨_, rfl⟩, fun y hy => by
        obtain ⟨a, ha, _, ⟨m, rfl⟩, e⟩ := Submodule.mem_sup.1 hy
        have : m = 0 := (Submodule.eq_bot_iff _).1 z m (Submodule.mem_sup.2 ⟨-a, neg_mem ha, _, ⟨y, rfl⟩, by rw [← e, neg_add_cancel_left]⟩)
        exact hN.1.2 y (by rw [← e, this, map_zero, add_zero]; exact ha)⟩ le_sup_left))
  obtain ⟨r, hr⟩ := (N.mkQ ∘ₗ j).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun y hy => hN.1.2 y ((Submodule.Quotient.mk_eq_zero N).1 hy))
  have k : ∀ a ∈ N, ∀ y, r (N.mkQ (a + j y)) = y := fun a ha y => by
    rw [map_add, show N.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero N).2 ha, zero_add]
    exact LinearMap.congr_fun hr y
  have d (m) : ∃ a ∈ N, ∃ y, T m = a + j y := by
    obtain ⟨a, ha, _, ⟨y, rfl⟩, e⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := m)))
    exact ⟨a, ha, y, e.symm⟩
  refine ⟨r ∘ₗ N.mkQ ∘ₗ T, fun z => hn ?_, fun i m => ?_⟩
  · rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha, y, e⟩ := d m
    have : r (N.mkQ (T m)) = 0 := LinearMap.congr_fun z m
    rw [e, k a ha] at this
    rw [e, this, map_zero, add_zero]; exact ha
  · obtain ⟨a, ha, y, e⟩ := d m
    show r (N.mkQ (T (oM i m))) = oY i (r (N.mkQ (T m)))
    rw [hT T h, e, k a ha, map_add, ← hj, k _ (hN.1.1 i a ha)]

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem product (σ : ∀ v : Pl F, Rp (GLv (Fin n) v)) (good : ∀ v, (σ v).Good) (sph : ∀ᶠ v in cofinite, (σ v).Sph) : ∃ ρ, Factors ρ σ := by
  classical
  have (v : Pl F) : ∃ y : (σ v).Y, y ≠ 0 ∧ ((σ v).Sph → ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), (σ v).π k y = y) := by
    by_cases s : (σ v).Sph
    · obtain ⟨y, a, b⟩ := s
      exact ⟨y, a, fun _ => b⟩
    · obtain ⟨y, a⟩ := @exists_ne _ (good v).2.1 0
      exact ⟨y, a, fun t => (s t).elim⟩
  choose y y0 fx using this
  choose l hl using fun v => Module.Projective.exists_dual_eq_one ℂ (y0 v)
  let φ : FiniteAdelicGLAwayFrom (K := F) ∅ n → Pl F → ℂ := fun g v => l v ((σ v).π (pr v g) (y v))
  have fin (g) : (Function.mulSupport (φ g)).Finite := eventually_cofinite.1 (((AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ g.1).and sph).mono fun v d =>
    (congrArg (l v) (fx v d.2 _ d.1)).trans (hl v))
  have sm : SymplecticTransfer.FSmooth fun g => ∏ᶠ v, φ g v := by
    have a : ∀ᶠ k : FiniteAdelicGLAwayFrom (K := F) ∅ n in nhds 1, k.1 ∈ AutomorphicRepresentationsGL.Loc.Kf F (Fin n) :=
      (LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.preimage continuous_subtype_val).mem_nhds (one_mem (AutomorphicRepresentationsGL.Loc.Kf F (Fin n)))
    have b : ∀ᶠ k : FiniteAdelicGLAwayFrom (K := F) ∅ n in nhds 1, ∀ v ∈ {v | ¬ (σ v).Sph}, (σ v).π (pr v k) (y v) = y v :=
      (eventually_all_finite (eventually_cofinite.1 sph)).2 fun v _ => (((good v).1 (y v)).preimage (continuous_pr₆ v)).mem_nhds (by simp)
    refine SymplecticTransfer.smooth_of_eventually_rightTranslate_eq ((a.and b).mono fun k d => funext fun g => finprod_congr fun v => ?_)
    have : (σ v).π (pr v k) (y v) = y v := by
      by_cases s : (σ v).Sph
      exacts [fx v s _ (AutomorphicRepresentationsGL.Loc.mem_Kf.1 d.1 v), d.2 v s]
    simp only [φ, map_mul, Module.End.mul_apply, this]
  obtain ⟨A, hA, hf, ρ, T, g, t0, hT⟩ := cyclic (fun e => by simpa [φ, hl] using congrFun e 1) sm
  refine ⟨ρ, g, fun v => ?_⟩
  let J : (σ v).Y →ₗ[ℂ] (FiniteAdelicGLAwayFrom (K := F) ∅ n → ℂ) := LinearMap.pi fun g => (∏ᶠ (w) (_ : w ≠ v), φ g w) • (l v ∘ₗ (σ v).π (pr v g))
  have j1 : J (y v) = fun g => ∏ᶠ v, φ g v := funext fun g => (mul_comm _ _).trans (mul_finprod_cond_ne v (fin g))
  have j2 (k z) : J ((σ v).π k z) = rt (em v k) (J z) := funext fun g => by
    show (∏ᶠ (w) (_ : w ≠ v), φ g w) * l v ((σ v).π (pr v g) ((σ v).π k z)) = (∏ᶠ (w) (_ : w ≠ v), φ (g * em v k) w) * l v ((σ v).π (pr v (g * em v k)) z)
    rw [map_mul, pr_em_self, map_mul, Module.End.mul_apply]
    exact congrArg (· * _) (finprod_congr fun w => finprod_congr fun e => by simp only [φ, map_mul (pr w), pr_em_of_ne e, mul_one])
  have j3 : A.comap J = ⊤ := LocalLanglandsTheory.ConjugatesUnderAutComplex.top_of_mem (good v).2 (hl v) _ (fun k z hz => by rw [Submodule.mem_comap, j2]; exact hA _ _ hz) (by rw [Submodule.mem_comap, j1]; exact hf)
  exact ⟨T ∘ₗ J, fun e => t0 (j1 ▸ LinearMap.congr_fun e (y v)), fun k z => (congrArg T (j2 k z)).trans (hT _ _ (j3.ge (Submodule.mem_top (x := z))))⟩

theorem cusp (Q : Cusp F (Fin n)) (ρ : Rp (FiniteAdelicGLAwayFrom (K := F) ∅ n)) (h : Q.IsFin ρ) : Factors ρ Q.loc := by
  obtain ⟨g, j, j0, j1, j2⟩ := h
  refine ⟨g, fun v => ?_⟩
  obtain ⟨σ, g0, -, hs⟩ := (LocalHarmonicAnalysis.flathAll F n Q).fin v
  have inj := AutomorphicRepresentationsGL.Loc.inj_of g.2 j0 fun g y e => by rw [j2, e]; rfl
  have := g.2.1
  obtain ⟨x, x0⟩ := exists_ne (0 : ρ.Y)
  obtain ⟨_, ⟨i, i1, i2, y, rfl⟩, i0⟩ := DefiniteUnitaryGroup.ex_ne ((map_ne_zero_iff _ inj).2 x0) (hs (j1 x))
  obtain ⟨e, he⟩ := AutomorphicRepresentationsGL.Loc.RIso.symm ((LocalCoefficients.locF_holds F n Q v).2.2.1 σ ⟨g0, i, by rintro rfl; exact i0 rfl, fun y => (i1 y).1, i2⟩)
  obtain ⟨p, p0, p1⟩ := copy (fun g => AutomorphicRepresentationsGL.Loc.rtL (finitePlaceEmbeddingGL v g)) σ.π (fun g => ρ.π (em v g)) g0.2.2
    {j | (∀ y, j y ∈ Q.fin) ∧ ∀ g y, j (σ.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)} (fun T h i m => h.2 i m) j inj (fun g y => j2 (em v g) y)
    fun y => by simp only [Set.mem_ofPred_eq, and_assoc]; exact hs (j1 y)
  refine ⟨p ∘ₗ e.toLinearMap, fun z => p0 (LinearMap.ext fun m => ?_), fun k m => (congrArg p (he k m)).trans (p1 k _)⟩
  simpa using LinearMap.congr_fun z (e.symm m)
end Exists

theorem exists_product : St_exists := fun _ _ _ _ => ⟨Exists.product, Exists.cusp⟩

end SectionsAndComplements.Close.RationalityOfParameters
