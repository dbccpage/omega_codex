import Gln.GaussianModel.RankTwo.Descent.DirectImage.TwistedDiagonal.Purity
import Gln.GaussianModel.RankTwo.Descent.DirectImage.TwistedDiagonal.RelationPullback

noncomputable section
namespace RankTwoForms.Descent.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Image Hulls
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {Y : Presented k S} {T₀ T : Set Site}
  {𝒜 : Finset (Ω.Sub Unit)} {t : Finset (Sys Ω)} {τ a' ε c θ γ β d δ η : ℝ}

variable (Y f) in
def HasRels (d β η : ℝ) (X : Sys Ω) : Prop := ∀ (z : ℝ) (V N A), 1 ≤ z → IsEvenLe S z η V →
  On Y.sitesᶜ N → On Y.sitesᶜ A → V * X = sys (S.const.incl N) A →
    ∃ K, Rels f Y N A (Y.unit * ((1 + β) * (z + d) ^ 2) * (V * X).rank) (β * (V * X).rank) K

theorem excess_le_of_span₂ {W N g P U M K : k.Sub Unit} (s : N ⊓ g ≤ P ⊓ U ⊔ M) (l : U ≤ N) (i : Indep W (P ⊓ U)) (m : Indep W M) (p : Indep (W ⊓ P) U) (o : Indep K U) :
    exc (W ⊓ (N ⊓ g)) (g ⊓ (K ⊓ N ⊔ W ⊓ M)) ≤ exc (W ⊓ P) K * rk U := by
  rw [excess_inf_right_of_le₂ (by order), ← excess_inf_inf_of_indep p o]
  refine (excess_mono₃ ?_ (by gcongr)).trans (excess_sup_right_le _ _ (W ⊓ M))
  rw [inf_assoc, ← i.inf_sup m]; gcongr W ⊓ ?_

theorem Data.relates [Complete k] (D : Data S T₀ 𝒜 t τ a' ε c θ γ) (sub : Y.sites ⊆ T₀) (h : HasRels f Y d β η (sys D.P D.A)) (γ0 : 0 ≤ γ) (lγ : γ ≤ β) (β1 : β ≤ 1) (d0 : 0 ≤ d)
    (lδ : 4 * (1 + d) ^ 2 * β ≤ δ) : D.fat.Relates Y f d η δ := by
  intro Z V B z cz dz v b z1 even
  dsimp only at dz v b ⊢
  have β0 := γ0.trans lγ
  have ⟨d₁, d₂⟩ := D.off
  have ⟨p, a, g, m⟩ := D.on
  have ⟨kn, _, α⟩ := Sys.over_sys.1 D.O.over
  have d₀ := D.O.off; have w := Y.on_source; have n := D.O.on_N; have le := D.le; have span := D.span; have share := D.share; have rank := D.rank
  have mass : Y.unit * (exc D.O.N D.K / (D.O.κ * exc D.O.N D.O.A)) * D.O.κ * (exc D.O.N D.O.A * rk D.g) = Y.unit * (exc D.O.N D.K * rk D.g) := by
    have := D.O.pos; field_simp
  simp only [D.left, D.right, mass]
  obtain ⟨V, rfl⟩ := S.const.exists_incl (X := V) (by obtain ⟨_, _, -, b, e⟩ := even; exact (Sys.over_sys.1 (e ▸ Sys.Over.prod fun i _ => b.over i)).1)
  obtain ⟨N, eN⟩ := S.const.exists_incl kn
  obtain ⟨P, eP⟩ := S.const.exists_incl D.const.1
  obtain ⟨G, eG⟩ := S.const.exists_incl D.const.2.1
  obtain ⟨M, eM⟩ := S.const.exists_incl D.const.2.2
  simp only [← eN, ← eP, ← eG, ← eM, SitedFieldEmbedding.on_iff, Emb.le_iff] at p g m n v le span share rank h ⊢
  obtain ⟨K, r⟩ := h z _ (V ⊓ P) (B ⊔ D.A) z1 even (by sites) (by sites)
    (by rw [Hom.map_inf, sys_mul (S.const.incl.on v) b (S.const.incl.on (by sites)) (by sites)])
  obtain ⟨K, r, o⟩ := r.exists_off ((cz.union D.O.countable).union D.countable.1) (by sites) (by sites) (by sites)
  simp only [Sys.rank_mul, Sys.rank_sys] at r
  have e : Fun.const k Y.source ⊓ fn S f (S.const.incl N ⊓ S.const.incl G ⊓ S.const.incl V) = Fun.const k (Y.source ⊓ f V ⊓ (f N ⊓ f G)) := by
    simp only [fn, Hom.map_inf, S.toFun_incl, Fun.map_const]; ac_rfl
  have := f.on p; have := f.on g; have := f.on m; have := f.on n; have := f.on v
  have v0 := exc_nonneg (S.const.incl V) B
  simp only [e, Emb.le_iff, Emb.excess_hom_eq]
  refine ⟨f G ⊓ (K ⊓ f N ⊔ Y.source ⊓ f V ⊓ f M), Class.inf _ (linear_const (by sites)) (Class.sup _ (Class.inf _ r.linear (linear_const (by sites)))
    (Class.inf _ (Class.inf _ linear_source (linear_const (by sites))) (linear_const (by sites)))), by sites, ?_, ?_, fun W l => ?_⟩
  · rw [← inf_assoc _ (f N), inf_comm]
    exact inf_le_inf_right _ (sup_le (inf_le_inf_right _ (r.le.trans (by gcongr; exact inf_le_left))) (by gcongr))
  · obtain ⟨X, x, kx, wx, vx, px⟩ := Site.exists_large ((eventually_on K).and ((eventually_on Y.source).and ((eventually_on (f V)).and (eventually_on (f P)))))
    obtain ⟨U, ku, lu, u, ru, s⟩ := span (X \ D.O.T) (x.mono Set.sdiff_subset) Set.disjoint_sdiff_left
    obtain ⟨U, rfl⟩ := S.const.exists_incl ku
    replace u := f.on (S.const.incl.on_iff.1 u)
    refine (excess_le_of_span₂ (P := f P) (U := f U) ?_ (by simpa using lu) (by sites) (by sites) (by sites) (by sites)).trans ?_
    · simpa only [← Hom.map_inf, ← Hom.map_sup, Emb.le_iff] using s
    have num : (1 + β) * (z + d) ^ 2 * (1 + γ) ≤ (z + d) ^ 2 + δ * z ^ 2 := by
      have : (z + d) ^ 2 ≤ ((1 + d) * z) ^ 2 := by gcongr; nlinarith only [z1, d0]
      have q : (1 + β) * (1 + γ) ≤ 1 + 4 * β := by nlinarith only [β0, β1, lγ]
      linear_combination (z + d) ^ 2 * q + 4 * β * this + z ^ 2 * lδ
    have := Y.pos; have := rk_nonneg U; have := rk_nonneg G; have := exc_nonneg (S.const.incl N) D.K
    simp only [Emb.rk_eq] at ru ⊢
    rw [inf_assoc, ← Hom.map_inf]
    linear_combination rk U * r.corank + Y.unit * ((1 + β) * (z + d) ^ 2) * exc (S.const.incl V) B * ru +
      Y.unit * (exc (S.const.incl N) D.K * rk G) * exc (S.const.incl V) B * num
  have ⟨n', _, k'⟩ := D.on_twistedDiagonal_components l
  replace share := share l
  obtain ⟨N', e⟩ := S.const.exists_incl (Sys.over_sys.1 (D.O' l).over).1
  simp only [← e, SitedFieldEmbedding.on_iff, SubField.toLin_incl, ← S.const.incl.map_inf] at n' share ⊢
  have h₁ := W.mul_sys (r.takes W) (T := D.O.T ∪ D.T') (C := N ⊓ N') (by sites) (by sites) (by sites) (by sites) k'
  have h₂ := W.of_const (C := M ⊓ N' ⊓ V) (A := D.A ⊔ D.K' l ⊔ B) (by sites) (by sites)
  rw [sup_assoc, sup_comm] at h₁
  rw [S.const.incl.map_inf, excess_inf_sup_of_on_compl₂ (S := D.R ∪ D.O.T ∪ D.T') (S.const.incl.on (by sites)) (by sites) (S.const.incl.on (by sites)) (by sites)] at h₂
  refine W.mono_err (W.mono_left (W.sup h₁ h₂) ((inf_le_inf_right _ inf_le_right).trans (le_of_eq ?_))) ?_
  · have := f.on n'
    rw [Indep.sup_inf (by sites) (by sites)]
    simp only [Hom.map_inf, pow_unit]; ac_rfl
  have q : 4 * β ≤ δ := by nlinarith only [lδ, mul_nonneg β0 d0, mul_nonneg β0 (sq_nonneg d)]
  have := exc_nonneg (S.const.incl (N ⊓ N')) (D.K' l); have := rk_nonneg (S.const.incl G); have := exc_nonneg (S.const.incl P) D.A
  grw [share, lγ, rank, ← q]
  linarith

end RankTwoForms.Descent.Twist
