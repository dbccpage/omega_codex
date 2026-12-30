import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.ModerateSequences
import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.NeutralSubspaces
import Gln.GaussianModel.RankTwo.Points.Values.VanishingMeanDefect

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Square Filter Topology Lin.Sub ValuedField Heights Real MeasureTheory Set

variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Smoothing]
  [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {j : SitedFieldEmbedding S.const.lin E}
  {𝒢 : Heights.Ground Q R j} {𝓛 : Legs S j} {c η : ℝ}

variable (E) in
structure Trial where
  {ι : Type}
  [finite : Finite ι]
  (C K : E.Sub ι)

attribute [instance] Trial.finite

variable (𝓛) in
def Trial.value (T : Trial E) (θ : ℝ) (X : 𝓛.K.Sub Unit) : ℝ := excMod θ (X.pow _ ⊓ 𝓛.emb 0 T.C) (𝓛.emb 0 T.K)

theorem exists_matrix_excess_ker_eq (ι : Type) [Finite ι] : ∃ f : Mat (ι × Unit ⊕ (ι ⊕ ι)) (ι ⊕ ι), ∀ {K : Lin} [Ranked K] (X : K.Sub Unit) (C D : K.Sub ι),
    exc ((X.right ι).prod (C.prod D)) (ker f) = exc (X.pow ι) (C ⊓ D) + rk C + rk D := by
  let h : Mat (ι × Unit) ι := .pull (·, ())
  refine ⟨(h.pair h).comp .fst + .snd, fun X C D => ?_⟩
  have e : ((X.right ι).prod (C.prod D)).map ((h.pair h).comp .fst + .snd) = (X.right ι).map (h.pair h) ⊔ C.prod D := by
    generalize h.pair h = g, X.right ι = Y, C.prod D = Z
    refine le_antisymm (map_le_iff.2 fun x m => ?_) (sup_le (map_le_iff.2 fun x m => ?_) fun x m => ?_)
    · simp at m; simpa using add_mem (le_sup_left (b := Z) (mem_map.2 ⟨_, m.1, rfl⟩)) (le_sup_right (a := Y.map g) m.2)
    exacts [mem_comap.2 (mem_map.2 ⟨Sum.elim x 0, by simpa, by simp; rfl⟩), mem_map.2 ⟨Sum.elim 0 x, by simpa, by simpa using map_zero g.app⟩]
  have p : (X.right ι).map h = X.pow ι := by
    ext x; rw [Lin.Sub.mem_map]; exact ⟨fun ⟨y, m, e⟩ => by simpa [← e, h] using m, fun m => ⟨(x ·.1), by simpa using m, by simp [h]⟩⟩
  have q : (C.prod D).comap (h.pair h) = (C ⊓ D).comap h := by ext; simp
  rw [← Points.rk_map_eq_excess, e, ← p, Points.excess_map_eq_comap, ← q, ← Points.excess_map_eq_comap, exc, rk_prod]; ring

theorem Concrete.exists_smooth (h : Concrete 𝒢 𝓛 c) {I : Type} [Finite I] (T : I → Trial E) (p : 0 < η) : ∃ C, ∀ᶠ H in atTop, ∃ μ, Tight H⁻¹ μ ∧
    ∀ X, ∀ ξ ∈ legBox 0 1, 𝓛.BothSizesLeCost (H / 3) X → On reservedᶜ X → ∃ V, Small 𝒢 C H V ∧ On reservedᶜ V ∧ ∀ i θ, On reserved (T i).C → θ / c ∈ Icc H⁻¹ H →
      |(T i).value 𝓛 θ (𝓛.emb 0 V) - ∫ u, (T i).value 𝓛 θ (𝓛.emb (ξ + u) X) ∂μ| ≤ η := by
  let Z (a : I × Bool) := (T a.1).C.prod (bif a.2 then (T a.1).K else ⊤)
  choose f hf using fun i => exists_matrix_excess_ker_eq (T i).ι
  choose B b using fun a => exists_stands 𝒢 (Z a)
  obtain ⟨C, out⟩ := Smoothing.out (ι := Unit) (fun a => ⟨B a, (b a).1.toTop, f a.1⟩) (η / 4) (by positivity)
  obtain ⟨δ, d, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 <| eventually_all.2 fun a =>
    ((𝓛.continuous_emb (Z a)).tendsto 0).eventually (Metric.closedBall_mem_nhds _ (ε := η / 4) (by positivity))
  refine ⟨C, ((eventually_ge_atTop 2).and (tendsto_inv_atTop_zero.eventually_le_const d)).mono fun H ⟨two, small⟩ => ?_⟩
  obtain ⟨ℓ, ⟨lo, hi⟩, out⟩ := out H two
  have H0 : 0 < H := by linarith
  have ℓ0 : 0 < ℓ := lo.trans_lt' (by positivity)
  obtain ⟨μ, tight, law⟩ := exists_tight ℓ0 ((sideOf_le_iff (by positivity)).2 hi) (by gcongr)
  have := tight.prob
  refine ⟨μ, tight, fun X ξ ⟨_, (ξ1 : (principalPosition ξ).1 ≤ 1), _⟩ cost o => ?_⟩
  obtain ⟨A, a, rfl⟩ := 𝒢.exists_germ X
  have e u := h.emb_scale ξ u a
  obtain ⟨g, s, off⟩ := (stands_mirror 𝒢 (a.scale (principalPosition ξ) 0)).exists_off countable_reserved (by rw [← (𝓛.emb 0).on_iff, e]; exact (SitedFieldEmbedding.on_iff _).2 o)
  rw [h.sizes] at cost
  have k : Square.BoundedAtBothEndsCost Θ.field H H (mirror Θ (scale Θ (principalPosition ξ) 0 A)) := .mk
    ((((𝒢.cost₂ a).1 (cost 1)).scale₂ a.mem (principalPosition ξ) 0 |>.mirror₂ (a.scale ..).mem).mono (by rw [Prod.fst_zero, exp_zero]; linarith))
    ((((𝒢.cost₁ a).1 (cost 0)).scale₁ a.mem (principalPosition ξ) 0 |>.mirror₁ (a.scale ..).mem).mono (by grw [ξ1, exp_one_lt_three]; linarith))
  obtain ⟨V, m, sized, mean⟩ := out _ _ _ le_rfl s.1.1 (k.perm g) countable_reserved off
  have v : Stands 𝒢 V _ := ⟨⟨(sized 1 (by simp)).isFn, (m · |>.1)⟩, rfl⟩
  refine ⟨_, ⟨V, v, sized⟩, v.on (m · |>.2), fun i θ oC l => ?_⟩
  have θc : 0 < θ / c := l.1.trans_lt' (by positivity)
  have θ0 := (div_pos_iff_of_pos_right h.pos).1 θc
  let P t u (X : 𝓛.K.Sub Unit) := excMod θ ((X.right _).prod (𝓛.emb u (Z (i, t)))) (ker (f i))
  have val t u {A X} (s : Stands 𝒢 A X) : Probe.value ⟨B (i, t), (b _).1.toTop, f i⟩ (θ / c) (principalPosition u) A = P t u (𝓛.emb u X) := by
    have x := (s.right (T i).ι).prod (b (i, t)); have y := (s.map (0 : Mat _ _)).comap (f i)
    have := h.excMod_emb u x.1.mirror y.1.mirror θc
    rw [mirror_mirror x.1.mem, mirror_mirror y.1.mem, x.2, y.2, div_mul_cancel₀ _ h.pos.ne'] at this
    simpa [P, Probe.value] using this.symm
  have eq u {X} (o : On reservedᶜ X) : (T i).value 𝓛 θ (𝓛.emb u X) = P true 0 (𝓛.emb u X) - P false 0 (𝓛.emb u X) + (Nat.card (T i).ι - rk (T i).K) := by
    have i' : Indep (𝓛.emb 0 (T i).C) (𝓛.emb u X) := On.indep_compl ((𝓛.emb 0).on_iff.2 oC) ((𝓛.emb u).on_iff.2 o)
    have k : redMod θ (ker (f i) : 𝓛.K.Sub _) = ker (f i) := Spec.eq_of_le _ ((Lax.comap_le ..).trans (by simp)) <| by
      have x := hf i (K := 𝓛.K) ⊤ ⊤ ⊤; have y := hf i (K := 𝓛.K.Red θ) ⊤ ⊤ ⊤; simp [exc] at x y; linarith
    rw [Trial.value, excMod_eq_excess _ _ θ0, inf_comm, redMod_inf_pow θ0 i']
    simp only [P, Z, excMod_eq_excess _ _ θ0, Lax.map_prod, Lax.map_right, k, hf]
    simp [excess_eq_rank_sub_rank_inf₂, inf_comm, inf_left_comm, inf_assoc]; ring
  have := (𝓛.continuous_emb (𝒢.germ A)).comp' (continuous_const_add ξ)
  have cont t : Integrable (fun u => P t 0 (𝓛.emb (ξ + u) (𝒢.germ A))) μ := tight.integrable (by unfold P; fun_prop (disch := assumption))
  have key t : |P t 0 (𝓛.emb 0 (𝒢.germ (mirror Θ V))) - ∫ u, P t 0 (𝓛.emb (ξ + u) (𝒢.germ A)) ∂μ| ≤ η / 4 + η / 4 := by
    have x := mean (i, t) (principalPosition 0) (by simp; linarith) _ l
    have := 𝓛.continuous_emb (Z (i, t))
    have k : Continuous fun u => P t u (𝓛.emb (ξ + u) (𝒢.germ A)) := by unfold P; fun_prop (disch := assumption)
    rw [val _ _ v, map_zero, law k fun u => by rw [val _ _ s, e]] at x
    refine (abs_sub_le _ _ _).trans (add_le_add x ?_)
    rw [← integral_sub (tight.integrable k) (cont t)]
    refine (norm_integral_le_of_norm_le_const (G := ℝ) (C := η / 4) (tight.ae.mono fun u m => ?_)).trans (by simp)
    refine le_trans ?_ (near (mem_closedBall_zero_iff.2 (m.trans small)) (i, t))
    simp only [P, excMod_eq_excess _ _ θ0, Real.norm_eq_abs]
    rw [abs_sub_le_iff]; constructor <;> grw [sub_le_iff_le_add.2 (excess_triangle₄ _ _ _), excess_le_dist₂, Spec.dist_le] <;> simp [dist_comm]
  simp only [eq _ o, eq _ (v.on (m · |>.2))]
  rw [integral_add (by exact (cont _).sub (cont _)) (by simp), integral_sub (cont _) (cont _), integral_const, probReal_univ, one_smul]
  have x := key true; have y := key false
  rw [abs_le] at *; constructor <;> linarith

end RankTwoForms.Lift.Near
