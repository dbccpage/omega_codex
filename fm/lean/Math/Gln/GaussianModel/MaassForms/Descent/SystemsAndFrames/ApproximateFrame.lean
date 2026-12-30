import Gln.GaussianModel.MaassForms.Descent.SystemsAndFrames.Multiplication
import Gln.GaussianModel.MaassForms.Descent.RationalFrames

namespace Maass.Descent.Compare
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Filter Topology

variable {G : HaarGroup} {S : Scene G} {R : Set Site} {θ δ : ℝ} {T : Frame S.Ω G S.P}

section
variable (m : T ∈ S.v.frames)
include m

theorem van_jets {s : Set (Divisor G S.P)} (u : Divisor.Uniform s) (p : 0 < θ) : ∀ᶠ α : Profile G in thin G, ∀ ψ : Profile G, ψ.about S.x ∈ s →
    ψ.mass + α.mass ≤ T.width → van (S.ord ψ) (T.K (ψ.about S.x)) (T.K (α.about S.v.pt)) ≤ θ * (T.unit * α.mass) := by
  filter_upwards [S.W.len_jets u T.width p] with α h ψ e l
  have d := S.rational.div ψ
  have b := S.W.bdl_iff.2 (S.v.subbundle_kernel m α)
  have k : sat (sheaf (T.K (α.about S.v.pt)) ⊔ sheaf (T.K (ψ.about S.x))) =
      sat (sheaf (T.K (α.about S.v.pt)) ⊔ sheaf (T.K 0) ⊓ ideal (S.W.div (ψ.about S.x))) := by
    simp only [Hom.map_sup, Hom.map_inf, sat_sheaf b, sat_sheaf (S.W.neutral_iff.2 (S.v.const_K m d)).1,
      sat_sheaf (S.W.neutral_iff.2 (S.v.const_K_zero m)).1, sat_ideal, inf_top_eq, sup_eq_right.2 (T.K_le _)]
    rw [← T.K_inf (by simpa [Divisor.sup_eq_add (S.v.disjoint_about d α), add_comm] using l), (S.v.disjoint_about d α).eq_bot, Divisor.bot_eq_zero]
  rw [van, Scene.ord, Places.lenMod_order (S.W.div_nonneg _), Places.lenMod_order (S.W.div_nonneg _), pow_unit, len_sup_eq]
  linarith [h T m le_rfl _ e d (by simpa), len_nonneg k.ge, len_mono le_sup_right (sup_le_sup_left inf_le_right _) k.le]

theorem ht_jets (pw : 0 < T.width) (p : 0 < θ) : ∀ᶠ α : Profile G in thin G, ht (T.K (α.about S.v.pt)) ≤ T.unit * α.mass * (T.width + θ) := by
  obtain ⟨t, pt, e⟩ := exists_pos_mul_lt p S.C.bound
  filter_upwards [thin_le pt] with α l
  have i : ∫ g, α g ^ 2 ≤ t * α.mass := by
    rw [α.mass_eq_integral, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (α.integrable.const_mul t)
      (.of_forall fun g => (sq _).trans_le (mul_le_mul_of_nonneg_right (l g) (α.nonneg g)))
  have := T.unit_pos; have := S.C.bound_nonneg; have := α.mass_nonneg
  rw [S.W.ht_eq]
  linear_combination S.v.ht_K_le m pw.le α + T.unit * S.C.bound * i + T.unit * α.mass * e.le

theorem eventually_twist (pw : 0 < T.width) (j : Disjoint R T.sites) (p : 0 < θ) {χ : Profile G} (e : χ.mass = 1) : ∀ᶠ α : Profile G in thin G,
    ∃ ψ : Profile G, ψ.mass = T.width - α.mass ∧ (∀ E, Disjoint (χ.about S.x) E → Disjoint (ψ.about S.x) E) ∧
      IsTwist R θ (T.unit * α.mass) (T.K (α.about S.v.pt)) (T.K (ψ.about S.x)) ψ := by
  have q : 0 < θ / 3 := by positivity
  filter_upwards [van_jets m ((Divisor.Uniform.about χ).smul T.width) q, ht_jets m pw q, tendsto_mass_thin.eventually (ge_mem_nhds pw),
    tendsto_mass_thin.eventually (ge_mem_nhds q), thin_mass_pos] with α v h l l' pα
  have mass : ((T.width - α.mass) • χ).mass = T.width - α.mass := by simp [e, l]
  replace v := v ((T.width - α.mass) • χ) ⟨_, sub_le_self _ pα.le, _, ⟨_, rfl⟩, (Divisor.about_smul ..).symm⟩ (by linarith)
  refine ⟨_, mass, fun E d => Divisor.disjoint_def.2 fun y => (Divisor.disjoint_def.1 d y).imp_left fun z => by simp [Divisor.about_smul, z], ?_⟩
  generalize (T.width - α.mass) • χ = ψ at mass v
  have pu := T.unit_pos
  have n := S.W.neutral_iff.2 (S.v.const_K m (S.rational.div ψ))
  have r : rk (T.K (ψ.about S.x)) = T.unit * α.mass := by simp [T.rk_K, mass]
  refine ⟨n, On.compl (T.on_K _) j, r, v.trans (by gcongr; linarith), fun {φ} d => ?_⟩
  have z := excess_mul_integral_le (S.isIdeal (φ + ψ)) n (S.W.bdl_iff.2 (S.v.subbundle_kernel m α))
  rw [van_ord_add d, S.integral_ord, Divisor.mass_add, mass, excess_eq_rank_sub_rank_inf₂, ← T.K_add (S.v.disjoint_about (S.rational.div ψ) α).symm, r,
    T.K_eq_bot.2 (by simp [mass]), rk_bot] at z
  linear_combination z + v + h + T.unit * α.mass * l'

theorem eventually_near (pw : 0 < T.width) (cR : R.Countable) (j : Disjoint R T.sites) (s : Finset (Profile G)) (p : 0 < δ) :
    ∀ᶠ σ in systems S R T.width, NearFrame T S.x s δ σ.N σ.K := by
  classical
  obtain ⟨γ, pγ, rfl⟩ : ∃ γ > 0, 200 * (100 * γ) = δ := ⟨δ / 20000, by positivity, by ring⟩
  have q : 0 < γ ^ 2 * T.width := by positivity
  have pu := T.unit_pos
  obtain ⟨χ₁, e₁, d₁⟩ := (∑ φ ∈ insert 0 s, φ.about S.x).exists_disjoint S.x zero_le_one
  obtain ⟨χ₂, e₂, d₂⟩ := (χ₁.about S.x).exists_disjoint S.x zero_le_one
  have v (φ : Profile G) : ∀ᶠ α : Profile G in thin G,
      van (S.ord φ) (T.K (φ.about S.x)) (T.K (α.about S.v.pt)) ≤ γ ^ 2 * T.width / 2 * (T.unit * α.mass) := by
    obtain l | l := le_or_gt T.width φ.mass
    · filter_upwards [thin_mass_pos] with α p
      rw [T.K_eq_bot.2 (by simpa), van_bot]; positivity
    · filter_upwards [van_jets m (.about φ) (half_pos q), tendsto_mass_thin.eventually (ge_mem_nhds (sub_pos.2 l))] with α h l
      exact h φ ⟨_, rfl⟩ (by linarith)
  obtain ⟨α, pα, l, h, v, ⟨ψ₁, m₁, j₁, t₁⟩, ψ₂, m₂, j₂, t₂⟩ := (thin_mass_pos.and <| (tendsto_mass_thin.eventually (ge_mem_nhds (mul_pos pγ pw))).and <|
    ((tendsto_mass_thin.eventually (ge_mem_nhds (half_pos pw))).and (ht_jets m pw (mul_pos pγ pw))).and <|
    ((insert 0 s).eventually_all.2 fun φ _ => v φ).and <| (eventually_twist m pw j q e₁).and (eventually_twist m pw j q e₂)).exists
  have d := j₁ _ (j₂ _ d₂).symm
  have e : 1 - (T.width - α.mass) / T.width = α.mass / T.width := by field_simp; ring
  have b := S.W.bdl_iff.2 (S.v.subbundle_kernel m α)
  have le (E) : T.K E ≤ T.K ((0 : Profile G).about S.x) := by simpa using T.K_le E
  have := nearIso b (On.compl (T.on_K _) j) pw pγ (mul_pos pu pα) t₁ t₂ d (by rwa [m₁, e, div_le_iff₀ pw]) cR (Y := fun φ => T.K (φ.about S.x)) s
    (by rwa [m₂, e, div_le_iff₀ pw]) (by rw [m₁, e]; positivity) ?_ (le _) (le _) (le _) ?_ ?_ (h.2.trans_eq (by ring))
    (fun φ => S.W.neutral_iff.2 (S.v.const_K m (S.rational.div φ))) (fun _ => On.compl (T.on_K _) j) (fun _ => le _) (fun φ => ?_)
    fun φ k => ⟨(j₁ _ (Divisor.disjoint_sum_right.1 d₁ φ (by simpa using k))).symm, v φ (by simpa using k)⟩
  · simpa only [NearFrame, Divisor.about_zero] using this
  · rw [← T.K_add d, T.K_eq_bot]; simp only [Divisor.mass_add, Divisor.mass_about]; linarith [h.1]
  · rw [T.rk_K_of_le (by simpa using pw.le), T.rk_K_of_le (by rw [Divisor.mass_about]; linarith [h.1])]; simp; ring
  · rw [slopesLe_iff (isSubbundlePair_bot b), S.W.h0_eq b]; simpa [m₁] using S.v.h0_K_le m α α.mass
  · rw [m₁, e, T.rk_K, Divisor.mass_about, one_sub_div pw.ne', show max ((T.width - φ.mass) / T.width) 0 = max (T.width - φ.mass) 0 / T.width by
      rw [← max_div_div_right pw.le, zero_div]]
    ring
end

theorem nearIso_perm {I : Type} {N N' : S.Ω.Sub Unit} {X X' : I → S.Ω.Sub Unit} (h : NearIso ⊤ δ N X N' X') (g) :
    NearIso ⊤ δ (perm g N) (fun i => perm g (X i)) (perm g N') fun i => perm g (X' i) := fun R c => by
  obtain ⟨Q, Q', Θ, -, -, -, o, o', n, n', t, d⟩ := h _ (c.preimage g.injective)
  refine ⟨perm g Q, perm g Q', perm g Θ, trivial, trivial, trivial, on_perm.2 o, on_perm.2 o', ?_, ?_, by simpa using t.hom (perm g).toHom, fun i => ?_⟩
  · rwa [Ne, ← rk_eq_zero, Emb.rk_eq, rk_eq_zero]
  · rwa [Ne, ← rk_eq_zero, Emb.rk_eq, rk_eq_zero]
  · simpa only [← Hom.map_inf, ← Hom.map_relImage, Emb.dist_eq, Emb.rk_eq] using d i

theorem near (s : Finset (Profile G)) (m : T ∈ S.v.frames) (pw : 0 < T.width) (p : 0 < δ) :
    ∃ ε > 0, ∃ s' : Finset (Profile G), ∀ (N A : S.Ω.Sub Unit) (K : Profile G → S.Ω.Sub Unit), IsComplete T.width ε N A →
      (∀ ψ ∈ s', IsKernel T.width ε N A (S.ord ψ) (K ψ)) → NearFrame T S.x s δ N K := by
  obtain ⟨u, i, new⟩ := Site.exists_new ℕ T.countable
  obtain ⟨ε, e, s', l, h⟩ := exists_of_eventually (Set.infinite_range_of_injective i) pw
    (eventually_near m pw (Set.countable_range u) (Set.disjoint_left.2 (Set.forall_mem_range.2 new)) s (half_pos p)) s
  refine ⟨ε, e, s', fun N A K c k => ?_⟩
  obtain ⟨g, σ, n, eN, -, eK, -⟩ := h N A K c k
  have := (nearIso_perm n g⁻¹).trans (δ' := δ / 2) (N'' := T.K 0) (X'' := fun ψ : s => T.K (ψ.1.about S.x)) (fun R c => by
    obtain ⟨Q, Q', Θ, -, -, -, o, o', n, n', t, d⟩ := (Frame.IsCopy.move T g⁻¹).symm.near _ (fun i => (s.equivFin.symm i).1.about S.x) (half_pos p) R c
    exact ⟨Q, Q', Θ, trivial, trivial, trivial, o, o', n, n', t, fun ψ => by simpa using d (s.equivFin ψ)⟩) fun _ => by simpa using T.K_le _
  simpa [NearFrame, eN, fun ψ : s => eK ψ (l ψ.2)] using this

end Maass.Descent.Compare
