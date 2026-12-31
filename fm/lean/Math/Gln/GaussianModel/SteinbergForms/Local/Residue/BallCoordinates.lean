import Gln.GaussianModel.SteinbergForms.Local.Residue.JetMatrixReading
import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.TorsionPointMeans
import Gln.GaussianModel.SteinbergForms.Local.UniversalCoverEstimates

noncomputable section
namespace SteinbergForms.Local.Residue
open MvPolynomial SteinbergRankThree.Half Set
open Filter hiding map
open SteinbergRankThree.Datum (ℓ)

variable [SteinbergRankThree.Datum] {ι α β S : Type} [Fintype ι] {k : ℕ} {τ : Pt ι → ι → ℂ_[ℓ]} {f : Pt ι → ℂ_[ℓ]} {ϱ : ℂ_[ℓ]} {x : Pt ι} {r ε : ℝ}

def limits (v : S → β → ℂ_[ℓ]) (U : Set S) : Subalgebra ℂ_[ℓ] (S → ℂ_[ℓ]) where
  carrier := {f | (∃ c > 0, ∀ x ∈ U, ‖f x‖ ≤ c) ∧ ∀ ε > 0, ∃ p : MvPolynomial β Cl, ∀ x ∈ U, ‖f x - aeval (v x) p‖ ≤ ε}
  algebraMap_mem' c := ⟨⟨‖c‖ + 1, by positivity, by simp⟩, fun ε p => (UniformSpace.Completion.denseRange_coe.exists_dist_lt c p).elim fun d h =>
    ⟨C d, fun x _ => by rw [aeval_C, ← dist_eq_norm]; exact h.le⟩⟩
  add_mem' := fun ⟨⟨c, c₀, a⟩, u⟩ ⟨⟨d, d₀, b⟩, w⟩ => ⟨⟨c + d, add_pos c₀ d₀, fun x m => norm_add_le_of_le (a x m) (b x m)⟩, fun ε o => by
    obtain ⟨⟨p, u⟩, q, w⟩ := And.intro (u ε o) (w ε o)
    exact ⟨p + q, fun x m => by rw [map_add, Pi.add_apply, add_sub_add_comm]; exact add_le (u x m) (w x m)⟩⟩
  mul_mem' := fun ⟨⟨c, c₀, a⟩, u⟩ ⟨⟨d, d₀, b⟩, w⟩ => ⟨⟨c * d, mul_pos c₀ d₀, fun x m => norm_mul_le_of_le (a x m) (b x m)⟩, fun ε o => by
    obtain ⟨⟨p, u⟩, q, w⟩ := And.intro (u _ (lt_min c₀ (div_pos o d₀))) (w _ (div_pos o c₀))
    refine ⟨p * q, fun x m => ?_⟩
    obtain ⟨u, u'⟩ := le_min_iff.1 (u x m)
    convert add_le ((norm_mul_le_of_le u' (b x m)).trans (div_mul_cancel₀ _ d₀.ne').le)
      ((norm_mul_le_of_le (w x m) (sub_le (a x m) u)).trans (div_mul_cancel₀ _ c₀.ne').le) using 2
    rw [map_mul, Pi.mul_apply]; ring⟩

theorem norm_series_le (l : ∀ x, ‖τ x‖ < 1) (z : τ 0 = 0) (h : IsSeries τ f) (o : f 0 = 0) : ‖f x‖ ≤ ‖τ x‖ := by
  obtain ⟨F, m, e⟩ := (LocalThetaSections.isSeries_iff l).1 h
  rw [← e] at o ⊢
  exact LocalThetaSections.ev_le_of_low m (l x).le (pow_one _).le fun d h => by simp_all [Finsupp.degree_eq_zero_iff]

theorem norm_coords (h : IsCoords k τ) : ‖τ x‖ = ‖coordAt k x‖ :=
  have l (x) : ‖τ x‖ ≤ ‖coordAt k x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
    norm_series_le (LocalThetaSections.coordAt_lt k) (LocalThetaSections.coordAt_zero k) (h.series j) (congrFun h.zero j)
  (l x).antisymm <| (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
    norm_series_le (fun x => (l x).trans_lt (LocalThetaSections.coordAt_lt k x)) h.zero (h.inverse j) (by simp)

theorem coordAt_le_iff (h : (ℓ : ℝ)⁻¹ ≤ r) : ‖coordAt k x‖ ≤ r ↔ ‖x‖ ≤ r ^ ℓ ^ k := by
  have p := inv_p_pos.le.trans h
  rw [pi_norm_le_iff_of_nonneg p, pi_norm_le_iff_of_nonneg (pow_nonneg p _)]
  exact forall_congr' fun j => by rw [coordAt, apply_le_iff h, ← norm_root_pow k (x j), pow_le_pow_iff_left₀ (norm_nonneg _) p (NeZero.ne _)]

theorem mem_cube {x : ι → ℂ_[ℓ]} : x ∈ cube ι ↔ ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).symm

theorem norm_shrink (h : IsCoords k τ) : ‖(ϱ⁻¹ • τ) x‖ = ‖coordAt k x‖ / ‖ϱ‖ := by simp [norm_smul, norm_coords h, inv_mul_eq_div]

theorem eventually_radius {r'} (p : 0 ≤ r') (l : r' < r) (o : r < 1) : ∀ᶠ k in atTop, ∃ ϱ : Cl, 0 < ‖ϱ‖ ∧ ‖ϱ‖ < 1 ∧
    ∀ x : Pt ι, (‖coordAt k x‖ ≤ ‖ϱ‖ → ‖x‖ ≤ r) ∧ (‖x‖ ≤ r' → ‖coordAt k x‖ < ‖ϱ‖) := by
  obtain ⟨s, a, b⟩ := exists_between l
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one inv_p_pos.le inv_p_lt).comp
    (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : ℓ.Prime).one_lt)).eventually_le_const (p.trans_lt a)] with k h
  have z := NeZero.ne (ℓ ^ k)
  have root {s : ℝ} (p : 0 ≤ s) : ∃ t ≥ 0, t ^ ℓ ^ k = s := ⟨_, Real.rpow_nonneg p _, Real.rpow_inv_natCast_pow p z⟩
  obtain ⟨s, s₀, rfl⟩ := root (p.trans a.le)
  obtain ⟨r, r₀, rfl⟩ := root (p.trans l.le)
  replace h := le_of_pow_le_pow_left₀ z s₀ h
  obtain ⟨ϱ, u, v⟩ := exists_norm_between (inv_p_pos.trans_le h) (lt_of_pow_lt_pow_left₀ _ r₀ b)
  exact ⟨ϱ, lt_of_le_of_lt s₀ u, v.trans ((pow_lt_one_iff_of_nonneg r₀ z).1 o), fun x =>
    ⟨fun l => (coordAt_le_iff (by linarith)).1 (l.trans v.le), fun l => ((coordAt_le_iff h).2 (l.trans a.le)).trans_lt u⟩⟩

theorem eventually_limits {Y : Set S} {u : α → S → Cl} (l : ∀ a, ∀ y ∈ Y, ‖u a y‖ ≤ 1) {f} (m : f ∈ mixed ι u) :
    ∀ᶠ k in atTop, ∀ ξ : Pt ι → ι → ℂ_[ℓ], polys ι k ≤ limits ξ (ξ ⁻¹' cube ι) →
      f ∈ limits (fun z => Sum.elim (ξ z.2) fun a => (u a z.1 : ℂ_[ℓ])) (Y ×ˢ (ξ ⁻¹' cube ι)) := by
  induction m using Algebra.adjoin_induction with
  | algebraMap c => exact .of_forall fun _ _ _ => algebraMap_mem _ c
  | add _ _ _ _ a b => filter_upwards [a, b] with k a b ξ h using add_mem (a ξ h) (b ξ h)
  | mul _ _ _ _ a b => filter_upwards [a, b] with k a b ξ h using mul_mem (a ξ h) (b ξ h)
  | mem _ m =>
    classical
    obtain ⟨a, rfl⟩ | ⟨⟨n, j⟩, rfl⟩ := m
    · exact .of_forall fun _ _ _ => ⟨⟨1, one_pos, fun z m => by simpa using l a _ m.1⟩, fun ε p => ⟨X (.inr a), by simp [p.le]⟩⟩
    filter_upwards [LocalThetaSections.eventually_le_pow ‖(Pi.single j ((ℓ : ℚ_[ℓ])⁻¹ ^ n) : ι → ℚ_[ℓ])‖] with k l ξ h
    obtain ⟨⟨c, p, a⟩, b⟩ := h (sub_mem (Algebra.subset_adjoin ⟨_, l, rfl⟩) (one_mem _))
    simp only [Pi.sub_apply, LocalThetaSections.chr_single] at a b
    exact ⟨⟨c, p, fun z m => a _ m.2⟩, fun ε p => (b ε p).elim fun q b => ⟨rename .inl q, fun z m => by rw [aeval_rename]; exact b _ m.2⟩⟩

variable (p : 0 < ‖ϱ‖) (l : ‖ϱ‖ < 1)
include p l

theorem exists_truncation {R : Type} [CommRing R] (χ : R →+* ℂ_[ℓ]) (b : ∀ r, ‖χ r‖ ≤ 1) (r) (e : χ r = ϱ) (F : (ι →₀ ℕ) → R)
    (h : HasSeries τ (χ ∘ F) f) (o : 0 < ε) : ∃ q : MvPolynomial ι R, ∀ x, (ϱ⁻¹ • τ) x ∈ cube ι → ‖f x - q.eval₂ χ ((ϱ⁻¹ • τ) x)‖ ≤ ε := by
  classical
  have fin := eventually_cofinite.1 (((tendsto_pow_atTop_nhds_zero_of_lt_one p.le l).comp (LocalThetaSections.tendsto_degree (ι := ι))).eventually_le_const o)
  refine ⟨∑ d ∈ fin.toFinset, C (F d) * ∏ j, (C r * X j) ^ d j, fun x m => le_of_tendsto (Tendsto.sub_const (h x) _).norm ?_⟩
  rw [mem_cube, Pi.smul_apply, norm_smul, norm_inv, inv_mul_le_one₀ p] at m
  refine (eventually_ge_atTop fin.toFinset).mono fun T le => ?_
  simp only [eval₂_sum, eval₂_mul, eval₂_prod, eval₂_pow, eval₂_C, eval₂_X, e, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (norm_pos_iff.1 p),
    Function.comp_apply]
  rw [← Finset.sum_sdiff_eq_sub (by simpa using le)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg o.le fun d n => ?_
  grw [norm_mul, b, one_mul, LocalThetaSections.norm_mono_le, m]
  simpa using (Finset.mem_sdiff.1 n).2

variable (h : IsCoords k τ)
include h

theorem bdd_cube : LocalThetaSections.Bdd ((ϱ⁻¹ • τ) ⁻¹' cube ι) :=
  (LocalThetaSections.bdd_iff k).2 <| .of_le l fun x m => by rwa [mem_preimage, mem_cube, norm_shrink h, div_le_one p] at m

theorem polys_le_limits : polys ι k ≤ limits (ϱ⁻¹ • τ) ((ϱ⁻¹ • τ) ⁻¹' cube ι) := by
  set A := limits (ϱ⁻¹ • τ) ((ϱ⁻¹ • τ) ⁻¹' cube ι)
  have lim {f} (t : Pt ι → ι → ℂ_[ℓ]) (m : ∀ j, (t · j) ∈ A) (b : f ∈ LocalThetaSections.characterClosureSubring (LocalThetaSections.lev ι k))
      (h : ∀ ε > 0, ∃ q, ∀ x ∈ (ϱ⁻¹ • τ) ⁻¹' cube ι, ‖f x - eval (t x) q‖ ≤ ε) : f ∈ A := by
    refine ⟨⟨1, one_pos, fun x _ => LocalThetaSections.characterClosureSubring.le b x⟩, fun ε o => ?_⟩
    have k (q) : (fun x => eval (t x) q) ∈ A := by
      induction q using MvPolynomial.induction_on <;> simp only [eval_C, map_add, map_mul, eval_X]
      exacts [A.algebraMap_mem _, A.add_mem ‹_› ‹_›, A.mul_mem ‹_› (m _)]
    obtain ⟨q, a⟩ := h ε o
    exact ((k q).2 ε o).imp fun _ b x m => LocalThetaSections.near_trans (a x m) (b x m)
  refine Algebra.adjoin_le (image_subset_iff.2 fun a m => lim (coordAt k) (fun j => ?_) (LocalThetaSections.characterClosureSubring.chr m) fun ε o => ?_)
  · refine lim (ϱ⁻¹ • τ) (fun j => ⟨⟨1, one_pos, fun _ m => m j⟩, fun _ o => ⟨X j, by simp [o.le]⟩⟩) (LocalThetaSections.characterClosureSubring.coord k j) fun ε o => ?_
    obtain ⟨F, b, e⟩ := h.inverse j
    obtain ⟨q, e⟩ := exists_truncation p l LocalThetaSections.unitBallSubring₈.subtype (·.2) ⟨ϱ, l.le⟩ rfl (fun d => ⟨F d, b d⟩) e o
    exact ⟨map LocalThetaSections.unitBallSubring₈.subtype q, by simpa only [eval_map, mem_preimage] using e⟩
  · obtain ⟨F, b, e⟩ := LocalThetaSections.characterClosureSubring.exists_ev (LocalThetaSections.characterClosureSubring.chr (𝔞 := LocalThetaSections.lev ι k) m)
    exact (LocalThetaSections.characterClosureSubring.exists_trunc (LocalThetaSections.characterClosureSubring.coord k) (LocalThetaSections.coordAt_zero k) b (bdd_cube p l h) o).imp fun _ h => by simpa only [e] using h.2

theorem onto_cube {t} (m : t ∈ cube ι) : ∃ x, (ϱ⁻¹ • τ) x = t :=
  (h.onto (ϱ • t) (by grw [norm_smul, mem_cube.1 m, mul_one]; exact l)).imp fun x e => by rw [Pi.smul_apply, e, inv_smul_smul₀ (norm_pos_iff.1 p)]

theorem chart : Chart k (ϱ⁻¹ • τ) where
  up q := by
    induction q using MvPolynomial.induction_on' with
    | add _ _ a b =>
      intro ε o
      obtain ⟨⟨f, m, a⟩, g, n, b⟩ := And.intro (a ε o) (b ε o)
      exact ⟨f + g, add_mem m n, fun x m => by rw [map_add, Pi.add_apply, add_sub_add_comm]; exact add_le (a x m) (b x m)⟩
    | monomial d c =>
      intro ε o
      obtain ⟨δ, o, lt⟩ := exists_pos_mul_lt o ‖c * ∏ j, ϱ⁻¹ ^ d j‖
      obtain ⟨g, m, a⟩ := LocalThetaSections.characterClosureSubring.exists_poly (LocalThetaSections.characterClosureSubring.prod (s := .univ) fun j => pow_mem (h.series j).mem_characterClosureSubring (d j)) _ (bdd_cube p l h) δ o
      refine ⟨(c * ∏ j, ϱ⁻¹ ^ d j) • g, Subalgebra.smul_mem _ m _, fun x m => le_trans (le_of_eq ?_) ((norm_mul_le_of_le le_rfl (a x m)).trans lt.le)⟩
      rw [eval_monomial, Finsupp.prod_pow]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, mul_sub, mul_assoc, Pi.pow_apply]
  down n := by
    have z : 0 < ((ℓ : ℝ) ^ n) ^ Fintype.card ι := pow_pos (pow_pos p_pos _) _
    obtain ⟨B, e⟩ := exists_negPower_eq_of_pos (inv_pos.2 z)
    have same {x y} (e : coordAt k y = coordAt k x) : (ϱ⁻¹ • τ) y = (ϱ⁻¹ • τ) x :=
      funext fun j => congrArg (ϱ⁻¹ * ·) (LocalThetaSections.characterClosureSubring.periodic (h.series j).mem_characterClosureSubring e)
    have per (T) : Periodic k ((ϱ⁻¹ • τ) ⁻¹' T) := fun x m y e => by rwa [mem_preimage, same e]
    refine ⟨B, fun T s T' s' f θ θ' H => ?_⟩
    obtain ⟨g, m, a, b⟩ := H.down (per T) (per T') fun _ _ e => congrArg f (same e)
    simp only [negPower_add_eq_mul, e, ← div_eq_mul_inv, mul_div_cancel₀ _ z.ne'] at a b
    obtain ⟨q, c⟩ := (polys_le_limits p l h m).2 _ (lt_min (zero_lt_negPower θ) (zero_lt_negPower θ'))
    refine ⟨map (algebraMap _ _) q, fun x m => ?_, fun x m => ?_⟩ <;> rw [eval_map]
    · obtain ⟨x, rfl⟩ := onto_cube p l h (s m)
      exact LocalThetaSections.near_trans (a x m) ((c x (s m)).trans (min_le_left ..))
    · obtain ⟨x, rfl⟩ := onto_cube p l h (s' m)
      exact LocalThetaSections.le_of_near (((norm_sub_rev ..).trans_le (c x (s' m))).trans (min_le_right ..)) (b x m)

end SteinbergForms.Local.Residue
