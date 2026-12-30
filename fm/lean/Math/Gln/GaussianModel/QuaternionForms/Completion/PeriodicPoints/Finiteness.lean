import Gln.GaussianModel.QuaternionForms.Completion.PeriodicPoints.Modules
import Gln.GaussianModel.QuaternionForms.Cover.SeriesQuotients

noncomputable section
namespace QuaternionForms.Periods
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology Global Pointwise
open GaussianFoundations (Flow)
open PowerSeries (X C constantCoeff)
open scoped ENNReal PowerSeries
variable {L E k : Type} [CField L] [OpField E] [OpField k] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {e : Const L →ᵣ E} {Γ : Ideals α} {Θ V : Set Z}

theorem seriesRank_X_pow_map (φ : k →+* E) {f : k⟦X⟧} (fin : SRk ⊤ (img f) ≠ ∞) (N : ℕ) : SRk (img (X ^ N)) (img (PowerSeries.map φ f)) = SRk (img (X ^ N)) (img f) := by
  have level (N : ℕ) : SRk ⊤ (img (PowerSeries.map φ f) ⊔ img (X ^ N)) = SRk ⊤ (img f ⊔ img (X ^ N)) := by
    rw [sup_comm, Covering.rk_level, sup_comm, Covering.rk_level, ← Mx.rk_map (φ := φ) (rank_ringHom φ)]
    congr; ext; simp [apply_ite φ]
  have a := SRk.add_of_le le_top (le_sup_left (a := img f) (b := img (X ^ N)))
  have b := SRk.add_of_le le_top (le_sup_left (a := img (PowerSeries.map φ f)) (b := img (X ^ N)))
  rw [corank_eq_iSup, iSup_congr level, ← corank_eq_iSup, ← a, level, ENNReal.add_right_inj (ne_top_of_le_ne_top fin (SRk.anti_right le_sup_left))] at b
  simpa using b

theorem quarter_le {J : RIdeal E⟦X⟧} {f m} {N : ℕ} (p : 0 ≤ m) (all : SRk ⊤ J = .ofReal m) (half : 2 * SRk (img f) J ≤ SRk ⊤ J)
    (tail : SRk (img (X ^ N)) (img f) ≤ .ofReal (m / 4)) : m / 4 ≤ N * Rk.real ⊤ (RIdeal.push (cc E) J) := by
  have rest := (seriesRank_le_rankGauge_add (Submodule.mem_sup_left (T := J) (self_mem_img f)) N).trans
    (add_le_add (mul_le_mul_right (Rk.anti_right (RIdeal.push_mono (cc E) le_sup_right)) _) tail)
  have sum := Gauge.toReal_of_add ((SRk.add_of_le le_top (le_sup_right (a := img f) (b := J))).trans all)
  replace half := ENNReal.toReal_mono (by simp) (half.trans all.le)
  replace rest := ENNReal.toReal_le_add rest (by finiteness) (by simp)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal p, ENNReal.toReal_ofReal (div_nonneg p zero_le_four), ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, Gauge.sup_self] at sum half rest
  rw [Gauge.real]; linarith

theorem half_le {Ω} {T : Chart Γ κ Ω} {χ : Act (Ext e) _} (j : Joins T.toLine e (NHom.id E).toAct χ) {y : Var e} (m : y.hom.tp ∈ Ω) {P b f}
    (i : f ∈ Γ.I P) (s : Small (Two.base L) 4⁻¹ (Two.x L b - Two.y L b - f)) (l : ‖y b‖ ≤ 4⁻¹) :
    2 * SRk (img (χ (Ext.x e b))) (RIdeal.push χ (Γ.of P (Ext.x e) (up y))) ≤ SRk ⊤ (RIdeal.push χ (Γ.of P (Ext.x e) (up y))) := by
  obtain ⟨g, k, fin⟩ := j.exists_finite y (support_point m) P
  have zero : SRk (hull ((Series.constHom Unit E).comp e) _) _ = 0 := SRk_hull_eq_zero e.toOpHom k fin
  obtain ⟨q, u, w, r, s⟩ := s.map ((Ext.x e).pair (up y)) (Var.pair_base _ _)
  have s := (Small.add (c := Ext.j e) (ε := 4⁻¹) ⟨e q, u, w, by simpa, s⟩ ((Small.const (y b)).mono l)).mono (δ := 2⁻¹) (by norm_num)
  have stab (r : Ext e) := le_zero_iff.1 ((SRk.mono_left (act_mul_hull (Γ := Γ) j.base P (Ext.x e) (up y) r)).trans zero.le)
  refine le_trans (mul_le_mul_right ?_ _) (gauge_half (B := E⟦X⟧) SRk (χ := χ) (J := RIdeal.push χ (Γ.of P (Ext.x e) (up y))) stab s)
  refine le_trans (SRk.mono_left (img_le.2 (mem_img_sup.2 ⟨1, ?_⟩))) (SRk.sup_self ..).le
  convert RIdeal.mem_push χ (show _ ∈ Γ.of P (Ext.x e) (up y) from RIdeal.mem_push _ i) using 1; simp; abel

variable (T : Chart Γ κ (α.periodic Θ)) (h : IsClasses Θ)
include h T

theorem exists_mass (n : V ∈ 𝓝 1) (k : IsCompact V) : ∃ δ > 0, ∀ {E : Type} [OpField E] {e : Const L →ᵣ E} {χ : Act (Ext e) _} (y : Var e),
    Joins T.toLine e (NHom.id E).toAct χ → y.hom.tp ∈ α.periodic Θ → δ ≤ (fibre χ).spectrum.real (near α V (Ext.x e).hom (up y).hom) := by
  obtain ⟨b, p, fin, sing⟩ : ∃ b, b ⫫ T.act ∧ SRk ⊤ (img (T.act b)) ≠ ∞ ∧ ∀ z ∈ α.periodic Θ, z.rank b ≤ 4⁻¹ := by
    obtain ⟨a, u, l⟩ := exists_singular α h.compact h.one (ε := 8⁻¹) (by norm_num)
    obtain ⟨g, p⟩ := exists_apart_copy a T.act
    obtain ⟨b, p, d, fin⟩ := T.finite (ε := 8⁻¹) (by simpa) p (by norm_num)
    refine ⟨b, p, fin, fun z m => ?_⟩
    have : z.rank (g • a) = z.rank a := by obtain ⟨_, _, _, rfl⟩ := z.exists_eq_type; simp
    linarith [l z m, abs_le.1 (z.abs_rank_sub_le (g • a) b)]
  obtain ⟨P, pos, f, mem, small⟩ := Γ.values b (ε := 4⁻¹) (by norm_num)
  obtain ⟨β, ne, sub, le⟩ := ((Profile.thin_ne_zero 1).and ((Profile.thin_subset n).and (Profile.thin_inside pos))).exists
  have pos := div_pos (Profile.mass_pos.2 ne) T.unit_pos
  obtain ⟨N, tail, big⟩ := (((tendsto_SRk_X_pow_zero fin).eventually_lt_const (u := .ofReal (β.mass / T.unit / 4)) (by simpa using pos)).and
    (eventually_gt_atTop 0)).exists
  refine ⟨β.mass / T.unit / 4 / N, by positivity, fun {E _ e χ} y j m => ?_⟩
  refine le_trans ?_ ((le_add_of_nonneg_right (norm_nonneg _)).trans (corank_add_le (Γ := Γ) (P := β) j.fibre_base _ _ (isClosed_near k ..).measurableSet
    (.of_forall fun _ => Exists.imp fun _ => And.imp_left (@sub _)) (zero_mem _)))
  obtain ⟨z, x⟩ := j.x
  obtain ⟨g, fix, p⟩ := p.exists_away z
  let φ := (MulSemiringAction.toRingHom 𝔖 E g).comp e.toRingHom
  replace x : χ (Ext.x e (g • b)) = PowerSeries.map φ (T.act b) := (x _ p).trans (by ext; simp [Act.smul_eq_iff.1 fix, φ])
  rw [← push_fibre, div_le_iff₀' (by simpa)]
  exact quarter_le pos.le (j.jets y (support_point m) β) (half_le j m (b := g • b) (Γ.smul_mem g (Γ.anti le.le mem))
    (by simpa [smul_sub] using small.smul g) (by simpa using sing _ m)) (by rw [x, seriesRank_X_pow_map φ fin]; exact tail.le)

theorem exists_bound (n : V ∈ 𝓝 1) : ∃ N : ℕ, ∀ {E : Type} [OpField E] {e : Const L →ᵣ E} (l : List (Var e)), (∀ y ∈ l, y.hom.tp ∈ α.periodic Θ) →
    l.Pairwise (fun y z => ∀ σ ∈ V, y ≠ α.move σ z) → l.length < N := by
  obtain ⟨U, ⟨n, k⟩, s⟩ := (compact_basis_nhds (1 : Z)).prod_self.mem_iff.1
    (nhds_prod_eq.ge ((by fun_prop : Continuous fun p : Z × Z => p.1⁻¹ * p.2).tendsto' (1, 1) 1 (by simp) n))
  obtain ⟨δ, p, mass⟩ := exists_mass T h n k
  refine (exists_nat_gt (1 / δ)).imp fun N big E _ e l m d => Nat.cast_lt.1 (lt_of_le_of_lt ((le_div_iff₀ p).2 ?_) big)
  obtain ⟨χ, j⟩ := exists_joins_id T.toLine e
  have := (Finset.sum_le_sum fun (i : Fin l.length) _ => mass (l.get i) j (m _ (by simp))).trans
    (sum_measureReal_le_measureReal_univ (s := .univ) (fun _ _ => (isClosed_near k ..).measurableSet) (Pairwise.set_pairwise ((pairwise_disjoint_on _).2 ?_) _))
  · simpa [Measure.real, Act.spectrum_univ, j.one] using this
  refine fun a b lt => disjoint_left.2 fun τ x y => ?_
  obtain ⟨K, _, ψ, rfl⟩ := τ.exists_eq_type
  obtain ⟨⟨σ, u, x⟩, τ, w, y⟩ := And.intro (tp_mem_near_iff.1 x) (tp_mem_near_iff.1 y)
  refine List.pairwise_iff_get.1 d a b lt _ (s (a := (σ, τ)) ⟨u, w⟩) ?_
  have : α.move σ (l.get a) = α.move τ (l.get b) := Var.ext fun a => (ψ.comp (Ext.j e)).toOpHom.injective ((x a).symm.trans (y a))
  simpa using congrArg (α.move σ⁻¹) this

theorem exists_net (n : V ∈ 𝓝 1) {I : Type*} (y : I → Var e) (m : ∀ i, (y i).hom.tp ∈ α.periodic Θ) :
    ∃ s : Finset I, ∀ i, ∃ j ∈ s, ∃ σ ∈ V, y i = α.move σ (y j) := by
  classical
  obtain ⟨N, b⟩ := exists_bound T h n
  by_contra! k
  obtain ⟨l, rfl, d⟩ : ∃ l : List I, l.length = N ∧ l.Pairwise fun i j => ∀ σ ∈ V, y i ≠ α.move σ (y j) :=
    N.rec ⟨[], by simp⟩ fun _ ⟨l, p, d⟩ => let ⟨i, k⟩ := k l.toFinset; ⟨i :: l, by simpa, .cons (by simpa using k) d⟩
  simpa using b (l.map y) (by simp [m]) (List.pairwise_map.2 d)

theorem exists_large (e : Const L →ᵣ E) : ∃ (K : Type) (_ : OpField K) (φ : E →ᵣ K), ∀ (K' : Type) [OpField K'] (ψ : K →ᵣ K')
    (x : Var (ψ.comp (φ.comp e))), x.hom.tp ∈ α.periodic Θ → ∃ y : Var (φ.comp e), ∀ a, x a = ψ (y a) := by
  obtain ⟨N, b⟩ := exists_bound T h univ_mem
  by_contra! k
  suffices ∃ (K : Type) (_ : OpField K) (φ : E →ᵣ K) (l : List (Var (φ.comp e))), l.length = N ∧ (∀ y ∈ l, y.hom.tp ∈ α.periodic Θ) ∧
    l.Pairwise fun y z => ∀ σ ∈ univ, y ≠ α.move σ z from let ⟨_, _, _, l, p, m, d⟩ := this; (b l m d).ne p
  refine N.rec ⟨E, ‹_›, .id E, [], rfl, nofun, .nil⟩ fun n ⟨K, _, φ, l, p, m, d⟩ => ?_
  obtain ⟨K', _, ψ, x, i, k⟩ := k K _ φ
  refine ⟨K', ‹_›, ψ.comp φ, x :: l.map (·.map ψ (ψ.comp (φ.comp e))), congrArg Nat.succ ((l.length_map _).trans p), List.forall_mem_cons.2 ⟨i, List.forall_mem_map.2 fun y i => ?_⟩,
    .cons (List.forall_mem_map.2 fun y _ σ _ q => ?_) (d.map _ fun y z d σ i q => d σ i (Var.ext fun a => ψ.toOpHom.injective (congrArg (·.hom a) q)))⟩
  · convert m y i using 1; ext; exact ψ.rank_map _
  · exact (k (α.move σ y)).elim fun a k => k congr($q a)

end QuaternionForms.Periods
