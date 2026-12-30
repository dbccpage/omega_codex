import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.TiltedHeightsCost
import Gln.GaussianModel.RankTwo.Multipliers.Tails.RigidTransport

noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Tails Filter Topology

section
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {N A Y : Ω.Sub Unit} {S : Set Site} {ε η μ : ℝ} {p : Pt k F} {Z G H : Sys Ω}

theorem rigid_off (h : Rigid k p.sites p.part p.value p.mass η Z G H) (z : Z.Over k F) (c : S.Countable) :
    Rigid k (p.sites ∪ S) p.part p.value p.mass η Z G H := by
  obtain ⟨T, N, A, W, K, K', R, ⟨rfl, rfl, rfl⟩, ⟨_, _, _, _, _, _, _⟩, ⟨q, r, l⟩, span, null⟩ := h
  obtain ⟨U, u, _, _, _, _, _, _⟩ := Site.exists_large (p := fun U => On U N ∧ On U A ∧ On U W ∧ On U K ∧ On U K' ∧ On U R) (by simp [eventually_on])
  have u' : (U \ p.sites).Countable := u.mono Set.sdiff_subset
  obtain ⟨f, d⟩ := Site.exists_disjoint u' (p.countable.union c)
  obtain ⟨g, fix, e⟩ := Site.exists_glue₂ p.countable u' 1 f Set.disjoint_sdiff_right (by simpa using d.mono_left Set.subset_union_left)
  rw [← Set.image_congr e] at d
  have on {X : Ω.Sub Unit} (o : On ((U \ p.sites) \ T) X) : On (p.sites ∪ S ∪ g '' ((U \ p.sites) ∩ T))ᶜ (perm g X) :=
    On.compl (On.image o g) (Set.disjoint_union_left.2 ⟨d.mono_right (Set.image_mono Set.sdiff_subset), (Set.disjoint_image_iff g.injective).2 (by grind)⟩)
  refine ⟨g '' ((U \ p.sites) ∩ T), perm g N, perm g A, perm g W, perm g K, perm g K', perm g R, by simp,
    ⟨On.compl (On.image (by sites) g) d, d.mono_right (Set.image_mono Set.inter_subset_left), On.image (by sites) g, On.image (by sites) g, on (by sites),
      on (by sites), on (by sites)⟩, ⟨by simpa only [Hom.map_inf] using (perm g).mono q, k.perm_mem g r, by simpa only [Hom.map_inf] using (perm g).mono l⟩, ?_, ?_⟩
  · simpa only [Hom.map_inf, Hom.map_sup] using (excess_perm₂ g ..).trans_le span
  · simpa only [Hom.map_inf, Hom.map_sup, On.fixed p.on_part fix, p.value_perm (Sys.over_sys.1 z).1 (Sys.over_sys.1 z).2.1 fix] using (excess_perm₂ g ..).trans_le null

theorem rigid_divide (h : Rigid k p.sites p.part p.value p.mass η Z G H) (o : Z.Over k F) (z : p.Holds S Y) (pos : 0 < μ) (l : η ≤ ε) (l' : η ≤ ε * μ) :
    letI q := z.divide pos; Rigid k q.sites q.part q.value q.mass ε Z G H := by
  obtain ⟨T, N, A, W, K, K', R, a, b, c, span, null⟩ := rigid_off h o z.1
  have := p.mass_pos; have := o.pos; have : 0 ≤ H.size := rk_nonneg _
  refine ⟨T, N, A, W, K, K', R, a, b, c, span.trans (by gcongr), (excess_mono₃ le_rfl (sup_le_sup_right le_sup_left _)).trans (null.trans ?_)⟩
  rw [Pt.Holds.divide_mass, ← mul_assoc ε]; gcongr

theorem rigid_mul (h : Rigid k p.sites p.part p.value p.mass ε Z G H) (z : Z.Over k F) (g : p.Gen ε (sys N A * Z * sys H.source ⊥)) (c : S.Countable) (d)
    (n : On S N) (a : On S A) (x) : letI q := p.mul c d n a x; Rigid k q.sites q.part q.value q.mass (3 * ε) Z G H := by
  obtain ⟨T, D, E, W, K, K', R, e, o, m, span, null⟩ := rigid_off h z c
  refine ⟨T, D, E, W, K, K', R, e, o, m, by linarith [mul_nonneg g.nonneg (mul_nonneg z.pos.le (show 0 ≤ H.size from rk_nonneg _))], ?_⟩
  obtain ⟨⟨rfl, rfl, rfl⟩, ⟨_, _, _, _, _, _, _⟩, -, kR, l⟩ := And.intro e (And.intro o m)
  obtain ⟨⟨kN, fA, _⟩, kD, fE, _⟩ := And.intro (Sys.over_sys.1 x) (Sys.over_sys.1 z)
  obtain ⟨U, u, _, _, _, _, _⟩ := Site.exists_large (p := fun U => On U D ∧ On U E ∧ On U W ∧ On U K' ∧ On U R) (by simp [eventually_on])
  obtain ⟨b, t, _⟩ := p.exists_basis (R := p.sites ∪ U \ S) kN fA (p.countable.union (u.mono Set.sdiff_subset))
  rw [sys_source_bot, Cut.sys_mul (by apart), Cut.sys_mul (by apart), sup_bot_eq] at g
  have lb := t.le
  have one := g.spans (k.inf kN kR) (k.inf t.mem kR) (by order) (by order) ((inf_le_inf_right _ t.span).trans (by rw [Indep.sup_inf (by apart) (by apart)]; order))
  rw [Cut.excess_inf_of_indep (M := W) (by apart) (by apart), Cut.excess_inf_sup_of_indep (M := D) (by apart)] at one
  have two : exc (p.part ⊓ (b ⊓ R)) (p.value (N ⊓ D) (A ⊔ E) ⊔ K') ≤ rk b * exc (p.part ⊓ R) (p.value D E ⊔ K') :=
    excess_tensor_le (by apart) (by apart) (by order) <| by
      rw [Indep.sup_inf (by apart) (by apart), inf_comm N, sup_comm A]; exact sup_le_sup (p.value_le kD fE kN fA lb) inf_le_left
  have := rk_nonneg b
  grw [null, t.rk] at two
  have v := p.value_mono (N := N ⊓ D ⊓ W) g.source g.kernel (k.inf kN kD) g.kernel (by apart) (by apart) inf_le_left inf_le_right
  simp only [Pt.mul_part, Pt.mul_value, Pt.mul_mass, Sys.rank_sys, Sys.size_sys, inf_assoc p.part] at two ⊢
  linarith [excess_le_excess_sup_add₂ (p.part ⊓ (N ⊓ R)) (p.part ⊓ (b ⊓ R)) (p.value (N ⊓ D) (A ⊔ E) ⊔ K'),
    (excess_mono₃ le_rfl (sup_le_sup_right (le_sup_of_le_left (b := K') v) _)).trans one]

theorem exists_gives (p : Pt k F) : ∃ J, p.Gives J := by
  choose N A T t d n a e using fun X : Sys Ω => X.exists_off p.countable
  refine ⟨fun X => sys (p.part ⊓ N X) (p.value (N X) (A X)), fun M B m b o o' => ?_⟩
  obtain ⟨g, x, y⟩ := sys_eq_iff.1 (e (sys M B))
  specialize t (sys M B); specialize d (sys M B); specialize n (sys M B); specialize a (sys M B)
  dsimp only
  generalize N (sys M B) = N, A (sys M B) = A, T (sys M B) = T at *
  subst x y
  rw [on_perm] at o o'
  obtain ⟨h, fix, e⟩ := Site.exists_glue₂ (T := T ∩ g ⁻¹' p.sitesᶜ) p.countable (t.mono Set.inter_subset_left) 1 g (by grind) (by simp; grind)
  exact sys_eq_iff.2 ⟨h, by simp [← p.value_perm (N := N) (A := A) (by simpa using m) (by simpa using b) fix, On.fixed p.on_part fix, On.congr (On.inter n o) e,
    On.congr (On.inter a o') e]⟩

end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {φ : Points 𝓕} {X : ∀ n, Sys (Ω n)} {N A : ∀ n, (Ω n).Sub Unit} {Λ : ℝ}

theorem cost_tendsto_tiltedHeight_jets (g : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, (φ.pt n).Gen ε (X n)) (t : ∀ n, (φ.pt n).Tight) (e : ∀ n, sys (N n) (A n) = X n)
    (o : ∀ n, On (φ.pt n).sitesᶜ (N n) ∧ On (φ.pt n).sitesᶜ (A n)) : 𝓕.Over (φ.jets X) ∧ ∀ i {Λ}, 0 ≤ Λ → Tendsto (fun n =>
      cost ((𝓕.term n).height i) (Λ * 𝓕.unit n) ((φ.pt n).value (N n) (A n)) / ((φ.pt n).mass * exc (N n) (A n)) / 𝓕.unit n) 𝓕.𝒰 (𝓝 (𝓕.tilt (φ.jets X) i Λ)) := by
  obtain rfl := funext e
  have r : Tendsto (fun n => exc ((φ.pt n).part ⊓ N n) ((φ.pt n).value (N n) (A n)) / ((φ.pt n).mass * exc (N n) (A n))) 𝓕.𝒰 (𝓝 1) := by
    refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => (g ε e).mono fun n g => ?_
    have p := mul_pos (φ.pt n).mass_pos g.pos
    rw [Metric.mem_closedBall, Real.dist_eq, div_sub_one p.ne', abs_div, abs_of_pos p, div_le_iff₀ p]
    exact g.2 rfl (o n).1 (o n).2 (o n).1 g.source le_rfl
  have j {n} (g : (φ.pt n).Gen 1 (sys (N n) (A n))) : φ.jets (fun n => sys (N n) (A n)) n = _ := φ.gives n g.source g.kernel (o n).1 (o n).2
  have x : 𝓕.Over (φ.jets fun n => sys (N n) (A n)) := by
    filter_upwards [g 1 one_pos, r.eventually_ne one_ne_zero] with n g h
    exact j g ▸ Sys.over_sys.2 ⟨Class.inf _ (φ.pt n).part_mem g.source, (φ.pt n).value_mem g.source g.kernel, (exc_nonneg ..).lt_of_ne' (left_ne_zero_of_mul h)⟩
  refine ⟨x, fun i Λ l => (one_mul (𝓕.tilt _ i Λ) ▸ r.mul (x.tendsto_tilt i l)).congr' ((g 1 one_pos).mono fun n g => ?_)⟩
  simp only [j g, eq_excess_mul_tilt_for_cost _ (𝓕.mul_unit_nonneg_for_price l n) (Class.inf _ (φ.pt n).part_mem g.source) ((φ.pt n).value_mem g.source g.kernel) (t n g.source _)]
  ring

end RankTwoForms.Diagonals
