import Gln.Reciprocity.FontaineMazur.JetTransfer.Line.Sections
import Gln.Reciprocity.FontaineMazur.GrowingRank.Defs
import Gln.Reciprocity.FontaineMazur.Model.Points.Main
import Gln.Reciprocity.FontaineMazur.Ground.Product.Subspaces

open Finset Filter Topology MetricLattice CompleteMetricLattice ValuedModule RankModule ParabolicBundle
open RealFiltration (indicator lovasz)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

namespace LineFamily

open NumberField CatZeroCone EuclideanCone EuclideanCone.Ultralimit

local notation "𝒰" => (hyperfilter ℕ : Filter ℕ)

theorem tendsto_of_approx {f : ℕ → ℝ} {a : ℝ} (ω : ℝ → ℝ) (cont : Continuous ω) (zero : ω 0 = 0)
    (h : ∀ ε > 0, ∃ g b, Tendsto g 𝒰 (𝓝 b) ∧ |a - b| ≤ ω ε ∧ ∀ᶠ k in 𝒰, |f k - g k| ≤ ω ε) : Tendsto f 𝒰 (𝓝 a) := by
  refine Metric.tendsto_nhds.2 fun η pos => ?_
  have third : 0 < η / 3 := by positivity
  obtain ⟨ε, hε, small⟩ := ((cont.tendsto' _ _ zero).eventually_lt_const third).exists_gt
  obtain ⟨g, b, lim, near, h⟩ := h ε hε
  filter_upwards [h, Metric.tendsto_nhds.1 lim _ third] with k h1 h2
  rw [Real.dist_eq] at h2 ⊢
  grind

section

variable {L : ℕ → Type*} [∀ k, CompleteMetricLattice (L k)] {L' : Type*} [CompleteMetricLattice L']
  (r : ℕ → ℝ) (Lim : (∀ k, L k) → L' → Prop)

structure IsLimit : Prop where
  pos : ∀ k, 0 < r k
  top : Lim (fun _ => ⊤) ⊤
  sup : ∀ {S S' T T'}, Lim S S' → Lim T T' → Lim (fun k => S k ⊔ T k) (S' ⊔ T')
  inf : ∀ {S S' T T'}, Lim S S' → Lim T T' → Lim (fun k => S k ⊓ T k) (S' ⊓ T')
  tendsto_val : ∀ {S S'}, Lim S S' → Tendsto (fun k => val (S k) / r k) 𝒰 (𝓝 (val S'))

def Near (S : ∀ k, L k) (S' : L') : Prop :=
  ∀ ε > 0, ∃ T T', Lim T T' ∧ dist S' T' ≤ ε ∧ ∀ᶠ k in 𝒰, dist (S k) (T k) / r k ≤ ε

variable {r Lim} {S T : ∀ k, L k} {S' T' : L'}

theorem Near.of (h : Lim S S') : Near r Lim S S' := fun _ pos => ⟨S, S', h, by simp [pos.le]⟩

theorem IsLimit.near (h : IsLimit r Lim) : IsLimit r (Near r Lim) := by
  refine ⟨h.pos, .of h.top, fun hS hT ε pos => ?sup, fun hS hT ε pos => ?inf, fun hS => ?val⟩
  case val =>
    refine tendsto_of_approx id continuous_id rfl fun ε pos => ?_
    obtain ⟨T, T', lim, near, le⟩ := hS ε pos
    refine ⟨_, _, h.tendsto_val lim, (abs_val_sub_val_le ..).trans near, le.mono fun k le => le.trans' ?_⟩
    rw [← sub_div, abs_div, abs_of_pos (h.pos k)]
    exact div_le_div_of_nonneg_right (abs_val_sub_val_le ..) (h.pos k).le
  all_goals
    obtain ⟨A, A', hA, a', a⟩ := hS _ (half_pos pos)
    obtain ⟨B, B', hB, b', b⟩ := hT _ (half_pos pos)
  · exact ⟨_, _, h.sup hA hB, (dist_sup_sup_le_add ..).trans (by linarith), (a.and b).mono fun k ⟨a, b⟩ =>
      (div_le_div_of_nonneg_right (dist_sup_sup_le_add ..) (h.pos k).le).trans (by rw [add_div]; linarith)⟩
  · exact ⟨_, _, h.inf hA hB, (dist_inf_inf_le_add ..).trans (by linarith), (a.and b).mono fun k ⟨a, b⟩ =>
      (div_le_div_of_nonneg_right (dist_inf_inf_le_add ..) (h.pos k).le).trans (by rw [add_div]; linarith)⟩

theorem IsLimit.finset_inf (h : IsLimit r Lim) {ι : Type} (s : Finset ι) {S : ι → ∀ k, L k} {S' : ι → L'}
    (lim : ∀ i, Lim (S i) (S' i)) : Lim (fun k => s.inf (S · k)) (s.inf S') := by
  induction s using cons_induction with
  | empty => exact h.top
  | cons i s hi ih => simpa only [inf_cons] using h.inf (lim i) ih

theorem IsLimit.tendsto_relVal (h : IsLimit r Lim) (hS : Lim S S') (hT : Lim T T') :
    Tendsto (fun k => relVal (S k) (T k) / r k) 𝒰 (𝓝 (relVal S' T')) := by
  simpa only [relVal, sub_div] using (h.tendsto_val hS).sub (h.tendsto_val (h.inf hS hT))

theorem dist_step_le (x y : RealFiltration L') {a b σ : ℝ} (pos : 0 < σ) (mem : b ∈ Set.Icc (a - σ) (a + σ)) :
    dist (x.step b) (y.step a) ≤ val (y.step (a - σ - σ)) - val (y.step (a + σ + σ)) + 2 * (dist x y ^ 2 / σ ^ 2) := by
  have h1 := RealFiltration.relVal_mul_sq_le x y (a - σ - σ) pos.le
  have h2 := RealFiltration.relVal_mul_sq_le y x (a + σ) pos.le
  rw [← le_div_iff₀ (by positivity)] at h1 h2
  rw [sub_add_cancel] at h1
  rw [dist_comm] at h2
  have h3 := (relVal_mono (x.antitone_step mem.1) le_rfl).trans (relVal_triangle _ (y.step (a - σ - σ)) (y.step a))
  have h4 := (relVal_mono le_rfl (x.antitone_step mem.2)).trans (relVal_triangle (y.step a) (y.step (a + σ + σ)) _)
  rw [relVal_of_ge (y.antitone_step (a := a - σ - σ) (b := a) (by linarith))] at h3
  rw [relVal_of_ge (y.antitone_step (a := a) (b := a + σ + σ) (by linarith))] at h4
  rw [dist_eq_relVal_add_relVal]
  linarith

theorem abs_inner_sub_le {x : RealFiltration L'} {ε C : ℝ} (near : dist S' T' ≤ ε) (short : ‖x‖ ≤ C) :
    |⟪indicator S', x⟫ - ⟪indicator T', x⟫| ≤ √ε * C := by
  have le := (RealFiltration.dist_indicator_indicator S' T').trans_le (Real.sqrt_le_sqrt near)
  grw [← short, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨inner_le_inner_add_of_dist_le ((dist_comm ..).trans_le le) x, inner_le_inner_add_of_dist_le le x⟩

end

variable {F : Type} [Field F] [NumberField F] {X : AdelicModel F} {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ}
  {V : FieldDepths P F} {π : Model.ReceivesFamilies G.toBundle V X} {ξ : FiltrationUltralimit X.M} {z : ℕ → X.M.Filtration}
  {x : RealFiltration G.Sub}

variable (π) in
theorem isLimit_families : IsLimit 1 π.Lim := ⟨fun _ => one_pos, π.top, π.sup, π.inf, fun h => by simpa using π.tendsto_val h⟩

theorem Near.tendsto_val {S S'} (h : Near 1 π.Lim S S') : Tendsto (fun k => val (S k)) 𝒰 (𝓝 (val S')) := by
  simpa using (isLimit_families π).near.tendsto_val h

theorem near_step (h : π.Converges ξ x) (cont : Continuous x.step) (rep : Represents z ξ) {s : ℕ → ℝ} {a : ℝ}
    (lim : Tendsto s 𝒰 (𝓝 a)) : Near 1 π.Lim (fun k => (z k).step (s k)) (x.step a) := fun ε pos => by
  obtain ⟨σ, hσ, thin⟩ := ((Continuous.tendsto' (f := fun σ => val (x.step (a - σ - σ)) - val (x.step (a + σ + σ)))
    ((continuous_val.comp (cont.comp (by fun_prop))).sub (continuous_val.comp (cont.comp (by fun_prop))))
      0 0 (by simp)).eventually_lt_const pos).exists_gt
  have step (b) := Pairing.tendsto_step (continuous_snd.tendsto (ξ, x)) (cont.continuousAt (x := b))
  have dim (b) := (continuous_val.tendsto _).comp (step b)
  obtain ⟨_, ⟨t, R, y, Y, grid, rfl⟩, h1, h2⟩ := ((mem_closure_iff_frequently.1 h).and_eventually <|
    (Metric.tendsto_nhds.1 (step a) ε pos).and <| (((dim (a - σ - σ)).sub (dim (a + σ + σ))).add
      ((((tendsto_const_nhds (x := ξ).dist (continuous_fst.tendsto (ξ, x))).pow 2).div_const (σ ^ 2)).const_mul 2)).eventually_lt_const
      (u := ε) (by simpa using thin)).exists
  have steps := grid.step.smul t
  refine ⟨_, _, steps a, (dist_comm ..).trans_le h1.le, ?_⟩
  filter_upwards [lim (Icc_mem_nhds (sub_lt_self a hσ) (lt_add_of_pos_right a hσ)),
    (((π.tendsto_val (steps (a - σ - σ))).sub (π.tendsto_val (steps (a + σ + σ)))).add
      ((((rep.tendsto_dist (grid.represents.smul t)).pow 2).div_const (σ ^ 2)).const_mul 2)).eventually_le_const h2] with k mem le
  exact (div_one _).trans_le ((dist_step_le _ _ hσ mem).trans le)

theorem Near.tendsto_inner {S S'} (hS : Near 1 π.Lim S S') (h : π.Converges ξ x) (rep : Represents z ξ) :
    Tendsto (fun k => ⟪indicator (S k), z k⟫) 𝒰 (𝓝 ⟪indicator S', x⟫) := by
  obtain ⟨C, bound⟩ := rep.bounded
  refine tendsto_of_approx (√· * max C ‖x‖) (by fun_prop) (by simp) fun ε pos => ?_
  obtain ⟨T, T', lim, near, le⟩ := hS ε pos
  have grid : π.IsGrid 1 (indicator <| T ·) (indicator T') :=
    ⟨fun _ => hasIntegerJumps_indicator _, hasIntegerJumps_indicator _, fun a => by
      simp only [RealFiltration.step_indicator]
      split_ifs
      exacts [π.top, lim, π.bot]⟩
  have eq := (grid.converges 1).inner_eq h
  rw [one_smul, one_smul] at eq
  exact ⟨_, _, eq ▸ grid.represents.tendsto_inner rep, abs_inner_sub_le near (le_max_right ..),
    (le.and bound).mono fun k h => abs_inner_sub_le ((div_one _).ge.trans h.1) (le_max_of_le_left h.2)⟩

theorem mul_relVal_app_le (Q : ResiduePoint (𝓞 F)) {ι : Type} [Fintype ι] (S T : X.M.Sub ι) (n : ℕ) :
    n * relVal ((X.reductionAt Q).app S) ((X.reductionAt Q).app T) ≤
      relVal ((X.lattices Q.ideal).lattice S n) ((X.lattices Q.ideal).lattice T n) := by
  have hA := (X.lattices Q.ideal).isRay S
  have hB := (X.lattices Q.ideal).isRay T
  set A := (X.lattices Q.ideal).lattice S
  set B := (X.lattices Q.ideal).lattice T
  have one : relVal ((X.reductionAt Q).app S) ((X.reductionAt Q).app T) ≤ val (A 1 ⊔ B 1) - val (B 1) := by
    let U : (X.fibre Q).M.Sub ι := ⟨A 1 ⊔ B 1, le_sup_of_le_left (hA.mem_Icc 1).1, sup_le (hA.mem_Icc 1).2 (hB.mem_Icc 1).2⟩
    refine (relVal_mono (a' := U) (Subquotient.coe_le_coe.1 le_sup_left) le_rfl).trans
      ((relVal_of_ge (Subquotient.coe_le_coe.1 le_sup_right)).trans ((Subquotient.val_sub U _).trans ?_)).le
    rw [Nat.cast_one, div_one]
    rfl
  grw [one]
  induction n with
  | zero => simpa using relVal_nonneg ..
  | succ n ih =>
    have le : A 1 ⊔ B 1 ≤ PlaceModule.layer n 1 (A (n + 1) ⊔ B (n + 1)) := by
      rw [← hA.layer_eq (le_refl (n + 1)), ← hB.layer_eq (le_refl (n + 1))]
      exact (PlaceModule.isLax_layer n 1).monotone.le_map_sup ..
    replace le := val_mono le
    rw [PlaceModule.val_layer, sup_sup_distrib_right, hA.sup_ball le_rfl, hB.sup_ball le_rfl, sup_sup_distrib_right,
      hA.sup_ball n.le_succ, hB.sup_ball n.le_succ] at le
    rw [relVal_eq_val_sup_sub] at ih ⊢
    rw [hB.val_eq n] at ih
    rw [hB.val_eq (n + 1), Nat.cast_succ]
    linarith

theorem tendsto_two_pow : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) 𝒰 atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).mono_left Nat.hyperfilter_le_atTop

theorem tendsto_floor {a : ℝ} (h : 0 ≤ a) : Tendsto (fun k : ℕ => (⌊a * 2 ^ k⌋₊ / 2 ^ k : ℝ)) 𝒰 (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop h).comp tendsto_two_pow

variable {Φ : Formats G V} {e : ℝ → ℕ} {p : ∀ h, Format.Placement (Fin (e h + 1))} (β : Φ.Beside π p)

abbrev Tends := Near (fun k => (e (2 ^ k) + 1 : ℕ)) β.Lim

theorem isLimit_tends : IsLimit (fun k => (e (2 ^ k) + 1 : ℕ)) (Tends β) :=
  IsLimit.near ⟨fun _ => by positivity, by simpa [Sub.top_pow] using β.right π.top, β.sup, β.inf,
    fun h => by simpa using β.tendsto_val h⟩

theorem Near.right {S S'} (h : Near 1 π.Lim S S') : Tends β (fun k => (S k).pow _) (G.tensor.right S') := fun ε pos => by
  obtain ⟨T, T', lim, near, le⟩ := h ε pos
  refine ⟨_, _, β.right lim, by simpa using near, le.mono fun k le => le.trans' ?_⟩
  have key := relVal_map_le_mul (f := fun S : X.M.Sub Unit => S.pow (Fin (e (2 ^ k) + 1))) (C := (e (2 ^ k) + 1 : ℕ))
    (fun _ _ le => Sub.box_mono fun _ => le) fun _ _ _ => by simp [val_eq_dim, dim_pow, mul_sub]
  grw [div_le_iff₀' (by positivity), Pi.one_apply, div_one, dist_eq_relVal_add_relVal, dist_eq_relVal_add_relVal, key, key, mul_add]

theorem Tends.le_lengthMod (Q : ResiduePoint (𝓞 F)) {S S' T T'} (hS : Tends β S S') (hT : Tends β T T') {f : ℕ → ℝ} {a δ : ℝ}
    (hδ : 0 ≤ δ) (lim : Tendsto f 𝒰 (𝓝 a))
    (le : ∀ᶠ k in 𝒰, f k ≤ relVal ((X.reductionAt Q).app (S k)) ((X.reductionAt Q).app (T k)) / (e (2 ^ k) + 1 : ℕ)) :
    size (δ • V Q.ideal) * a ≤ lengthMod (δ • V Q.ideal) S' T' := by
  refine le_of_tendsto (x := 𝓝[>] 0) (f := fun ε => size (δ • V Q.ideal) * (a - 4 * ε))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
    (eventually_nhdsWithin_of_forall fun ε pos => ?_)
  obtain ⟨A, A', hA, a', ha⟩ := hS ε pos
  obtain ⟨B, B', hB, b', hb⟩ := hT ε pos
  have norm := Q.ideal.normalizedLogNorm_pos
  have h1 := le_of_tendsto_of_tendsto (((tendsto_floor hδ).mul_const Q.ideal.normalizedLogNorm).mul (lim.sub_const (2 * ε)))
    (β.tendsto_lengthMod Q.ideal hA hB hδ) <| by
    filter_upwards [le, ha, hb] with k le ha hb
    have near (U U' : X.M.Sub (Fin (e (2 ^ k) + 1))) : relVal ((X.reductionAt Q).app U) ((X.reductionAt Q).app U') ≤ dist U U' :=
      (relVal_map_le ((X.reductionAt Q).toMetricLatticeHom _).monotone' (MetricLatticeHom.val_map _) U U').trans
        (by simp [dist_eq_relVal_add_relVal, relVal_nonneg])
    grw [relVal_triangle _ ((X.reductionAt Q).app (A k)), near (S k), relVal_triangle _ ((X.reductionAt Q).app (B k)), near (B k),
      dist_comm (B k), add_div, add_div, ha, hb] at le
    grw [le, ← mul_relVal_app_le, Fintype.card_fin]
    exact le_of_eq (by field_simp; ring)
  have h2 := (abs_le.1 (abs_lengthMod_sub_le (smul_nonneg hδ (V.nonneg Q.ideal)) S' T' A' B')).1
  rw [size_smul, V.size_eq] at h2 ⊢
  linear_combination h1 + h2 + δ * Q.ideal.normalizedLogNorm * (a' + b')

end LineFamily

end FontaineMazurTheory.Transfer
