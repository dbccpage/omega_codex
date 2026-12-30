import Gln.GaussianModel.SteinbergForms.Deformation.Sections.RegularFunctionBasis
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.IsogenyDegree
import Gln.GaussianModel.SteinbergForms.Theta.Torus.PolarisationClasses

noncomputable section
namespace SteinbergForms.Deform.Sections
open Abelian Filter Topology
open Theta (classes eventually_posDef)
open Fintype (card)
open scoped ComplexOrder

variable {V ι α R : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [CommRing R] {p : ℕ} {A : Torus V ι} {Λ Λ' : Submodule ℤ V}
  {H K L L' : Matrix ι ι ℂ} {G G' : ℝ → Matrix ι ι ℂ} {κ : ℝ}

theorem tendsto_slope {g : ℝ → ℝ} {w : ℝ} (c : ℝ) (h : ∀ t > 0, |g t - w * t| ≤ c) : Tendsto (fun t => t⁻¹ * g t) atTop (𝓝 w) :=
  tendsto_sub_nhds_zero_iff.1 <| squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun t o => by
    rw [show t⁻¹ * g t - w = (g t - w * t) / t by field_simp, norm_div, Real.norm_of_nonneg o.le]
    exact div_le_div_of_nonneg_right (h t o) o.le) (tendsto_id.const_div_atTop c)

theorem mem_classes (h : A.Ample Λ H) : H ∈ classes A Λ := ⟨h.1.1, h.2⟩

variable (A Λ) in
structure Grows (G : ℝ → Matrix ι ι ℂ) (L : Matrix ι ι ℂ) : Prop where
  mem (t : ℝ) : G t ∈ classes A Λ
  tendsto : Tendsto (fun t => t⁻¹ • G t) atTop (𝓝 L)

namespace Grows

theorem const (h : H ∈ classes A Λ) : Grows A Λ (fun _ => H) 0 := ⟨fun _ => h, by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const H⟩

theorem add (a : Grows A Λ G L) (b : Grows A Λ G' L') : Grows A Λ (fun t => G t + G' t) (L + L') :=
  ⟨fun t => add_mem (a.1 t) (b.1 t), by simpa using a.2.add b.2⟩

theorem sum {I : Type} [Fintype I] {G : I → ℝ → _} {L : I → _} (h : ∀ i, Grows A Λ (G i) (L i)) : Grows A Λ (∑ i, G i ·) (∑ i, L i) :=
  ⟨fun t => sum_mem fun i _ => (h i).1 t, by simpa only [Finset.smul_sum] using tendsto_finsetSum _ fun i _ => (h i).2⟩

theorem zsmul (h : H ∈ classes A Λ) {g : ℝ → ℤ} (l : ∀ t > 0, |g t - κ * t| ≤ 1) : Grows A Λ (g · • H) (κ • H) :=
  ⟨fun _ => zsmul_mem h _, by simpa only [mul_smul, Int.cast_smul_eq_zsmul] using (tendsto_slope 1 l).smul_const H⟩

theorem floor (h : A.Ample Λ H) (o : 0 < κ) : Grows A Λ (fun t => (⌊κ * t⌋₊ + 1) • H) (κ • H) := by
  simp only [← natCast_zsmul]
  exact .zsmul (mem_classes h) fun t z => abs_le.2 (by push_cast; constructor <;> linarith [Nat.floor_le (mul_pos o z).le, Nat.lt_floor_add_one (κ * t)])

theorem scale (a : Grows A Λ G L) (o : 0 < κ) : Grows A Λ (fun t => G (κ * t)) (κ • L) :=
  ⟨fun _ => a.1 _, ((a.2.comp (tendsto_id.const_mul_atTop o)).const_smul κ).congr fun t => by simp [smul_smul, mul_left_comm κ, o.ne']⟩

theorem posDef (a : Grows A Λ G L) (h : L'.IsHermitian) {c : ℝ} (l : (c • L + L').PosDef) : ∀ᶠ t in atTop, (c • G t + t • L').PosDef := by
  filter_upwards [((a.2.const_smul c).add_const L').eventually (eventually_posDef l), eventually_gt_atTop 0] with t l o
  simpa [smul_comm t c, o.ne'] using (l ((((a.1 t).1.smul (.all _)).smul (.all _)).add h)).smul o

theorem ample (a : Grows A Λ G L) (l : L.PosDef) : ∀ᶠ t in atTop, A.Ample Λ (G t) :=
  (a.posDef (c := 1) Matrix.isHermitian_zero (by simpa)).mono fun t h => ⟨by simpa using h, (a.1 t).2⟩

theorem vol (a : Grows A Λ G L) : Tendsto (fun t => A.vol Λ (G t) / t ^ card ι) atTop (𝓝 (A.vol Λ L)) := by
  have : Continuous (A.vol Λ) := by unfold Torus.vol; fun_prop
  exact ((this.tendsto L).comp a.2).congr fun t => by simp [Torus.vol_smul, div_eq_inv_mul]

theorem under [Finite α] (a : Grows A Λ G L) (b : Grows A Λ G' L') (h : ∀ t, A.Ample Λ (G t)) (l : (L' - L).PosDef) (X : Scheme A Λ p R) (s : α → _) :
    ∀ᶠ t in atTop, Under 0 (sec X s (G t)) (sec X s (G' t)) :=
  (ample (G := fun t => G' t - G t) ⟨fun t => sub_mem (b.1 t) (a.1 t), by simpa only [smul_sub] using b.2.sub a.2⟩ l).mono fun t l =>
    under_of_below (X.below_of_sub (h t) l) s

end Grows

variable (A Λ) in
structure Ray where
  pol : Matrix ι ι ℂ
  posDef : pol.PosDef
  r : ℕ
  gen : Fin (r + 1) → Matrix ι ι ℂ
  ample_gen (i) : A.Ample Λ (gen i)
  weight : Fin (r + 1) → ℝ
  pos (i) : 0 < weight i
  sum_eq : ∑ i, weight i • gen i = pol

theorem exists_ray {C : AddSubgroup (Matrix ι ι ℂ)} (h : C ≤ classes A Λ) (m : L ∈ Submodule.span ℝ (C : Set (Matrix ι ι ℂ))) (l : L.PosDef) :
    ∃ ρ : Ray A Λ, ρ.pol = L ∧ ∀ i, ρ.gen i ∈ C := by
  obtain ⟨r, w, g, e⟩ := Submodule.mem_span_set'.1 m
  have b (x : ℝ) : x - (⌈x⌉ - 1 : ℤ) ∈ Set.Ioc 0 1 := by push_cast; constructor <;> linarith [Int.le_ceil x, Int.ceil_lt_add_one x]
  have a := Grows.sum fun i => Grows.zsmul (h (g i).2) (g := fun t => ⌈w i * t⌉ - 1) (κ := w i) fun t _ => by
    rw [abs_sub_comm, abs_of_pos (b _).1]; exact (b _).2
  let u : Fin (r + 1) → C := Fin.cons 0 fun i => (r + 1) • g i
  obtain ⟨t, k, o⟩ := ((eventually_all.2 fun i => (a.add (.const (h (u i).2))).ample (by rwa [add_zero, e])).and (eventually_gt_atTop 0)).exists
  obtain ⟨f, q⟩ : ∃ f : Fin r → ℝ, ∀ i, f i * (r + 1) = w i * t - (⌈w i * t⌉ - 1 : ℤ) := ⟨_, fun _ => div_mul_cancel₀ _ (by positivity)⟩
  refine ⟨⟨L, l, r, _, k, fun i => t⁻¹ * Fin.cons (α := fun _ => ℝ) (1 - ∑ i, f i) f i, fun i => mul_pos (inv_pos.2 o) ?_, ?_⟩, rfl,
    fun i => add_mem (sum_mem fun j _ => zsmul_mem (g j).2 _) (u i).2⟩
  · refine i.cases (sub_pos.2 (lt_of_mul_lt_mul_right (a := (r + 1 : ℝ)) ?_ (by positivity))) fun i => pos_of_mul_pos_left (q i ▸ (b _).1) (by positivity)
    rw [Finset.sum_mul]; exact (Finset.sum_le_sum fun i _ => (q i).trans_le (b _).2).trans_lt (by simp)
  simp only [mul_smul, ← Finset.smul_sum, inv_smul_eq_iff₀ o.ne']
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, Fin.sum_cons, sub_add_cancel, one_smul]
  rw [Fin.sum_univ_succ, ← e, Finset.smul_sum]
  simp only [u, Fin.cons_zero, Fin.cons_succ, ZeroMemClass.coe_zero, smul_zero, zero_add, ← Finset.sum_add_distrib, AddSubmonoidClass.coe_nsmul]
  exact Fintype.sum_congr _ _ fun i => by linear_combination (norm := module) q i • (g i).1

namespace Ray
variable (ρ : Ray A Λ) (ρ' : Ray A Λ')

def cls (t : ℝ) : Matrix ι ι ℂ := ∑ i, (⌊ρ.weight i * t⌋₊ + 1) • ρ.gen i

theorem ample_sum {k : _ → ℕ} (h : ∀ i, 0 < k i) : A.Ample Λ (∑ i, k i • ρ.gen i) :=
  Finset.sum_induction_nonempty _ _ (fun _ _ => .add) Finset.univ_nonempty fun i _ => (ρ.ample_gen i).nsmul (h i)

theorem ample (t) : A.Ample Λ (ρ.cls t) := ρ.ample_sum (by simp)

theorem grows : Grows A Λ ρ.cls ρ.pol := ρ.sum_eq ▸ .sum fun i => .floor (ρ.ample_gen i) (ρ.pos i)

theorem posDef_sub {a b : ℝ} (h : a < b) : (b • ρ.pol - a • ρ.pol).PosDef := sub_smul b a ρ.pol ▸ ρ.posDef.smul (sub_pos.2 h)

theorem sandwich (h : 1 < κ) : ∀ᶠ t : ℝ in atTop, (ρ.cls (κ * t) - t • ρ.pol).PosDef ∧ (t • κ ^ 2 • ρ.pol - ρ.cls (κ * t)).PosDef := by
  have g := ρ.grows.scale (one_pos.trans h)
  filter_upwards [g.posDef (c := 1) ρ.posDef.1.neg (by simpa [sub_eq_add_neg] using ρ.posDef_sub h),
    g.posDef (c := -1) (ρ.posDef.1.smul (.all (κ ^ 2))) (by simpa [neg_add_eq_sub] using ρ.posDef_sub (lt_self_pow₀ h one_lt_two))] with t a b
  exact ⟨by simpa [sub_eq_add_neg] using a, by simpa [neg_add_eq_sub] using b⟩

theorem exists_generators (X : Scheme A Λ p R) : ∃ H, A.Ample Λ H ∧ ∀ᶠ t in atTop, ∀ P : Matrix ι ι ℂ → ℕ → Prop, P H 0 →
    (∀ K n i, A.Ample Λ K → X.Θ (K + ρ.gen i) = X.Θ K * X.Θ (ρ.gen i) → P K n → P (K + ρ.gen i) (n + 1)) →
    ∃ n : ℕ, n ≤ (∑ i, ρ.weight i) * t ∧ P (ρ.cls t) n := by
  obtain ⟨c, l⟩ := X.le_mul ρ.gen ρ.ample_gen
  refine ⟨_, ρ.ample_sum fun _ => c.succ_pos, ?_⟩
  filter_upwards [eventually_all.2 fun i => (tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (ρ.pos i))).eventually_ge_atTop c,
    eventually_gt_atTop 0] with t h o P a b
  have (k : Fin (ρ.r + 1) →₀ ℕ) : P (∑ i, (c + 1 + k i) • ρ.gen i) k.degree := by
    induction k using exponent_induction with
    | zero => exact a
    | step k j i =>
      have s := ρ.ample_sum (k := (c + 1 + k ·)) (by simp)
      convert b _ _ j s ((l (c + 1 + k ·) j (by omega)).antisymm (X.mul_le s (ρ.ample_gen j))) i using 1
      · simp only [Finsupp.add_apply, ← add_assoc, add_smul _ (Finsupp.single j 1 _), Finset.sum_add_distrib]; simp [Finsupp.single_apply]
      · simp
  let k := Finsupp.equivFunOnFinite.symm fun i => ⌊ρ.weight i * t⌋₊ - c
  refine ⟨k.degree, ?_, ?_⟩
  · rw [Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (Nat.le_floor_iff (mul_pos (ρ.pos i) o).le).1 (Nat.sub_le ..)
  convert this k
  exact Fintype.sum_congr _ _ fun i => by have : c ≤ ⌊ρ.weight i * t⌋₊ := h i; congr 1; simp [k]; omega

variable [Finite α] [A.HasCM] [Λ'.IsLattice ℚ]

def RayPullbackLe {k : Type} [CommRing k] {X : Scheme A Λ' p k} {Y : Scheme A Λ p k} (f : X.Hom Y) (κ : ℝ) : Prop :=
  ∀ t u v : ℝ, (t • ρ.pol - ρ.cls u).PosDef → 0 < t → (ρ'.cls v - (κ * t) • ρ'.pol).PosDef → ∀ d : X.State, d (f.sys (ρ.cls u)) ≤ d (X.Θ (ρ'.cls v))

variable {ρ ρ'} in
theorem RayPullbackLe.under {k : Type} [CommRing k] {X₀ : Scheme A Λ' p k} {Y₀ : Scheme A Λ p k} {f : X₀.Hom Y₀} (h : RayPullbackLe ρ ρ' f κ) (o : 0 < κ) {κ'} (l : κ < κ')
    {X : Scheme A Λ' p R} {Y : Scheme A Λ p R} {s s'} {π : R} {ψ : (α → MvPowerSeries ι R) →ₐ[R] α → MvPowerSeries ι R}
    (lift : ∀ K H, A.Ample Λ K → A.Ample Λ' H → Below (f.sys K) (X₀.Θ H) →
      ∃ G, A.Ample Λ' G ∧ ∀ n D : ℕ, Under (π ^ D) ((sec Y s K).map ψ.toLinearMap ^ n) (sec X s' H ^ n * sec X s' G ^ D)) :
    ∃ c > 0, ∀ᶠ t : ℝ in atTop, Under (π ^ (⌊c * t⌋₊ + 1)) ((sec Y s (ρ.cls t)).map ψ.toLinearMap) (sec X s' (ρ'.cls (κ' * t))) := by
  obtain ⟨K, H, a, k, g, z, n, b, x, y⟩ : ∃ (K H : _) (a : ℝ), A.Ample Λ K ∧ A.Ample Λ' H ∧ 0 < a ∧ (∀ n > 0, Y.Θ (n • K) = Y.Θ K ^ n) ∧
      Below (f.sys K) (X₀.Θ H) ∧ (a • K - ρ.pol).PosDef ∧ (κ' • ρ'.pol - a • H).PosDef := by
    obtain ⟨r, r1, rl⟩ := ((by fun_prop : ContinuousAt (fun r : ℝ => r ^ 5 * κ) 1).eventually_lt_const (u := κ') (by simpa)).exists_gt
    have r0 := one_pos.trans r1
    obtain ⟨t, ⟨x, y⟩, t0⟩ := (((ρ.sandwich r1).and ((tendsto_id.const_mul_atTop (mul_pos o (pow_pos r0 2))).eventually (ρ'.sandwich r1))).and
      (eventually_gt_atTop 0)).exists
    have st := h (t * r ^ 2) (r * t) (r * (κ * r ^ 2 * t)) (by rw [mul_smul]; exact x.2) (by positivity) (by convert y.1 using 3 <;> simp; ring)
    obtain ⟨m, n, m0⟩ := ((eventually_normal Y (ρ.ample (r * t))).and (eventually_gt_atTop 0)).exists
    obtain ⟨j, j0, jl⟩ := Real.exists_nat_pos_inv_lt (sub_pos.2 r1)
    obtain ⟨i, i0, b⟩ := f.exists_below ((ρ'.ample (r * (κ * r ^ 2 * t))).nsmul m0) ((ρ.ample (r * t)).nsmul m0) (fun d => by
      rw [d.Θ_nsmul (ρ'.ample _) m0]; exact ((d.push f).Θ_nsmul (ρ.ample _) m0).trans_le (by gcongr; exact st d)) X₀.regular_one j0
    rw [one_mul] at b
    refine ⟨_, _, (t * (i * j * m))⁻¹, ((ρ.ample _).nsmul m0).nsmul (by positivity), ((ρ'.ample _).nsmul m0).nsmul (by positivity), by positivity,
      fun e z => by rw [smul_smul, n _ (by positivity), n _ (by positivity), pow_mul'], b, ?_, ?_⟩
    · convert x.1.smul (inv_pos.2 t0) using 1; match_scalars <;> field_simp
    · convert (y.2.smul (a := (1 + (j : ℝ)⁻¹) / t) (by positivity)).add
        (ρ'.posDef_sub (a := (1 + (j : ℝ)⁻¹) * r ^ 4 * κ) (lt_of_le_of_lt (by rw [pow_succ' r 4]; gcongr; linarith) rl)) using 1
      simp only [id]; match_scalars <;> field_simp; ring
  obtain ⟨G, e, u⟩ := lift K H k g b
  obtain ⟨c, c0, q⟩ := ((by fun_prop : ContinuousAt (fun c : ℝ => κ' • ρ'.pol - a • H - c • G) 0).eventually (eventually_posDef (by simpa))).exists_gt
  refine ⟨c, c0, ?_⟩
  filter_upwards [ρ.grows.under (.floor k z) ρ.ample x Y s, ((Grows.floor g z).add (.floor e c0)).under (ρ'.grows.scale (o.trans l))
    (fun _ => ample_add_nsmul (g.nsmul (by simp)) e _) (by rw [← sub_sub]; exact q (y.1.sub (e.1.1.smul (.all _)))) X s'] with t v w
  refine (v.weaken.map ψ).trans (.trans ?_ w.weaken)
  rw [sec, n _ (by simp), Submodule.map_pow, Submodule.map_pow]
  refine (u _ _).trans (.of_le (le_trans (mul_le_mul_left ?_ _) (sec_mul_pow_le X s' (g.nsmul (by simp)) e _)))
  rw [← Submodule.map_pow]; exact Submodule.map_mono (X.pow_le g (by simp))

end Ray
end SteinbergForms.Deform.Sections
