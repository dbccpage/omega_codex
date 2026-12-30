import Gln.GaussianModel.SteinbergForms.Leaf.Morse.RoundedExponents
import Gln.GaussianModel.SteinbergForms.Leaf.Morse.RowsOnCharts

namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Topology
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] (L : Setting K n Γ G)

theorem bump (three : 3 ≤ n) {u : Pt n → ℝ≥0} (hu : Vertical u) (one : 1 ≤ u) (hb : Bounded {z | 1 < u z}) {ρ : Fin 4 → Pt n → ℝ≥0} (hρ : ∀ k, Vertical (ρ k))
    {f : Fin 4 → Finset (Pt n → ℂ_[ℓ])} (near : ∀ k, ∀ g ∈ f k, Nearly {z | 1 < u z} (ρ k) g) (gen : ∀ k z, 1 < u z → ρ k z = (f k).sup (‖· z‖₊))
    (le : ∀ z, 1 < u z → ρ 3 z ≤ ρ 0 z)
    (thin : ∀ 𝒰 : Ultrafilter (Pt n), (∀ᶠ z in 𝒰, 1 < u z ∧ ρ 3 z < ρ 0 z) → ∀ t : Fin (2 * n - 3) → Pt n → ℂ_[ℓ],
      (∀ i, ∃ k ≠ 3, ∃ g ∈ f k, ∃ h ∈ f k, (∀ᶠ z in 𝒰, ‖h z‖₊ = ρ k z) ∧ t i = g / h) → ¬Free (𝒰 : Filter _) t)
    {J : Type} [Fintype J] {τ : J → Pt n → ℝ≥0} (hτ : ∀ j, Vertical (τ j)) (R : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (a : Fin 4 → ℝ) (e : J → ℝ) (w : Pt n → ℝ≥0), (∀ k, a k ∈ Set.Icc 0 R) → (∀ j, |e j| ≤ δ) →
      ∀ c > 0, (∀ z, 1 < u z → w z = c * ρ 0 z ^ a 0 * ρ 1 z ^ a 1 * ρ 2 z ^ a 2 * (ρ 0 z / ρ 3 z) ^ a 3 * ∏ j, τ j z ^ e j) →
      (∃ b : J → ℝ, w = fun z => ∏ j, τ j z ^ b j) → ∀ φ : L.Fun, φ.LocallyNear .univ w → ∃ (x : Bop K) (r : L.Fun), Shrinks x (ε * δ) ∧
        r.IsBoundedByPow .univ .univ ({z | 1 < u z}.indicator w) ∧ (op x • φ - r).LocallyNear .univ fun z => w z / u z ^ δ := by
  obtain ⟨s₀, d, hd, T, hT, bdd, strict⟩ := hb.exists_strict
  have inside (z) (m : 1 < u z) : 1 ≤ ‖d z‖₊ ∧ ∀ g ∈ T, ‖g z‖₊ ≤ ‖d z‖₊ := ⟨(strict z m).1.le, fun g i => ((strict z m).2 g i).le⟩
  obtain ⟨Y, aff, sub, W, h⟩ := Morse.Bump.exists_real ⟨by omega, hu, one, hρ, near, gen, le, thin⟩ hτ bdd inside R
  have fixes := eventually_all.2 fun j => Morse.fixesOn (hτ j) aff
  obtain ⟨s, lev, fτ, fu, fY, fπ, C, h⟩ := (L.eventually_level.and <| fixes.and <| (Morse.fixesOn hu aff).and <| aff.fixes.and <|
    (eventually_all.2 fun π : Morse.Chart W => (π.affinoid aff).fixes).and h).exists
  filter_upwards [Ioc_mem_nhdsGT one_pos, nhdsWithin_le_nhds (((continuous_const_mul C).tendsto' 0 0 (mul_zero C)).eventually_le_const (half_pos p))]
    with δ hδ (small : C * δ ≤ _) a e w ha he c hc loc ⟨b, glob⟩ φ hφ
  have fw {s} (h : ∀ j, Morse.FixesOn Y s (τ j)) : Morse.FixesOn Y s w := fun _ _ _ c i j => by simp only [glob, h _ c i j]
  have bound (b : J → ℝ) : Above Y fun z => ∏ j, τ j z ^ b j := Finset.prod_fn _ (fun j z => τ j z ^ b j) ▸
    Finset.prod_induction _ _ (fun _ _ => .mul) (.const one_pos) fun j _ => by
      obtain ⟨⟨c, p, l⟩, C, o, k⟩ := And.intro ((hτ j).above aff.bounded) ((hτ j).exists_le aff.bounded)
      obtain s | s := le_total 0 (b j)
      exacts [⟨_, NNReal.rpow_pos p, fun z m => NNReal.rpow_le_rpow (l z m) s⟩,
        ⟨_, NNReal.rpow_pos o, fun z m => NNReal.rpow_le_rpow_of_nonpos (p.trans_le (l z m)) (k z m) s⟩]
  have above : Above Y w := glob ▸ bound b
  obtain ⟨D, hD⟩ : ∃ D, ∀ z ∈ Y, w z ≤ D := let ⟨c, p, l⟩ := bound (-b)
    ⟨c⁻¹, fun z m => le_inv_of_le_inv₀ p (by simpa [glob, NNReal.rpow_neg] using l z m)⟩
  obtain ⟨y, q, hy, hq, norm⟩ : ∃ (y : Bop K) (q : ℝ≥0), Shrinks y (ε * δ / 14) ∧ 1 < q ∧ ‖y‖₊ = q⁻¹ := by
    have o : 0 < ε * δ / 14 := by have := hδ.1; positivity
    exact ⟨_, _, .power o.le, NNReal.one_lt_rpow SteinbergRankThree.Half.one_lt_ell o, NNReal.eq ((Bop.norm_power (K := K) _).trans (by simp [Real.rpow_neg]))⟩
  have qpos := hq.pos
  specialize h δ hδ a e b w ha he c hc loc glob q hq
  have charts (π : Morse.Chart W) : (op y • op y • op y • op y • op y • op y • φ).Near π.set (w · / q / q) :=
    ((((((Morse.near_chart hφ aff (fixes.mono fun _ => fw) above hD hq (h.mono fun _ ⟨d, _, _, h⟩ => ⟨d, fun z m => ⟨(h z m).1.le, (h z m).2.1⟩⟩) π).smul y).smul y).smul
      y).smul y).smul y).smul y |>.mono le_rfl fun z _ => le_of_eq (by rw [norm]; field_simp)
  have scale {w} (h : Above Y w) : Above Y (w · / q) := h.mul (.const (inv_pos.2 qpos))
  have mem := Morse.mem_iInf (fun π => Morse.mem_near (charts π) (fπ π) (fun _ _ _ c i j => by simp only [fw fτ c i.1 j.1])
    ((scale (scale above)).subset fun _ => And.left) hq lev) (fun _ => Morse.isWide_near (((Above.const qpos).mul (scale (scale above))).subset fun _ => And.left)) lev
  obtain ⟨x, hx, mem⟩ := exists_shrinks mem (ε := C * δ ^ 2)
    (M := fun i => (⨅ π : Morse.Chart W, Morse.near π.set s fun z => (q * (w z / u z ^ δ)) ^ σ.N i) ⊔ Morse.small Y s fun z => (q * w z) ^ σ.N i)
    (((Above.const qpos).mul above).imp fun _ => .imp_right fun l => .of_forall fun _ _ _ h => Submodule.mem_sup_right fun z m => (h z).trans (pow_le_pow_left' (l z m) _))
    ((σ.tendsto_N.eventually h).mono fun _ ⟨_, _, k, l⟩ => k _ _ _ (fun z m => by simpa only [mul_div_cancel₀ _ qpos.ne'] using (l z m).1) (iInf_le _)
      (sup_le_sup (iInf_mono fun _ _ => .imp fun _ => .imp_right fun h z m => (h z m).trans (l z m.1).2.2) fun _ h z m => (h z m).trans (l z m).2.1))
  have same {z} (o : ¬1 < u z) : w z / u z ^ δ = w z := by simp [(not_lt.1 o).antisymm (one z)]
  obtain ⟨r, hr, rest⟩ := Morse.exists_error (S := {z | 1 < u z}) mem fπ (fun _ y z c => propext
    ⟨fun m => m.out.trans_eq (fu c ((fY c).mp (sub (inside z m))) (sub (inside z m))), fun m => m.out.trans_eq (fu c (sub (inside y m)) ((fY c).mpr (sub (inside y m)))).symm⟩)
    (fun z m => sub (inside z m)) (fun z m => mul_le_mul' le_rfl (hD z m))
    (fun z => mul_le_mul' le_rfl (div_le_self zero_le (NNReal.one_le_rpow (one z) hδ.1.le))) fun z o => congrArg _ (same o)
  replace hr : (op y • r).IsBoundedByPow .univ .univ ({z | 1 < u z}.indicator w) :=
    (hr.smul y).mono (Set.subset_univ _) le_rfl fun z _ => by simp [norm, Set.indicator_const_mul, qpos.ne']
  have total := (((((((hy.mul hy).mul hy).mul hy).mul hy).mul hy).mul hx).mul hy).mono (δ := ε * δ) (by nlinarith [hδ.1])
  refine ⟨_, _, total, hr, fun Ω _ hΩ => ?_⟩
  classical
  obtain ⟨t, a, l⟩ := (hΩ.eventually.and (eventually_ge_atTop s₀)).exists
  let F := insert d (insert 1 T)
  have poly : ∀ g ∈ F, g ∈ s₀.polys n := by simpa [F, hd]
  refine cover_bind (t := F.image fun g => {z ∈ Ω | 1 ≤ ‖g z‖₊ ∧ ∀ h ∈ F, ‖h z‖₊ ≤ ‖g z‖₊}) (fun z m => ?_) (Finset.forall_mem_image.2 fun g i => ?_)
  · obtain ⟨g, i, l⟩ := F.exists_max_image (‖· z‖₊) (Finset.insert_nonempty ..)
    exact ⟨_, Finset.mem_image_of_mem _ i, m, by simpa using l 1 (by simp [F]), l⟩
  obtain rfl | i' := Finset.mem_insert.1 i
  · refine ⟨Finset.univ.image (Morse.Chart.set (W := W)), fun z m => ⟨_, by simp, Morse.Chart.mem_top (W := W) (sub ⟨m.2.2.1, fun h i => m.2.2.2 h (by simp [F, i])⟩)⟩,
      Finset.forall_mem_image.2 fun π _ => ⟨π.affinoid aff, ?_⟩⟩
    simpa only [op_mul, mul_smul, smul_sub, norm, inv_mul_cancel_left₀ qpos.ne'] using (rest π).smul y
  have out := (((hφ.integral total.norm_le).mono (Set.subset_univ {z | ¬1 < u z}) fun z o => (same o).ge).add
    (hr.neg.mono (Set.subset_univ _) (Set.subset_univ _) fun z (o : ¬1 < u z) => by simp [o]).near.locally)
  rw [← sub_eq_add_neg] at out
  refine (out _ (fun z m o => ?_) (a.cut (T := F) (Stage.polys_mono l (poly g i)) (fun g i => Stage.polys_mono l (poly g i)) F.finite_toSet).affinoid).imp
    fun _ => .imp_left Set.inter_subset_right.trans
  refine (m.2.2 d (Finset.mem_insert_self ..)).not_gt ?_
  obtain rfl | i := Finset.mem_insert.1 i'
  exacts [by simpa using (strict z o).1, (strict z o).2 g i]

end SteinbergForms.Leaf.Setting
