import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Projection
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Translates.Classes

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Family Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}

variable (v) in
def shift (u : ℕ → G) (X : ℕ → Sys Ω) (n : ℕ) : Sys Ω := (X n).map (v.act (u n)).toPPoint

omit [IsRich Ω] in
theorem shift_apply (u X n) : v.shift u X n = v.shifted (u n) (X n) := rfl

variable [v.Pointed] {𝓕 : Family v.variety} {X Y : ℕ → Sys Ω} {Z : Sys Ω} {c ε : ℝ} {D : v.variety.Cl} {K : Set G} {u : ℕ → G}

theorem rational_shift (x : 𝓕.Rational X) (k : IsCompact K) (m : ∀ n, u n ∈ K) : 𝓕.Rational (v.shift u X) := by
  refine ⟨x.over.mono fun n o => over_shifted o _, fun ε e => ?_⟩
  obtain ⟨δ, d, C, h⟩ := v.narrow_shifted k e
  obtain ⟨B, b⟩ := x.narrow δ d
  refine ⟨C * max B 1, ?_⟩
  filter_upwards [b, eventually_gt_atTop 0] with j b p
  filter_upwards [b, x.over] with n b o
  have := 𝓕.unit_pos n
  rw [shift_apply, ← shifted_pow (v := v) o, mul_assoc C, mul_assoc C]
  exact h _ (m n) _ _ (by positivity) (b.mono (by gcongr; simp) le_rfl)

theorem hullAt_of_shifted (x : 𝓕.Over X) (h : ∀ᶠ n in 𝓕.𝒰, v.shifted (u n) (X n) = Y n) (η Λ) : 𝓕.hullAt Y η Λ = 𝓕.hullAt X η Λ :=
  congrArg Filter.lim <| map_congr <| (h.and x).mono fun n ⟨h, o⟩ => by
    simpa only [h] using! limsup_shifted (v := v) o (u n) (η * 𝓕.unit n) (· * 𝓕.unit n ^ 2 * Λ) (· * 𝓕.unit n ^ 2)

theorem vol_of_shifted (x : 𝓕.Over X) (h : ∀ᶠ n in 𝓕.𝒰, v.shifted (u n) (X n) = Y n) : 𝓕.vol Y = 𝓕.vol X := by
  have (j : ℕ) := hullAt_of_shifted (u := u) (X := X ^ j) (Y := Y ^ j) (x.mono fun _ o => o.pow j)
    ((h.and x).mono fun n ⟨h, o⟩ => (shifted_pow o _ j).trans congr($h ^ j))
  simp only [Family.vol, this]

theorem inter_of_shifted {X' : ℕ → Sys Ω} (x : 𝓕.Over X) (y : 𝓕.Over Y) (h : ∀ᶠ n in 𝓕.𝒰, v.shifted (u n) (X n) = X' n) :
    𝓕.inter X' (v.shift u Y) = 𝓕.inter X Y := by
  have p (j : ℕ) : ∀ᶠ n in 𝓕.𝒰, v.shifted (u n) (X n ^ j) = X' n ^ j := (h.and x).mono fun n ⟨h, o⟩ => (shifted_pow o _ j).trans congr($h ^ j)
  have a (j : ℕ) : 𝓕.vol (X' ^ j) = 𝓕.vol (X ^ j) := vol_of_shifted (x.mono fun _ o => o.pow j) (p j)
  have b (j : ℕ) : 𝓕.vol (X' ^ j * v.shift u Y) = 𝓕.vol (X ^ j * Y) := vol_of_shifted (u := u) ((x.and y).mono fun _ o => (o.1.pow j).mul o.2)
    (((p j).and (x.and y)).mono fun n ⟨h, a, b⟩ => (shifted_mul (a.pow j) _ b).trans congr($h * _))
  simp only [inter, a, b]

theorem inter_shift (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (u) : 𝓕.inter (v.shift u X) (v.shift u Y) = 𝓕.inter X Y :=
  inter_of_shifted x.over y.over (.of_forall fun _ => rfl)

theorem inter_shift_right (y : 𝓕.Rational Y) (x : 𝓕.Rational X) (u) : 𝓕.inter Y (v.shift u X) = 𝓕.inter (v.shift u⁻¹ Y) X :=
  inter_of_shifted (y.over.mono fun _ o => over_shifted o _) x.over (y.over.mono fun _ o => shifted_inv o _)

theorem shift_line (z : v.variety.Finite Z) (u n) : v.shift u (𝓕.line Z) n = 𝓕.line (v.shifted (u n) Z) n := shifted_pow z.over ..

theorem proj_shift (x : 𝓕.Rational X) (g : G) : 𝓕.proj (v.shift (fun _ => g) X) = (Map.act v g).towerHom.cl (𝓕.proj X) :=
  proj_eq (rational_shift x (isCompact_singleton (x := g)) fun _ => rfl) fun Z z => by
    have f := finite_shifted z g⁻¹
    rw [inter_shift_right (𝓕.rational_line z) x, funext (shift_line z _)]
    refine (cls_dot_proj x f).symm.trans ?_
    rw [← v.dot_shiftCl g, ← cls_shifted f, shifted_inv (v := v) z.over]; rfl

theorem eventually_inter_shift_le (z : v.variety.Finite Z) (k : IsCompact K) (m : ∀ n, u n ∈ K) (e : 0 < ε) :
    ∀ᶠ n in 𝓕.𝒰, 𝓕.inter (𝓕.line Z) (v.shift u (𝓕.line Z)) ≤ v.variety.cls Z ⬝ v.shiftCl (u n) (v.variety.cls Z) + ε := by
  have r := 𝓕.rational_line z
  have s := rational_shift r k m
  obtain ⟨C, le⟩ := v.exists_norm_shiftCl_le
  have lim := tendsto_nat_ceil_div_atTop.comp 𝓕.large
  have f (n) := z.mul (finite_shifted z (u n))
  have eq (n) : (𝓕.line Z * v.shift u (𝓕.line Z)) n = (Z * v.shifted (u n) Z) ^ ⌈𝓕.unit n⌉₊ := by
    rw [Pi.mul_apply, shift_line z, mul_pow]; rfl
  have cl (n) := Variety.cls_pow (f n) ⌈𝓕.unit n⌉₊
  simp only [← eq, Variety.cls_mul z (finite_shifted z _), cls_shifted z] at cl
  have h := vol_le_cls (B := (‖v.variety.cls Z‖ + C * ‖v.variety.cls Z‖) * 2) (r.mul s) ((lim.eventually_le_const one_lt_two).mono fun n l =>
    ⟨eq n ▸ (f n).pow _, by
      have b := (norm_add_le _ _).trans (add_le_add (le_refl ‖v.variety.cls Z‖) (le (u n) (v.variety.cls Z)))
      rw [cl, norm_smul, Real.norm_natCast, mul_comm, mul_assoc]
      exact mul_le_mul b ((div_le_iff₀ (𝓕.unit_pos n)).1 l) (by positivity) ((norm_nonneg _).trans b)⟩) e
  have w := vol_mul r s
  rw [← inter_self s, inter_shift r r, inter_self r, (𝓕.pure_line z).2] at w
  generalize 𝓕.vol _ = t at h w
  filter_upwards [h, ((tendsto_const_nhds (x := t - ε)).div (lim.pow 2) (by simp)).eventually_const_le (u := t - 2 * ε) (by linarith)] with n h l
  have p := 𝓕.unit_pos n
  have q : (0 : ℝ) < ⌈𝓕.unit n⌉₊ := p.trans_le (Nat.le_ceil _)
  simp only [Pi.div_apply, Function.comp_apply, div_pow, div_div_eq_mul_div] at l
  rw [cl, smul_dot, dot_smul, ← mul_assoc, ← sq, ← div_le_iff₀' (by positivity)] at h
  simp only [add_dot, dot_add, dot_shiftCl, dot_comm _ (v.variety.cls Z)] at h
  linarith

variable (𝓕) in
theorem exists_adjoint_shift (k : IsCompact K) (m : ∀ n, u n ∈ K) : ∃ T : v.variety.Cl →L[ℝ] 𝓕.SequenceClass, (∀ a b, T a ⬝ T b = a ⬝ b) ∧ T v.H = 𝓕.fixed v.H ∧
    (∀ X, 𝓕.Rational X → ∀ a, a ⬝ 𝓕.proj (v.shift u X) = T a ⬝ 𝓕.cls X) ∧
      ∀ ξ, Variety.Nef ξ → ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, 𝓕.fixed ξ ⬝ T ξ ≤ ξ ⬝ v.shiftCl (u n)⁻¹ ξ + ε := by
  have m' (n) : u⁻¹ n ∈ K⁻¹ := Set.inv_mem_inv.2 (m n)
  have l {Z} := 𝓕.rational_line (Y := Z)
  have r {Z} (z : v.variety.Finite Z) := rational_shift (l z) k.inv m'
  obtain ⟨T, dot, cl⟩ := v.variety.exists_isometry (fun Z => 𝓕.cls (v.shift u⁻¹ (𝓕.line Z))) fun _ _ x y => by
    rw [dot_cls (r x) (r y), inter_shift (l x) (l y), 𝓕.inter_line x y]
  have eq {Z} (z : v.variety.Finite Z) : 𝓕.fixed (v.variety.cls Z) ⬝ T (v.variety.cls Z) = 𝓕.inter (𝓕.line Z) (v.shift u⁻¹ (𝓕.line Z)) := by
    rw [cl _ z, 𝓕.fixed_cls z, dot_cls (l z) (r z)]
  have le (ξ) (n : Variety.Nef ξ) : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, 𝓕.fixed ξ ⬝ T ξ ≤ ξ ⬝ v.shiftCl (u⁻¹ n) ξ + ε := by
    refine n.induction (isClosed_shiftCl _ _ (by fun_prop) continuous_id) fun Z z t _ ε e => ?_
    obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (t ^ 2)
    filter_upwards [eventually_inter_shift_le (𝓕 := 𝓕) z k.inv m' d] with n h
    simp only [map_smul, dot_smul, smul_dot, eq z]
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg t)]
  refine ⟨T, dot, ?_, fun X x a => ?_, le⟩
  · have p : 0 ≤ 𝓕.fixed v.H ⬝ T v.H := Variety.Nef.induction (P := fun a => 0 ≤ 𝓕.fixed a ⬝ T a) (isClosed_le continuous_const (by fun_prop))
      (fun Z z t p => by have := inter_nonneg (l z) (r z); simp only [map_smul, dot_smul, smul_dot, eq z]; positivity) v.tower.nef_H
    have q : 𝓕.fixed v.H ⬝ T v.H ≤ 1 := le_of_forall_pos_le_add fun ε e => by simpa using le _ v.tower.nef_H ε e
    obtain ⟨C, c, h⟩ := exists_norm_le_of_unit (h := 𝓕.fixed v.H) (by simp)
    have h := h (T v.H - (𝓕.fixed v.H ⬝ T v.H) • 𝓕.fixed v.H)
    simp only [dot_sub, sub_dot, dot_smul, smul_dot, dot, dot_fixed, Stage.H_dot_H, dot_comm (T _) (𝓕.fixed _)] at h
    have s : 𝓕.fixed v.H ⬝ T v.H = 1 := by nlinarith [nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) c]
    simpa [s, sub_eq_zero] using h
  · refine DFunLike.congr_fun (Variety.ext_cls (f := form.flip (𝓕.proj _)) (g := (form.flip (𝓕.cls X)).comp T) fun Z z => ?_) a
    change v.variety.cls Z ⬝ _ = T _ ⬝ _
    rw [cls_dot_proj (rational_shift x k m) z, cl _ z, dot_cls (r z) x, inter_shift_right (l z) x]

theorem degree_shift (x : 𝓕.Rational X) (k : IsCompact K) (m : ∀ n, u n ∈ K) : v.H ⬝ 𝓕.proj (v.shift u X) = v.H ⬝ 𝓕.proj X := by
  obtain ⟨T, -, h, e, -⟩ := exists_adjoint_shift 𝓕 k m
  rw [e X x, h, dot_proj x]

theorem exists_dot_shift (x : 𝓕.Rational X) (plus : Variety.Nef (c • v.H + D)) (minus : Variety.Nef (c • v.H - D)) (e : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : G), ∀ u : ℕ → G, (∀ n, u n ∈ U) → |D ⬝ 𝓕.proj (v.shift u X) - D ⬝ 𝓕.proj X| ≤ ε := by
  obtain ⟨C, p, norm⟩ := exists_norm_le_of_unit (h := 𝓕.fixed v.H) (by simp)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (pow_pos e 2) (4 * C * ‖𝓕.cls X‖ ^ 2)
  have near := eventually_dot_shiftCl_le (c := 2 * c) plus (by convert minus using 1; module) d
  refine ⟨_, inter_mem S.nhd_mem ((continuous_inv.tendsto' 1 1 inv_one).eventually near), fun u m => ?_⟩
  obtain ⟨T, dot, h, eq, le⟩ := exists_adjoint_shift 𝓕 S.compact_nhd fun n => (m n).1
  obtain ⟨n, le⟩ := (le _ plus δ d).exists
  have b : ‖T D - 𝓕.fixed D‖ ^ 2 ≤ C * (4 * δ) := by
    have near : _ ≤ _ := (m n).2.out
    rw [show T D - 𝓕.fixed D = T (c • v.H + D) - 𝓕.fixed (c • v.H + D) by simp [h]]
    generalize c • v.H + D = ξ at near le
    refine (norm _).trans (mul_le_mul_of_nonneg_left ?_ p.le)
    rw [dot_sub, dot_fixed, ← h, dot]
    simp only [dot_sub, sub_dot, dot, dot_fixed, dot_comm (T _) (𝓕.fixed _)]; linarith
  rw [eq X x, dot_proj x, ← sub_dot]
  refine (abs_dot_le ..).trans (le_of_sq_le_sq ?_ e.le)
  grw [mul_pow, b]; linarith

end SteinbergRankThree.Surface.Var
