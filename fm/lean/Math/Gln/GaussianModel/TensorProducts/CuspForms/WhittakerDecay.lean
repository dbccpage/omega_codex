import Gln.GaussianModel.TensorProducts.CuspForms.Whittaker
import Gln.GaussianModel.TensorProducts.CuspForms.Bounded
import Gln.GaussianModel.TensorProducts.CuspForms.MildlySmooth

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianTensorProducts.Cusp
open Grand Grand.𝔸 Grand.Limit Matrix Filter Topology
open Grand.Cusp.Bessel (diagGL coe_diagGL)
open scoped ContDiff FourierTransform

variable {n N : ℕ}

theorem oscillating_le_derivative_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℂ} (d : ContDiffAt ℝ ∞ f 0) {M : V} (le : ‖M‖ ≤ 1) {b : ℝ} {w : ℂ}
    (e : ∀ s : ℝ, f (s • M) = 𝐞 (s * b) * w) (k : ℕ) : |b| ^ k * ‖w‖ ≤ ‖iteratedFDeriv ℝ k f 0‖ := by
  obtain ⟨U, o, m, c⟩ := d.contDiffOn' (m := k) (mod_cast le_top) (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at c
  let L := ContinuousLinearMap.toSpanSingleton ℝ M
  have m' : L 0 ∈ U := by simpa
  have o' := o.preimage L.continuous
  have key := L.iteratedFDerivWithin_comp_right c o.uniqueDiffOn o'.uniqueDiffOn m' le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ o' m', iteratedFDerivWithin_of_isOpen _ o m', map_zero] at key
  have der (k) : iteratedDeriv k (f ∘ L) = fun s : ℝ => Complex.exp (s * (2 * Real.pi * b * .I)) * ((2 * Real.pi * b * .I) ^ k * w) := by
    induction k with
    | zero => ext s; simp only [iteratedDeriv_zero, Function.comp, L, ContinuousLinearMap.toSpanSingleton_apply, e, Real.fourierChar_apply]; push_cast; ring_nf
    | succ k h =>
      rw [iteratedDeriv_succ, h]
      exact funext fun s => ((((hasDerivAt_id' s).ofReal_comp.mul_const _).cexp).mul_const _).deriv.trans (by push_cast; ring)
  calc _ ≤ (2 * Real.pi * |b|) ^ k * ‖w‖ := by gcongr; nlinarith [Real.two_le_pi, abs_nonneg b]
    _ = ‖iteratedFDeriv ℝ k (f ∘ L) 0‖ := by simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv, der, abs_of_pos Real.pi_pos]
    _ ≤ _ := key ▸ (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans
      (mul_le_of_le_one_right (norm_nonneg _) (by simpa [L] using pow_le_one₀ (norm_nonneg _) le))

theorem _root_.GaussianTensorProducts.HasLevel.of_entries {W : GL (Fin n) 𝔸 → ℂ} (l : HasLevel N W) {t : GL (Fin n) 𝔸} (a : ∀ j k, ∃ z ∈ Zhat, (t.1 - 1) j k = (0, N * z))
    (b : ∀ j k, ∃ z ∈ Zhat, (t⁻¹.1 - 1) j k = (0, N * z)) (h) : W (t * h) = W h := by
  have re (i j : Fin n) : ((1 : Matrix _ _ 𝔸) i j).1 = (1 : Matrix _ _ ℝ) i j := apply_ite Prod.fst ..
  have fin (i j : Fin n) : ((1 : Matrix _ _ 𝔸) i j).2 = ((1 : Matrix _ _ Zhat) i j).1 := by simp only [one_apply]; split_ifs <;> rfl
  have int {t : GL (Fin n) 𝔸} (a : ∀ j k, ∃ z ∈ Zhat, (t.1 - 1) j k = (0, N * z)) (j k) : (finiteGL t).1 j k ∈ Zhat := by
    obtain ⟨z, m, e⟩ := a j k
    rw [show (finiteGL t).1 j k = (t.1 j k).2 from rfl, eq_add_of_sub_eq e, Prod.snd_add, fin]
    exact add_mem (mul_mem (natCast_mem ..) m) (Subtype.prop _)
  obtain ⟨k, e⟩ := (mem_integralGL (k := finiteGL t)).2 ⟨int a, by rw [← map_inv]; exact int b⟩
  rw [show t = Chain.join 1 k from ?_]
  · refine l k (fun i j => ?_) h
    obtain ⟨z, m, o⟩ := a i j
    have : (k.1 i j).1 = (t.1 i j).2 := (congrArg (fun g : GL (Fin n) 𝔸f => g.1 i j) e :)
    exact ⟨⟨z, m⟩, Subtype.ext (by simpa [this, fin] using congrArg Prod.snd o)⟩
  refine eq_of_realGL_eq_of_finiteGL_eq ?_ (by simp [Chain.join, e])
  rw [Chain.join, realGL_joinGL]
  ext i j
  obtain ⟨z, -, o⟩ := a i j
  rw [show (realGL t).1 i j = (t.1 i j).1 from rfl, eq_add_of_sub_eq o, Prod.fst_add, re]; simp

def root (i : Fin n) (x : 𝔸) : GL (Fin (n + 1)) 𝔸 := ⟨transvection i.castSucc i.succ x, transvection i.castSucc i.succ (-x),
  by simp [transvection_mul_transvection_same _ _ i.castSucc_lt_succ.ne], by simp [transvection_mul_transvection_same _ _ i.castSucc_lt_succ.ne]⟩

theorem root_apply (i : Fin n) (x j k) : (root i x).1 j k = (if j = k then 1 else 0) + if i.castSucc = j ∧ i.succ = k then x else 0 := rfl

theorem root_mem (i : Fin n) (x) : root i x ∈ unipotents _ 𝔸 := by
  have := i.castSucc_lt_succ
  refine ⟨fun j k (l : k < j) => ?_, fun j => ?_⟩ <;> rw [root_apply, ite_eq_right (c := _ ∧ _) (by omega)]
  exacts [by simp [l.ne'], by simp]

theorem superTrace_root (i : Fin n) (x) : superTrace (root i x).1 = x := by
  rw [superTrace, ← Fintype.sum_prod_type', Fintype.sum_eq_single (i.castSucc, i.succ)]
  · simp [root_apply, i.castSucc_lt_succ.ne]
  exact fun p ne => ite_eq_right_iff.2 fun e => by rw [root_apply, ite_eq_right (by omega), ite_eq_right (by grind), add_zero]

theorem conj_root (c : GL (Fin (n + 1)) 𝔸) (i x j k) : ((c * root i x * c⁻¹).1 - 1) j k = x * (c.1 j i.castSucc * c⁻¹.1 i.succ k) := by
  rw [Units.val_mul, Units.val_mul, show (root i x).1 = 1 + single i.castSucc i.succ x from rfl, mul_add, add_mul, mul_one, c.mul_inv, add_sub_cancel_left,
    mul_apply, Fintype.sum_eq_single i.succ, mul_single_apply_same]
  exacts [by ring, fun l ne => by rw [mul_single_apply_of_ne (hbj := ne), zero_mul]]

def ratio (a : Fin (n + 1) → 𝔸ˣ) (i : Fin n) : 𝔸 := a i.castSucc * (a i.succ)⁻¹.1

structure IsSmoothWhittaker (N : ℕ) (W : GL (Fin n) 𝔸 → ℂ) : Prop where
  ne : N ≠ 0
  twists : Twists W
  level : HasLevel N W
  smooth : IsSmooth W

theorem _root_.GaussianTensorProducts.IsVector.isWhit {α} {F : GL (Fin n) 𝔸 → ℂ} (v : IsVector N α F) : IsSmoothWhittaker N (whittakerFunction₂ F) :=
  ⟨v.level_ne, twists_whittaker_of_isCusp v.cusp, hasLevel_whittaker v.level, v.smooth.isSmooth_whittakerFunction⟩

variable {W : GL (Fin (n + 1)) 𝔸 → ℂ} {c : GL (Fin (n + 1)) 𝔸} {a : Fin (n + 1) → 𝔸ˣ}

theorem Twists.slide (t : Twists W) (c a i x) : W (c * root i x * c⁻¹ * (c * (diagGL a)⁻¹)) = psi (x * ratio a i) * W (c * (diagGL a)⁻¹) := by
  have : root i x = (diagGL a)⁻¹ * (root i (x * ratio a i) * diagGL a) := eq_inv_mul_of_mul_eq <| Units.ext <| Matrix.ext fun j k => by
    simp only [Units.val_mul, coe_diagGL, diagonal_mul, mul_diagonal, root_apply, mul_add, add_mul]
    congr 1 <;> split_ifs with h <;> try simp [h]
    rw [← h.1, ← h.2, ratio, mul_assoc, Units.inv_mul_cancel_right, mul_comm]
  rw [← superTrace_root i (x * _), ← t _ (root_mem ..), this]; group

def depth (h : GL (Fin (n + 1)) 𝔸) : ℝ := ‖fun i => (ratio (iwasawa h).choose_spec.choose i).1‖

theorem exists_depth (h : GL (Fin (n + 1)) 𝔸) :
    ∃ c a, depth h = ‖fun i => (ratio a i).1‖ ∧ ∃ u, InCube c ∧ InCube c⁻¹ ∧ u ∈ unipotents _ 𝔸 ∧ h * u = c * (diagGL a)⁻¹ :=
  ⟨_, _, rfl, (iwasawa h).choose_spec.choose_spec⟩

namespace IsSmoothWhittaker
variable (w : IsSmoothWhittaker N W)
include w

theorem integral (p : InCube c) (q : InCube c⁻¹) (ne : W (c * (diagGL a)⁻¹) ≠ 0) (i) : N * (ratio a i).2 ∈ Zhat := by
  have := w.twists.slide c a i (0, N)
  have m (j k) := mul_mem (p j i.castSucc).2 (q i.succ k).2
  rw [w.level.of_entries, eq_comm, mul_eq_right₀ ne, Circle.coe_eq_one] at this
  · exact psi_finite_eq_one.1 (by simpa [Prod.mul_def] using this)
  · exact fun j k => ⟨_, m j k, by rw [conj_root]; exact Prod.ext (zero_mul _) rfl⟩
  refine fun j k => ⟨_, neg_mem (m j k), ?_⟩
  rw [conj_inv, show (root i (0, N))⁻¹ = root i (-((0, N) : 𝔸)) from Units.ext rfl, conj_root, neg_mul_comm]; exact Prod.ext (zero_mul _) rfl

theorem germ_eq (c a i) (s : ℝ) :
    germ W (c * (diagGL a)⁻¹) (s • fun j k => (c.1 j i.castSucc).1 * (c⁻¹.1 i.succ k).1) = 𝐞 (s * (ratio a i).1) * W (c * (diagGL a)⁻¹) := by
  have e (j k) := eq_add_of_sub_eq (conj_root c i (s, 0) j k)
  have r : 1 + of (s • fun j k => (c.1 j i.castSucc).1 * (c⁻¹.1 i.succ k).1) = (realGL (c * root i (s, 0) * c⁻¹)).1 :=
    ext fun j k => .trans (by simp [one_apply, apply_ite Prod.fst, add_comm, -coe_units_inv]) (congrArg Prod.fst (e j k)).symm
  have := w.twists.slide c a i (s, 0)
  rw [psi_of_mem (by simp)] at this
  rw [germ, dite_eq_right (r ▸ (realGL _).det.ne_zero)]
  refine .trans (congrArg (fun t => W (t * _)) (eq_of_realGL_eq_of_finiteGL_eq (Units.ext r) (Units.ext (ext fun j k => .trans ?_ (congrArg Prod.snd (e j k)).symm)))) this
  simp [Chain.join, one_apply, apply_ite Prod.snd]

theorem negligible : Negligible depth W := fun k => by
  obtain ⟨d, Q, -, b⟩ := w.smooth.mild (R := fun _ : Unit => 0)
  obtain ⟨A, le⟩ := b k
  obtain ⟨θ, -, e⟩ := w.smooth
  refine ⟨max (2 ^ k * ‖θ 0‖) (A * big (Q ()) ^ (k + 1)), fun h => ?_⟩
  obtain ⟨c, a, o, u, p, q, m, eq⟩ := exists_depth h
  by_cases! l : ∃ i, big (depth h) ≤ |(ratio a i).1|
  · obtain ⟨i, l⟩ := l
    have := big_pos (depth h)
    grw [l, ← w.twists.norm h m, eq, oscillating_le_derivative_bound (d () _) _ (w.germ_eq c a i), le (), ← le_max_right]
    simp only [pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun j k => (norm_mul_le_of_le (p _ _).1 (q _ _).1).trans (by simp)
  have : |depth h| < big (depth h) := by nth_rw 1 [o, abs_norm]; exact (pi_norm_lt_iff (big_pos _)).2 l
  have : big (depth h) = 2 := max_eq_left (by simpa [big] using this : _ < _).le
  have z : θ 0 h = W h := by
    rw [e.self_of_nhds, germ, dite_eq_right (by simp)]
    exact congrArg W (mul_eq_right.2 (eq_of_realGL_eq_of_finiteGL_eq (Units.ext (by simp [Chain.join])) (by simp [Chain.join])))
  grw [this, ← z, (θ 0).norm_coe_le_norm, ← le_max_left]

theorem entries {ι : Type} {T : ι → ℝ} {S : Submonoid ℕ} {h : ι → GL (Fin (n + 1)) 𝔸} (s : N ∈ S) (ne : ∀ i, W (h i) ≠ 0) (b : ∀ i, depth (h i) ≤ T i)
    (l : ∀ j, (fun i => last (h i) j) ∈ adeles T S) : ∃ u : ι → _, (∀ i, u i ∈ unipotents _ 𝔸) ∧ Entries T S fun i => (h i * u i)⁻¹.1 := by
  choose c a o u p q m e using fun i => exists_depth (h i)
  have cube {c : ι → GL (Fin (n + 1)) 𝔸} (p : ∀ i, InCube (c i)) : Entries T S fun i => (c i).1 := fun j k =>
    mem_adeles (.of_le_const 1 fun i => (p i j k).1) S.one_mem fun i => by simpa using (p i j k).2
  have diag (j) : (fun i => (a i j).1) ∈ adeles T S := by
    induction j using Fin.reverseInduction with
    | last =>
      convert sum_mem (t := .univ) fun j _ => mul_mem (l j) (cube p j (.last n)) with i
      have : diagGL (a i) = (h i * u i)⁻¹ * c i := by rw [e]; group
      simp only [Finset.sum_apply, Pi.mul_apply, ← last_mul (h i) (m i)]
      exact (diagonal_apply_eq (fun j => (a i j).1) _).symm.trans (congrArg (·.1 (.last n) (.last n)) this)
    | cast j ih =>
      have := mem_adeles (T := T) (x := fun i => ratio (a i) j)
        (Bounded.self.of_le fun i => (norm_le_pi_norm (fun j => (ratio (a i) j).1) j).trans ((o i).ge.trans (b i))) s
        fun i => w.integral (p i) (q i) (by rw [← e, ← norm_ne_zero_iff, w.twists.norm _ (m i)]; simpa using ne i) j
      convert mul_mem this ih
      exact (Units.inv_mul_cancel_right ..).symm
  refine ⟨u, m, ?_⟩
  simp only [e, _root_.mul_inv_rev, inv_inv, Units.val_mul, coe_diagGL]
  refine .mul (fun j k => ?_) (cube q)
  simp only [diagonal_apply]
  split_ifs
  exacts [diag j, (adeles T S).zero_mem]

end IsSmoothWhittaker
end GaussianTensorProducts.Cusp
