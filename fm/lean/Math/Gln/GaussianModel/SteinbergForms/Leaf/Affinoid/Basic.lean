import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.AnalyticFunctions

noncomputable section

namespace SteinbergForms.Leaf

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology
open scoped Pointwise MatrixGroups
open Rigid

variable [SteinbergRankThree.Datum] {n : ℕ} {s t : Stage} {Y V : Set (Pt n)} {f g : Pt n → Cl}

namespace Rigid

def Inside (Y : Set (Pt n)) : Prop := ∃ r < 1, ∀ z ∈ Y, ‖z.entry‖ ≤ r

variable (n) in
def box (k N : ℕ) : Set (Pt n) := {z | ∀ p, ‖zeta k p z - 1‖₊ ^ N ≤ (ℓ : ℝ≥0)⁻¹}

theorem exists_radius (N : ℕ) : ∃ r < (1 : ℝ≥0), ∀ x : ℝ≥0, x ^ N ≤ (ℓ : ℝ≥0)⁻¹ → x ≤ r := by
  obtain ⟨r, l, h⟩ := (nhds_basis_Ioo' ⟨0, one_pos⟩ ⟨2, one_lt_two⟩).eventually_iff.1 (((continuous_pow N).tendsto (1 : ℝ≥0)).eventually_const_lt (by simpa using inv_ell_lt : (ℓ : ℝ≥0)⁻¹ < _))
  obtain ⟨q, a, b⟩ := exists_between l.1
  exact ⟨q, b, fun x k => (lt_of_pow_lt_pow_left₀ N zero_le (k.trans_lt (h ⟨a, b.trans l.2⟩))).le⟩

theorem Inside.subset (h : Inside Y) (l : V ⊆ Y) : Inside V := h.imp fun _ => .imp_right fun h z m => h z (l m)

variable (n) in
theorem inside_box (k N) : Inside (box n k N) := by
  obtain ⟨r, l, h⟩ := exists_radius N
  refine ⟨max r (ℓ : ℝ)⁻¹, max_lt l ell_inv_lt, fun z m => ?_⟩
  simp only [pi_norm_le_iff_of_nonneg (le_max_of_le_left r.coe_nonneg)]
  refine fun i j => (le_max_left ..).trans ((Roots.max_norm _).ge.trans (max_le_max_right _ ?_))
  exact (Roots.norm_mono _ (by simpa using one_le_pow₀ ell_gt.le)).trans (NNReal.coe_le_coe.2 (h _ (m (i, j))))

namespace Inside

variable (h : Inside Y)
include h

theorem exists_entry : ∃ r < 1, ∀ z ∈ Y, ∀ i j, ‖z.entry i j‖ ≤ r :=
  h.imp fun _ => .imp_right fun h z m i j => (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (h z m))

theorem exists_le (a) : ∃ q < (1 : ℝ≥0), ∀ i j, ∀ z ∈ Y, ‖z.entry i j a - 1‖₊ ≤ q := by
  obtain ⟨r, l, h⟩ := h.exists_entry
  obtain ⟨q, l, k⟩ := exists_apply_le (K := Cl) l a
  exact ⟨q.toNNReal, by simpa, fun i j z m => (k _ (h z m i j)).trans q.le_coe_toNNReal⟩

theorem exists_box (k) : ∃ N, ∀ z ∈ Y, ∀ p, ‖zeta k p z - 1‖₊ ^ N < (ℓ : ℝ≥0)⁻¹ :=
  let ⟨_, l, h⟩ := h.exists_le ((ℓ : ℚ_[ℓ])⁻¹ ^ k)
  (NNReal.exists_pow_lt_of_lt_one inv_ell_pos l).imp fun N l z m _ => (pow_le_pow_left' (h _ _ z m) N).trans_lt l

theorem analytic_log (s : Stage) (i j) : s.Analytic Y (·.log i j) :=
  let ⟨q, l, h⟩ := h.exists_le 1
  Stage.mem_ring.1 (log_mem (r := q) (Stage.Analytic.of_polys (Stage.entry_mem_polys i j (by simpa using one_le_pow₀ ell_gt.le))).mem l (h i j))

theorem family {A : Subalgebra Cl (Pt n → Cl)} (i j) (m : ∀ a, (·.entry i j a) ∈ A) : Family A Y fun z => Roots.up (z.entry i j) :=
  ⟨h.exists_entry.imp fun _ => .imp_right fun h z m => by simpa using h z m i j, fun a _ p => ⟨_, m a, by simp [p.le]⟩⟩

theorem exists_log_base [NeZero n] {ε} (p : 0 < ε) : ∃ s : Stage, ∃ g ∈ s.polys n, ∀ z ∈ Y, ‖toC (g z) - Roots.log z.base‖ ≤ ε := by
  let A : Subalgebra Cl (Pt n → Cl) :=
    { carrier := {f | ∀ᶠ s : Stage in atTop, f ∈ s.polys n}
      add_mem' a b := (a.and b).mono fun _ h => add_mem h.1 h.2
      mul_mem' a b := (a.and b).mono fun _ h => mul_mem h.1 h.2
      algebraMap_mem' c := let ⟨𝕜, h⟩ := (Coef.eventually_mem c).exists; (eventually_ge_atTop (𝕜, 0)).mono fun _ l => Stage.const_mem_polys (l.1 h) }
  obtain ⟨⟨r, l, b⟩, H⟩ := Shtuka.family_base (A := A) (z := id) fun i j => h.family i j fun a =>
    let ⟨k, h⟩ := (eventually_le_pow ‖a‖).exists; (eventually_ge_atTop (⊥, k)).mono fun _ l => Stage.polys_mono l (Stage.entry_mem_polys i j h)
  obtain ⟨q, l, k⟩ := exists_apply_le (K := ℂ_[ℓ]) l 1
  obtain ⟨j, e⟩ := (eventually_small ℂ_[ℓ] l p).exists
  have o : 0 < ‖(ℓ : ℂ_[ℓ]) ^ j‖ := norm_pos_iff.2 (by simp)
  obtain ⟨g, m, l⟩ := H (ℓ ^ j) _ (mul_pos p o)
  obtain ⟨s, m⟩ := Eventually.exists (A.smul_mem (sub_mem m A.one_mem) (ℓ ^ j : Cl)⁻¹)
  refine ⟨s, _, m, fun z m => ?_⟩
  rw [← sub_sub_sub_cancel_right _ _ (z.base.slope j)]; refine norm_sub_le' ?_ (e _ (k _ (b z m))).2
  refine le_trans (le_of_eq ?_) ((div_le_iff₀ o).2 (l z m))
  rw [← norm_div]; congr 1; simp [Roots.slope]; ring

end Inside

end Rigid

variable [NeZero n]

namespace Bounded

theorem inside (h : Bounded Y) : Inside Y := let ⟨r, l, _, _, h⟩ := h; ⟨r, l, fun z m => (h z m).1⟩

theorem subset (h : Bounded Y) (l : V ⊆ Y) : Bounded V := let ⟨r, a, c, b, h⟩ := h; ⟨r, a, c, b, fun z m => h z (l m)⟩

theorem union (h : Bounded Y) (k : Bounded V) : Bounded (Y ∪ V) := let ⟨_, a, _, b, h⟩ := h; let ⟨_, c, _, d, k⟩ := k
  ⟨_, max_lt a c, _, lt_min b d, fun z m => m.elim (fun m => by simp [h z m]) fun m => by simp [k z m]⟩

theorem exists_height (h : Bounded Y) : ∃ C > 0, ∀ z ∈ Y, ∀ i j, (z.entry i j).height ≤ C :=
  let ⟨_, l, h⟩ := h.inside.exists_entry; (Roots.exists_height_le Cl l).imp fun _ => .imp_right fun k z m i j => k _ (h z m i j)

theorem smul (h : Bounded Y) (γ : SL(n, ℚ_[ℓ])) : Bounded (γ • Y) := by
  obtain ⟨⟨C, -, b⟩, -, -, c, p, h⟩ : _ ∧ ∃ r < (1 : ℝ), ∃ c > 0, ∀ z ∈ Y, c ≤ ‖Roots.log z.base‖ := ⟨h.exists_height, by unfold Bounded at h; grind⟩
  obtain ⟨D, d⟩ := Finite.exists_le fun p : _ × _ => ‖γ p.1 p.2‖₊
  obtain ⟨r, l, k⟩ := Roots.exists_norm_le Cl (D * C)
  refine ⟨r, l, c, p, Set.forall_mem_image.2 fun z m => ⟨?_, by simpa [Shtuka.sl_smul, Shtuka.base_smul] using h z m⟩⟩
  simp only [pi_norm_le_iff_of_nonempty, Shtuka.sl_smul, Shtuka.entry_smul, Shtuka.site_apply]
  exact fun i j => k _ (Roots.height_sum_le fun u _ => by rw [Roots.height_smul]; exact mul_le_mul' (d (i, u)) (b z m u j))

theorem exists_strict (h : Bounded Y) : ∃ s : Stage, ∃ d ∈ s.polys n, ∃ t : Finset (Pt n → Cl), (∀ g ∈ t, g ∈ s.polys n) ∧
    Bounded {z | 1 ≤ ‖d z‖₊ ∧ ∀ g ∈ t, ‖g z‖₊ ≤ ‖d z‖₊} ∧ ∀ z ∈ Y, 1 < ‖d z‖₊ ∧ ∀ g ∈ t, ‖g z‖₊ < ‖d z‖₊ := by
  classical
  obtain ⟨N, b⟩ := h.inside.exists_box 0
  obtain ⟨_, -, c, p, h⟩ := h
  obtain ⟨M, l⟩ := exists_pow_lt_of_lt_one p ell_inv_lt
  have o := pow_pos (inv_pos.2 ell_gt_zero) M
  obtain ⟨s, g, m, k⟩ := (inside_box n 0 N).exists_log_base (half_pos o)
  replace k (z m) := (k z m).trans_lt (half_lt_self o)
  have u := Stage.const_mem_polys (n := n) (s := s) (c := (ℓ : Cl)⁻¹) (by simp)
  obtain ⟨d, m, e⟩ : ∃ d ∈ s.polys n, ∀ z, ‖d z‖ = ‖toC (g z)‖ / (ℓ : ℝ)⁻¹ ^ M := ⟨_, mul_mem m (pow_mem u M), by simp [norm_toC]⟩
  obtain ⟨r, a, R⟩ := inside_box n 0 N
  have E (p z) : ‖(d * ((zeta 0 p - 1) ^ N * fun _ => (ℓ : Cl)⁻¹) : Pt n → Cl) z‖₊ = ‖d z‖₊ * (‖zeta 0 p z - 1‖₊ ^ N / (ℓ : ℝ≥0)⁻¹) := by simp
  refine ⟨s, d, m, Finset.univ.image fun p => d * ((zeta 0 p - 1) ^ N * fun _ => (ℓ : Cl)⁻¹), ?_⟩
  simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const, E]
  refine ⟨fun p => mul_mem m (mul_mem (pow_mem (sub_mem (Stage.entry_mem_polys _ _ (by simpa using one_le_pow₀ ell_gt.le)) (one_mem _)) _) u),
    ⟨r, a, _, o, fun z ⟨x, y⟩ => ?_⟩, fun z m => ?_⟩
  · have m : z ∈ box n 0 N := fun p => (div_le_one inv_ell_pos).1 ((mul_le_iff_le_one_right (one_pos.trans_le x)).1 (@y p))
    have x := (one_le_div o).1 ((NNReal.coe_le_coe.2 x).trans (e z).le)
    exact ⟨R z m, x.trans (norm_eq_of_lt (by rw [norm_sub_rev]; exact (k z m).trans_le x)).ge⟩
  · have l := l.trans_le (h z m).2
    have x : 1 < ‖d z‖₊ := show 1 < ‖d z‖ by rwa [e, one_lt_div o, norm_eq_of_lt ((k z fun p => (b z m p).le).trans l)]
    exact ⟨x, fun p => mul_lt_of_lt_one_right (one_pos.trans x) ((div_lt_one inv_ell_pos).2 (b z m p))⟩

theorem exists_affinoid (h : Bounded Y) : ∃ V, Affinoid V ∧ Y ⊆ V := let ⟨s, d, a, t, b, c, l⟩ := h.exists_strict
  ⟨_, ⟨c, s, d, a, t, b, rfl⟩, fun z m => ⟨(l z m).1.le, fun g i => ((l z m).2 g i).le⟩⟩

theorem analytic_log (h : Bounded Y) (s : Stage) (i j) : s.Analytic Y (·.log i j) := h.inside.analytic_log s i j

theorem family_entry (h : Bounded Y) (i j) : Family (analytic Y) Y fun z => Roots.up (z.entry i j) := h.inside.family i j (analytic_entry i j)

theorem exists_isCompact (h : Bounded Y) (k : Bounded V) : ∃ C : Set SL(n, ℚ_[ℓ]), IsCompact C ∧ ∀ γ, ∀ z ∈ Y, γ • z ∈ V → γ ∈ C := by
  obtain ⟨⟨C, p, a⟩, B, -, b⟩ := And.intro h.exists_height k.exists_height
  obtain ⟨D, -, d⟩ := Shtuka.exists_le_height_site Cl n p
  obtain ⟨_, -, c, p, h⟩ := h
  refine ⟨_, Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage
    (isCompact_univ_pi fun _ : Fin n => isCompact_closedBall (0 : Fin n → ℚ_[ℓ]) (D * B / c)), fun γ z u v i _ => ?_⟩
  have := d z (a z u) (γ i) B (b _ v i)
  grw [← Roots.nnnorm_log_le] at this
  grw [mem_closedBall_zero_iff, le_div_iff₀ p, (h z u).2]; exact this

end Bounded

namespace Stage.Affinoid

theorem affinoid (h : s.Affinoid Y) : Affinoid Y := ⟨h.1, s, h.2⟩

theorem mono (h : s.Affinoid Y) (l : s ≤ t) : t.Affinoid Y := let ⟨b, d, m, t, k, e⟩ := h; ⟨b, d, polys_mono l m, t, fun g m => polys_mono l (k g m), e⟩

theorem fixes (h : s.Affinoid Y) : s.Fixes (· ∈ Y) := fun τ y z c => by
  obtain ⟨-, d, m, t, k, rfl⟩ := h
  simp +contextual [s.polynomials_le_functions m c, fun g m => s.polynomials_le_functions (k g m) c]

theorem cut (h : s.Affinoid Y) {T : Set (Pt n → Cl)} (a : f ∈ s.polys n) (b : T ⊆ s.polys n) (i : T.Finite) :
    s.Affinoid {z ∈ Y | 1 ≤ ‖f z‖₊ ∧ ∀ g ∈ T, ‖g z‖₊ ≤ ‖f z‖₊} := by
  classical
  obtain ⟨B, d, m, t, k, rfl⟩ := h
  refine ⟨B.subset fun _ => And.left, _, mul_mem m a, (insert 1 t).image (· * f) ∪ (insert 1 i.toFinset).image (d * ·), ?_⟩
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, Finset.forall_mem_insert, i.mem_toFinset, one_mul, mul_one, Pi.mul_apply, nnnorm_mul]
  refine ⟨⟨⟨a, fun g i => mul_mem (k g i) a⟩, m, fun g i => mul_mem m (b i)⟩, Set.ext fun z => ?_⟩
  obtain e | p := eq_zero_or_pos ‖d z‖₊; · simp [e]
  obtain e | q := eq_zero_or_pos ‖f z‖₊; · simp [e]
  simp only [Set.mem_ofPred_eq, Pi.one_apply, nnnorm_one, mul_le_mul_iff_left₀ q, mul_le_mul_iff_right₀ p, le_mul_iff_one_le_left q, le_mul_iff_one_le_right p]
  exact iff_and_self.2 fun h => one_le_mul h.1.1 h.2.1

theorem inter (h : s.Affinoid Y) (k : s.Affinoid V) : s.Affinoid (Y ∩ V) := by
  obtain ⟨-, d, m, t, k, rfl⟩ := k; exact h.cut m k t.finite_toSet

theorem sep {ι : Type} [Finite ι] {g : ι → Pt n → Cl} (h : s.Affinoid Y) (a : s.Analytic Y f) (b : ∀ i, s.Analytic Y (g i)) {c : ℝ≥0} (p : 0 < c)
    (l : ∀ z ∈ Y, (∀ i, ‖g i z‖₊ ≤ ‖f z‖₊) → c ≤ ‖f z‖₊) : s.Affinoid {z ∈ Y | ∀ i, ‖g i z‖₊ ≤ ‖f z‖₊} := by
  obtain ⟨N, e⟩ := NNReal.exists_pow_lt_of_lt_one p inv_ell_lt
  have o := pow_pos inv_ell_pos N
  obtain ⟨d, m, v, k⟩ := exists_denominator (g := (Option.elim · f g)) (Option.rec a b) (half_pos o)
  choose G i k using k
  have u := pow_mem (const_mem_polys (n := n) (s := s) (c := (ℓ : Cl)⁻¹) (by simp)) N
  convert h.cut (mul_mem (i none) u) (Set.insert_subset m (Set.range_subset_iff.2 fun j => mul_mem (i (some j)) u)) (Set.toFinite _) using 1
  refine Set.sep_ext_iff.2 fun z m => (perturb (k none z m) (fun i => k (some i) z m) (half_lt_self o) fun h => e.le.trans (l z m h)).trans ?_
  have q := one_pos.trans_le (v z m)
  simp [div_le_div_iff_of_pos_right q, le_div_iff₀ q, inv_mul_le_iff₀' (pow_pos ell_pos N), pow_pos ell_pos N]
  exact fun h _ => (v z m).trans h

theorem le_one (h : s.Affinoid Y) (a : s.Analytic Y f) : s.Affinoid {z ∈ Y | ‖f z‖₊ ≤ 1} := by simpa using h.sep (.const (one_mem _)) (fun _ : Unit => a) one_pos (by simp)

theorem one_le (h : s.Affinoid Y) (a : s.Analytic Y f) : s.Affinoid {z ∈ Y | 1 ≤ ‖f z‖₊} := by
  simpa using h.sep (g := fun (_ : Unit) _ => 1) a (fun _ => .const (one_mem _)) one_pos (by simp)

end Stage.Affinoid

namespace Affinoid

theorem eventually (h : Affinoid Y) : ∀ᶠ s : Stage in atTop, s.Affinoid Y := let ⟨b, s, k⟩ := h; (eventually_ge_atTop s).mono fun _ => Stage.Affinoid.mono ⟨b, k⟩

theorem inter (h : Affinoid Y) (k : Affinoid V) : Affinoid (Y ∩ V) := let ⟨_, h, k⟩ := (h.eventually.and k.eventually).exists; (h.inter k).affinoid

theorem smul (h : Affinoid Y) (γ : SL(n, ℚ_[ℓ])) : Affinoid (γ • Y) := by
  classical
  obtain ⟨b, s, d, m, t, k, rfl⟩ := h
  obtain ⟨u, H⟩ := s.exists_comp_mem γ⁻¹.1 1
  simp only [Shtuka.translate_one, ← Shtuka.sl_smul] at H
  exact ⟨b.smul γ, u, _, H d m, t.image fun g z => g (γ⁻¹ • z), Finset.forall_mem_image.2 fun g m => H g (k g m), by ext; simp [Set.mem_smul_set_iff_inv_smul_mem]⟩

theorem fixes (h : Affinoid Y) : ∀ᶠ s : Stage in atTop, s.Fixes (· ∈ Y) := h.eventually.mono fun _ h => h.fixes

theorem sep {ι : Type} [Finite ι] {g : ι → Pt n → Cl} (h : Affinoid Y) (a : Analytic Y f) (b : ∀ i, Analytic Y (g i)) {c : ℝ≥0} (p : 0 < c)
    (l : ∀ z ∈ Y, (∀ i, ‖g i z‖₊ ≤ ‖f z‖₊) → c ≤ ‖f z‖₊) : Affinoid {z ∈ Y | ∀ i, ‖g i z‖₊ ≤ ‖f z‖₊} :=
  let ⟨_, h, a, b⟩ := (h.eventually.and (a.eventually.and (eventually_all.2 fun i => (b i).eventually))).exists; (h.sep a b p l).affinoid

end Affinoid

end SteinbergForms.Leaf
