import Gln.GaussianModel.SteinbergForms.Local.RationalLines.RankOneProduct

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Matrix
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable {S T : Type} {Y : Set S}

variable (Y) in
def Finer (U V : S → ℝ → Set T) : Prop := ∀ᶠ C in atTop, ∀ y ∈ Y, ∀ s ≥ 0, U y (s + C) ⊆ V y s

theorem Finer.trans {U V W : S → ℝ → Set T} (a : Finer Y U V) (b : Finer Y V W) : Finer Y U W := by
  obtain ⟨D, b, p⟩ := (Eventually.and b (eventually_ge_atTop 0)).exists
  filter_upwards [(tendsto_atTop_add_const_right _ (-D) tendsto_id).eventually a] with C a y m s q
  simpa [add_assoc] using (a y m (s + D) (by positivity)).trans (b y m s q)

variable [SteinbergRankThree.Datum] {n : ℕ} {r δ : ℝ} {c q : ℚ_[ℓ]} {d : S → Roots ℂ_[ℓ]}

def rootSet (q : ℚ_[ℓ]) (r s : ℝ) : Set (Roots ℂ_[ℓ]) := {x | ‖x q⁻¹ - 1‖ ≤ (ℓ : ℝ) ^ (-(s / r))}
def logSet (r s : ℝ) : Set (Roots ℂ_[ℓ]) := {x | ‖log x‖ ≤ (ℓ : ℝ) ^ (-(s / r))}
def legSet (y : Roots ℂ_[ℓ]) (r s : ℝ) : Set (Roots ℂ_[ℓ]) := {x | y.leg (fn x) ≤ (ℓ : ℝ) ^ (-(s / r))}

theorem mem_rootSet {x s} : x ∈ rootSet q r s ↔ ‖x q⁻¹ - 1‖ ≤ (ℓ : ℝ) ^ (-(s / r)) := .rfl
theorem mem_logSet {x s} : x ∈ logSet r s ↔ ‖log x‖ ≤ (ℓ : ℝ) ^ (-(s / r)) := .rfl
theorem mem_legSet {y x s} : x ∈ legSet y r s ↔ y.leg (fn x) ≤ (ℓ : ℝ) ^ (-(s / r)) := .rfl

theorem eventually_shift (p : 0 < r) (M : ℝ) : ∀ᶠ C : ℝ in atTop, ∀ s, M * (ℓ : ℝ) ^ (-((s + C) / r)) ≤ (ℓ : ℝ) ^ (-(s / r)) :=
  ((tendsto_id.atTop_div_const p).eventually (exists_le_rpow M)).mono fun _ h _ => by rw [add_div]; exact h _

theorem eventually_tiny (p : 0 < r) (o : 0 < δ) : ∀ᶠ C : ℝ in atTop, ∀ s ≥ 0, (ℓ : ℝ) ^ (-((s + C) / r)) ≤ δ :=
  (eventually_forall_ge_atTop.2 (eventually_rpow_le p o)).mono fun _ h _ _ => (h _ (by linarith)).2

variable (Y d) in
structure Axis (q : ℚ_[ℓ]) (W G : S → ℝ → Set (Roots ℂ_[ℓ])) : Prop where
  inv : ∀ y ∈ Y, ∀ s x (c : ℚ_[ℓ]), x - c • d y ∈ G y s ↔ x ∈ G y s
  le : ∀ δ > 0, Finer Y W fun y s => {x | (∃ c : ℚ_[ℓ], ‖c‖ ≤ ‖q‖ ∧ ‖x - c • d y‖ ≤ δ) ∧ x ∈ G y s}
  ge : ∀ᶠ δ in 𝓝[>] 0, Finer Y (fun y s => {x | (∃ c : ℚ_[ℓ], ‖c‖ ≤ ‖q‖ ∧ ‖x - c • d y‖ ≤ δ) ∧ x ∈ G y s}) W

theorem axis_root (z : q ≠ 0) (p : 0 < r) : Axis Y (fun _ => unity) q (fun _ => rootSet q r) fun _ => logSet r := by
  refine ⟨by simp [logSet], fun δ o => ?_, ?_⟩
  · obtain ⟨ε, e, H⟩ := (Metric.nhds_basis_closedBall.tendsto_iff Metric.nhds_basis_closedBall).1 (tendsto_smul (K := ℂ_[ℓ]) q) δ o
    obtain ⟨η, t, T⟩ := eventually_torsion (K := ℂ_[ℓ]) e
    filter_upwards [eventually_tiny p t, eventually_tiny p (half_pos inv_p_pos), eventually_shift p ‖q‖] with C a b k y _ s l x m
    rw [mem_rootSet] at m
    obtain ⟨c, i, j⟩ := T (q⁻¹ • x) (by simpa using m.trans (a s l))
    refine ⟨⟨q * c, by grw [norm_mul, i, mul_one], by simpa [smul_sub, z, mul_smul] using H _ (mem_closedBall_zero_iff.2 j)⟩, le_trans ?_ (k s)⟩
    grw [← m, ← norm_log_eq ((m.trans (b s l)).trans_lt (half_lt_self inv_p_pos))]; simp [z]
  obtain ⟨ε, e, H⟩ := Metric.eventually_nhds_iff.1 ((tendsto_value ℂ_[ℓ] q⁻¹).eventually_lt_const inv_p_pos)
  filter_upwards [Ioo_mem_nhdsGT e] with δ o
  filter_upwards [eventually_shift p ‖q⁻¹‖] with C k y _ s _ x ⟨⟨c, a, b⟩, m⟩
  have := H (y := x - c • unity) (by simpa using b.trans_lt o.2)
  rw [Roots.sub_apply, Roots.smul_apply, unity_eq_one.2 (by simpa using mul_inv_le_one_of_le₀ a (norm_nonneg _)), div_one] at this
  grw [mem_rootSet, ← norm_log_eq this, mem_logSet.1 m, k]

variable (Y d) in
structure Off : Prop where
  bdd : ∃ R < 1, ∀ y ∈ Y, ‖d y‖ ≤ R
  off : ∃ c > 0, ∀ y ∈ Y, c ≤ ‖log (d y)‖

namespace Off
variable (h : Off Y d)
include h

theorem ne {y} (m : y ∈ Y) : d y ≠ 0 := let ⟨_, p, l⟩ := h.off; fun e => by simpa [e] using p.trans_le (l y m)

protected theorem smul (z : c ≠ 0) : Off Y (c • d ·) :=
  let ⟨_, l, b⟩ := h.bdd; let ⟨e, _, o⟩ := h.off; let ⟨Q, k, q⟩ := ((eventually_smul_bdd ℂ_[ℓ] l c).and self_mem_nhdsWithin).exists
  ⟨⟨Q, q, fun y m => k _ (b y m)⟩, ‖c‖ * e, by positivity, fun y m => by grw [map_smul, _root_.norm_smul, o y m]⟩

theorem le_norm : ∃ c > 0, ∀ y ∈ Y, c ≤ ‖d y‖ := by
  obtain ⟨c, p, l⟩ := h.off
  refine (Metric.eventually_nhds_iff.1 ((tendsto_log_zero ℂ_[ℓ]).eventually_lt_const p)).imp fun δ => .imp_right fun k z m => ?_
  exact not_lt.1 fun o => (l z m).not_gt (k (by simpa))

theorem scalar_le (c : ℚ_[ℓ]) : ∃ B > 0, ∀ y ∈ Y, ‖c‖ ^ (d y).size ≤ B := by
  obtain ⟨e, p, l⟩ := h.le_norm
  exact ⟨_, by positivity, fun y m => (Real.rpow_le_rpow (norm_nonneg _) (le_max_left ‖c‖ 1) (size_pos (h.ne m)).le).trans (Real.rpow_le_rpow_of_exponent_le
    (le_max_right ..) (mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le one_lt_p p (l y m)) (by linarith [inv_p_lt])))⟩

theorem leg_dist (p : 0 < δ) : ∃ ε > 0, ∀ y ∈ Y, ∀ x : Roots ℂ_[ℓ], ((d y).leg (fn x) : ℝ) ≤ ε → ∃ c : ℚ_[ℓ], ‖x - c • d y‖ ≤ δ := by
  obtain ⟨R, l, b⟩ := h.bdd
  obtain ⟨k, K⟩ := (eventually_smul_le ℂ_[ℓ] l p).exists
  obtain ⟨⟨B, o, H⟩, e, q, E⟩ := And.intro (h.scalar_le ((ℓ : ℚ_[ℓ]) ^ k)⁻¹) h.le_norm
  refine ⟨e / B, by positivity, fun y m x i => ?_⟩
  obtain ⟨c, a⟩ := exists_of_leg_le (h.ne m) (x := ((ℓ : ℚ_[ℓ]) ^ k)⁻¹ • x) (by
    grw [← NNReal.coe_le_coe, fn.map_smul, leg_smul (h.ne m), H y m, i, mul_div_cancel₀ _ o.ne']; exact E y m)
  exact ⟨ℓ ^ k * c, by simpa only [smul_sub, smul_inv_smul₀ (pow_ne_zero k p_ne), mul_smul] using K _ (a.trans (b y m))⟩

theorem apart : ∃ δ > 0, ∀ y ∈ Y, ∀ a : ℚ_[ℓ], ¬‖unity - a • d y‖ ≤ δ := by
  obtain ⟨⟨R, l, b⟩, c, p, o⟩ := And.intro h.bdd h.off
  have u := half_pos (norm_pos_iff.2 (unity_ne_zero (K := ℂ_[ℓ])))
  obtain ⟨k, K⟩ := (eventually_smul_le ℂ_[ℓ] l u).exists
  obtain ⟨δ, t, T⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((tendsto_log_zero ℂ_[ℓ]).eventually_le_const (mul_pos (norm_pos_iff.2 (pow_ne_zero k p_ne)) p))
  refine ⟨_, lt_min t u, fun y m a i => ?_⟩
  rw [le_min_iff] at i
  have : ‖a‖ * ‖log (d y)‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ k‖ * c := by simpa [_root_.norm_smul] using T (mem_closedBall_zero_iff.2 i.1)
  grw [← o y m, mul_le_mul_iff_left₀ p] at this
  have := (smul_le (c := a / ℓ ^ k) (by rw [norm_div]; exact div_le_one_of_le₀ this (norm_nonneg _)) _).trans (K _ (b y m))
  rw [smul_smul, div_mul_cancel₀ _ (pow_ne_zero k p_ne)] at this
  have := add_le i.2 this
  rw [sub_add_cancel] at this; linarith

theorem leg_unity : ∃ c > 0, ∃ B, ∀ y ∈ Y, ((d y).leg (fn (unity : Roots ℂ_[ℓ])) : ℝ) ∈ Icc c B := by
  obtain ⟨⟨δ, t, A⟩, e, q, E⟩ := And.intro h.apart h.le_norm
  obtain ⟨ε, f, H⟩ := h.leg_dist t
  obtain ⟨j, J⟩ := (eventually_smul_le ℂ_[ℓ] (unity : Roots ℂ_[ℓ]).norm_lt_one q).exists
  obtain ⟨B, _, L⟩ := h.scalar_le ((ℓ : ℚ_[ℓ]) ^ j)⁻¹
  refine ⟨ε, f, B, fun y m => ⟨le_of_not_ge fun i => (H y m _ i).elim (A y m), ?_⟩⟩
  grw [← inv_smul_smul₀ (pow_ne_zero j p_ne) (unity : Roots ℂ_[ℓ]), fn.map_smul, leg_smul (h.ne m), L y m, leg_le (h.ne m) ((J _ le_rfl).trans (E y m)),
      coe_nnnorm, (d y).norm_lt_one.le, mul_one]

theorem finer (z : c ≠ 0) (p : 0 < r) : Finer Y (fun y => legSet (d y) r) fun y => legSet (c • d y) (r * ‖c‖) := by
  obtain ⟨B, _, k⟩ := h.scalar_le c⁻¹
  filter_upwards [eventually_shift p B] with C L y m s _ x i
  have e := smul_leg (n := 1) (f := fn (c⁻¹ • x)) (h.ne m) z (by rw [frob_fn, Algebra.smul_def (_ ^ 1)]; simp)
  rw [pow_one, fn.map_smul, smul_inv_smul₀ z, leg_smul (h.ne m)] at e
  have q := norm_pos_iff.2 z
  grw [mem_legSet, ← Real.rpow_le_rpow_iff (by simp) (p_rpow_pos _).le q, e, k y m, mem_legSet.1 i, L, ← Real.rpow_mul p_pos.le, p_rpow_le]
  apply le_of_eq; field_simp

theorem axis (z : q ≠ 0) (p : 0 < r) : Axis Y d q (fun y s => {x ∈ legSet (q • d y) r s | ‖x‖ ≤ ‖q • d y‖}) fun y => legSet (q • d y) r := by
  replace h := h.smul z
  obtain ⟨e, o, E⟩ := h.le_norm
  refine ⟨fun y m s x c => ?_, fun δ l => ?_, ?_⟩
  · rw [← div_mul_cancel₀ c z, mul_smul]; simp only [legSet, mem_ofPred, leg_sub (h.ne m)]
  · obtain ⟨ε, f, H⟩ := h.leg_dist (lt_min l o)
    filter_upwards [eventually_tiny p f, eventually_shift p 1] with C a b y m s k x ⟨i, j⟩
    rw [mem_legSet] at i
    obtain ⟨c, H⟩ := H y m x (i.trans (a s k))
    rw [le_min_iff] at H
    have := (smul_le_iff (h.ne m)).1 (sub_sub_cancel x _ ▸ sub_le j (H.2.trans (E y m)))
    exact ⟨⟨c * q, by grw [norm_mul, this, one_mul], mul_smul c q (d y) ▸ H.1⟩, i.trans (by simpa only [one_mul] using b s)⟩
  filter_upwards [Ioo_mem_nhdsGT o] with δ l
  filter_upwards [eventually_shift p 1] with C k y m s _ x ⟨⟨c, a, b⟩, i⟩
  rw [mem_legSet] at i
  refine ⟨i.trans (by simpa only [one_mul] using k s), ?_⟩
  simpa [smul_smul, z] using add_le (b.trans (l.2.le.trans (E y m))) (smul_le (c := c / q) (by simpa using div_le_one_of_le₀ a (norm_nonneg _)) _)

end Off

variable {o : Fin n} {h : Matrix (Fin n) (Fin n) ℚ_[ℓ]}

variable (o h) in
structure Mesh where
  q : Fin n → ℚ_[ℓ]
  q_ne (i : Fin n) : q i ≠ 0
  single (i c) : (∃ v, ‖v‖ ≤ 1 ∧ h *ᵥ v = Pi.single i c) ↔ ‖c‖ ≤ ‖q i‖
  W : Type
  [fintype : Fintype W]
  v : W → Fin n → ℚ_[ℓ]
  v_le (w : W) : ‖v w‖ ≤ 1
  cover (u : Fin n → ℚ_[ℓ]) : ‖u‖ ≤ 1 → ∃ w, ∀ i, ‖(h *ᵥ u) i - (h *ᵥ v w) i‖ ≤ ‖q i‖
  sep (w w' : W) : w ≠ w' → ∃ i ≠ o, ‖q i‖ < ‖(h *ᵥ v w) i - (h *ᵥ v w') i‖

attribute [instance] Mesh.fintype

theorem exists_of_single {q c : Fin n → ℚ_[ℓ]} (H : ∀ i c, (∃ v, ‖v‖ ≤ 1 ∧ h *ᵥ v = Pi.single i c) ↔ ‖c‖ ≤ ‖q i‖) (l : ∀ i, ‖c i‖ ≤ ‖q i‖) :
    ∃ v, ‖v‖ ≤ 1 ∧ h *ᵥ v = c := by
  choose v a e using fun i => (H i _).2 (l i)
  exact ⟨∑ i, v i, sum_le zero_le_one fun i _ => a i, by simp [mulVec_sum, e, Finset.univ_sum_single]⟩

variable (o) in
theorem nonempty_mesh (z : h.det ≠ 0) : Nonempty (Mesh o h) := by
  have : Nonempty (Fin n) := ⟨o⟩
  have E (v w) : h *ᵥ v = w ↔ v = h⁻¹ *ᵥ w := by constructor <;> rintro rfl <;> simp [z]
  have H (i) : ∃ q : ℚ_[ℓ], q ≠ 0 ∧ ∀ c, (∃ v, ‖v‖ ≤ 1 ∧ h *ᵥ v = Pi.single i c) ↔ ‖c‖ ≤ ‖q‖ := by
    set u := h⁻¹ *ᵥ Pi.single i 1
    obtain ⟨j, -, e⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty fun j => ‖u j‖₊
    replace e : ‖u‖ = ‖u j‖ := congrArg NNReal.toReal e
    have p : 0 < ‖u‖ := norm_pos_iff.2 fun k => by simpa using congrFun ((E 0 _).2 k.symm) i
    refine ⟨(u j)⁻¹, inv_ne_zero (norm_pos_iff.1 (e ▸ p)), fun c => ?_⟩
    simp only [E, exists_eq_right]
    rw [← mul_one c, ← smul_eq_mul, Pi.single_smul, mulVec_smul, _root_.norm_smul, ← le_div_iff₀ p, e]; simp
  choose q ne H using H
  let f (v : Fin n → ℤ_[ℓ]) := h *ᵥ fun i => v i
  have F (i) : Continuous (f · i) := by
    simp only [f, mulVec, dotProduct]; exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_subtype_val.comp (continuous_apply j))
  let Q : DiscreteQuotient (Fin n → ℤ_[ℓ]) := ⟨⟨fun u v => ∀ i, ‖f v i - f u i‖ ≤ ‖q i‖, by simp, fun a i => (norm_sub_rev ..).trans_le (a i),
    fun a b i => by simpa using add_le (b i) (a i)⟩, fun u => by
      convert isOpen_iInter_of_finite fun i => (IsUltrametricDist.isOpen_closedBall (f u i) (norm_ne_zero_iff.2 (ne i))).preimage (F i)
      ext; simp [dist_eq_norm]⟩
  have V (v : Fin n → ℤ_[ℓ]) : ‖fun i => (v i : ℚ_[ℓ])‖ ≤ 1 := (pi_norm_le_iff_of_nonempty _).2 fun i => (v i).2
  refine ⟨{ q, q_ne := ne, single := H, W := Quotient Q.1, fintype := @Fintype.ofFinite _ (by exact DiscreteQuotient.instFiniteQuotientOfCompactSpace Q), v w i := w.out i, v_le _ := V _,
            cover u l := ⟨_, Quotient.mk_out (s := Q.1) fun i => ⟨u i, (norm_le_pi_norm u i).trans l⟩⟩, sep w w' k := ?_ }⟩
  contrapose! k
  refine Quotient.out_equiv_out.1 fun i => (norm_sub_rev ..).trans_le ?_
  obtain rfl | e := eq_or_ne i o
  swap; · exact k i e
  obtain ⟨v, a, e⟩ := exists_of_single (c := Function.update (f w.out - f w'.out) i 0) H fun j => by
    by_cases e : j = i; · simp [e]
    rw [Function.update_of_ne e]; exact k j e
  refine (H i _).1 ⟨_, sub_le (sub_le (V w.out) (V w'.out)) a, funext fun j => ?_⟩
  rw [mulVec_sub, mulVec_sub, e]; by_cases e : j = i <;> simp [e, f]

variable (M : Mesh o h)

def Mesh.tube (d : Fin n → Roots ℂ_[ℓ]) (W : Fin n → ℝ → Set (Roots ℂ_[ℓ])) (s : ℝ) : Set (Pt (Fin n)) := {x | ∃ w, ∀ i, x i - (h *ᵥ M.v w) i • d i ∈ W i s}

variable (h) in
def normal (d : Fin n → Roots ℂ_[ℓ]) (G : Fin n → ℝ → Set (Roots ℂ_[ℓ])) (δ s : ℝ) : Set (Pt (Fin n)) :=
  {x | (∃ v, ‖v‖ ≤ 1 ∧ ∀ i, ‖x i - (h *ᵥ v) i • d i‖ ≤ δ) ∧ ∀ i, x i ∈ G i s}

variable {d : S → Fin n → Roots ℂ_[ℓ]} {W G : S → Fin n → ℝ → Set (Roots ℂ_[ℓ])} {U V : S → ℝ → Set (Pt (Fin n))}

variable (Y h d G U) in
structure IsNormal : Prop where
  le : ∀ δ > 0, Finer Y U fun y => normal h (d y) (G y) δ
  ge : ∃ δ > 0, Finer Y (fun y => normal h (d y) (G y) δ) U

theorem IsNormal.finer (a : IsNormal Y h d G U) (b : IsNormal Y h d G V) : Finer Y U V := let ⟨δ, p, k⟩ := b.ge; (a.le δ p).trans k

theorem Mesh.isNormal (H : ∀ i, Axis Y (d · i) (M.q i) (W · i) (G · i)) : IsNormal Y h d G fun y => M.tube (d y) (W y) where
  le δ p := by
    filter_upwards [eventually_all.2 fun i => (H i).le δ p] with C k y m s l x ⟨w, I⟩
    choose c a b using fun i => (k i y m s l (I i)).1
    obtain ⟨v, o, rfl⟩ := exists_of_single M.single a
    exact ⟨⟨_, add_le (M.v_le w) o, by simpa [mulVec_add, add_smul, sub_sub] using b⟩, fun i => ((H i).inv y m ..).1 (k i y m s l (I i)).2⟩
  ge := by
    obtain ⟨δ, k, p⟩ := ((eventually_all.2 fun i => (H i).ge).and self_mem_nhdsWithin).exists
    refine ⟨δ, p, ?_⟩
    filter_upwards [eventually_all.2 k] with C k y m s l x ⟨⟨v, a, b⟩, I⟩
    obtain ⟨w, e⟩ := M.cover v a
    exact ⟨w, fun i => k i y m s l ⟨⟨_, e i, by simpa [sub_smul] using b i⟩, ((H i).inv y m ..).2 (I i)⟩⟩

end SteinbergForms.Local
