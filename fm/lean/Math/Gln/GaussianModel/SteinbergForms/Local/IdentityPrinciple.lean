import Gln.GaussianModel.SteinbergForms.Local.TestRank
import Gln.GaussianModel.SteinbergForms.Local.FarPointDirections

noncomputable section
namespace SteinbergForms.Local.Sections
open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Theta Function
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {σ : Scale} {n : ℕ} {H Δ A S β ι : Type} [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]}
  (𝒮 : Sections σ A toH mat) {k K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (T : Test k ι A) (Y : Fin T.m → K.Sub Unit) (g : ι → H)
  (B : ι → GL (Fin n) ℚ_[ℓ]) {r : ι → ℝ} {α : Fin n → ℚ_[ℓ]} {o j : Fin n} {s D : ℝ}

variable {𝒮 T g} in
theorem Model.slowAt {M : 𝒮.Model S T g} {Z : Set S} {u : β → S → Cl} (h : ∀ b, (M b).Slow Z u D) {y l} (m : y ∈ Z) (t : ∀ a, Tendsto (u a) l (𝓝 (u a y))) (η j) :
    SlowAt (M.mats · η j) l D := by
  obtain ⟨-, v, a, -, s, e⟩ := h (T.factor j) (T.site j, T.order j - η)
  simp only [Model.mats, tensor, e]
  exact SlowAt.onFactor (κ := fun b i => Fin (𝒮.dim _ _ (M b).level i)) ((s.slowAt ⟨y, m, rfl⟩).comp (tendsto_pi_nhds.2 fun a => t a.1))

theorem readableOn_dir (B : GL (Fin n) ℚ_[ℓ]) (o) (c : ℂ_[ℓ]) {r} (l : 1 ≤ r) :
    ∀ᶠ C in atTop, 𝒮.ReadableOn {w : Fin n → Cl | ∀ i, ‖w i‖ ≤ 1} (fun i w => w i) (fun w => dirTube B (update (fun i => c * toC (w i)) o 1) r) C :=
  let ⟨_, h, p⟩ := ((isCut_dir B o c l).and (eventually_ge_atTop r)).exists
  (eventually_ge_atTop _).mono fun _ => (𝒮.readableOn h (saturated_cube n) (steady_dir _ B _ (by linarith) (by linarith)) (l.trans p)).mono

theorem update_eq {c : ℚ_[ℓ]} (v : Fin n → ℚ_[ℓ]) (e : α j = 1) (h : ∀ i ≠ j, c * v i = α i) :
    update (fun i => algebraMap _ ℂ_[ℓ] c * toC (algebraMap _ Cl (v i))) j 1 = fun i => algebraMap _ _ (α i) :=
  update_eq_iff.2 ⟨by rw [e, map_one], fun i k => by rw [AlgHom.commutes, ← map_mul, h i k]⟩

theorem readable_dir (B : GL (Fin n) ℚ_[ℓ]) (j) {r} (l : 1 ≤ r) (R : ℝ) :
    ∀ᶠ C in atTop, ∀ α : Fin n → ℚ_[ℓ], α j = 1 → ‖α‖ ≤ R → 𝒮.Readable (dirTube B (fun i => algebraMap _ _ (α i)) r) C := by
  obtain ⟨c, o⟩ := NormedField.exists_lt_norm ℚ_[ℓ] R
  filter_upwards [𝒮.readableOn_dir B j (algebraMap _ _ c) l] with C h α e b
  rw [← update_eq (α · / c) e fun _ _ => mul_div_cancel₀ _ (norm_pos_iff.1 (by linarith [norm_nonneg α]))]
  exact h.readable fun i => by rw [norm_algebraMap', norm_div]; exact div_le_one_of_le₀ (by linarith [norm_le_pi_norm α i]) (norm_nonneg _)

variable (o α) in
def Adapted (B E : GL (Fin n) ℚ_[ℓ]) : Prop := (∃ k ∈ Local.integral n, E = B * k) ∧ ∃ c ≠ 0, ∀ i, α i = c * E.1 i o

variable (o) in
theorem exists_adapted (z : α ≠ 0) (B) : ∃ E, Adapted α o B E := let ⟨k, m, h⟩ := exists_integral o B z; ⟨_, ⟨k, m, rfl⟩, h⟩

theorem Adapted.smul {B E} (h : Adapted α o B E) {c : ℚ_[ℓ]} (z : c ≠ 0) : Adapted (c • α) o B E :=
  ⟨h.1, let ⟨d, p, e⟩ := h.2; ⟨_, mul_ne_zero z p, by simp [e, mul_assoc]⟩⟩

theorem Adapted.ne {B E} (h : Adapted α o B E) : α ≠ 0 := fun z =>
  let ⟨_, p, e⟩ := h.2; E.det_ne_zero (Matrix.det_eq_zero_of_column_eq_zero o (by simpa [z, p] using e))

variable (r α) in
open Classical in
def farRank : ℝ := if h : ∃ j, α j ≠ 0 then 𝒮.rank T Y g fun l => dirTube (B l) (fun i => algebraMap _ _ (((α h.choose)⁻¹ • α) i)) (r l) else 0

variable {B} in
theorem farRank_congr {E : ι → GL (Fin n) ℚ_[ℓ]} (h : ∀ l, (B l)⁻¹ * E l ∈ Local.integral n) (r α) : 𝒮.farRank T Y g E r α = 𝒮.farRank T Y g B r α := by
  have this (l) : dirTube (E l) = dirTube (B l) := by simpa using dirTube_mul (B := B l) (h l)
  simp only [farRank, this]

variable [Finite ι] {B} (big : ∀ l, 1 ≤ r l)
include big

theorem rank_dir {E : ι → _} (e : α j = 1) (h : ∀ l, Adapted α o (B l) (E l)) :
    (𝒮.rank T Y g fun l => dirTube (B l) (fun i => algebraMap _ _ (α i)) (r l)) = 𝒮.rank T Y g fun l => farTube (E l).1 o (r l) := by
  apply le_antisymm <;> refine rank_le_rank (eventually_all.2 fun l => ?_) <;> obtain ⟨⟨k, m, f⟩, c, z, a⟩ := h l <;>
    filter_upwards [dirTube_finer z a (big l), 𝒮.readable_dir (B l) j (big l) ‖α‖, eventually_ge_atTop (max 2 (r l))] with C F R L <;>
    rw [show dirTube (E l) = _ from f ▸ dirTube_mul m] at F <;> replace L := (𝒮.readable_far (E l) o (one_pos.trans_le (big l))).mono L
  exacts [⟨R α e le_rfl, L, 1, by simp, fun s p => by simpa using (F s p).1⟩, ⟨L, R α e le_rfl, 1, by simp, fun s p => by simpa using (F s p).2⟩]

theorem farRank_eq {E : ι → _} (z : α ≠ 0) (h : ∀ l, Adapted α o (B l) (E l)) : 𝒮.farRank T Y g B r α = 𝒮.rank T Y g fun l => farTube (E l).1 o (r l) := by
  have e : ∃ j, α j ≠ 0 := ne_iff.1 z
  rw [farRank, dite_eq_left e]; exact 𝒮.rank_dir T Y g big (inv_mul_cancel₀ e.choose_spec) fun l => (h l).smul (inv_ne_zero e.choose_spec)

theorem farRank_chart (z : α j ≠ 0) : 𝒮.farRank T Y g B r α = 𝒮.rank T Y g fun l => dirTube (B l) (fun i => algebraMap _ _ (((α j)⁻¹ • α) i)) (r l) := by
  have p : α ≠ 0 := ne_iff.2 ⟨j, z⟩
  choose E h using fun l => exists_adapted j p (B l)
  rw [𝒮.farRank_eq T Y g big p h, 𝒮.rank_dir T Y g big (α := (α j)⁻¹ • α) (inv_mul_cancel₀ z) fun l => (h l).smul (inv_ne_zero z)]

theorem isOpen_farRank (s) : IsOpen {α | α ≠ 0 ∧ s < 𝒮.farRank T Y g B r α} := isOpen_iff_mem_nhds.2 fun α ⟨z, h⟩ => by
  obtain ⟨j, z⟩ : ∃ j, α j ≠ 0 := ne_iff.1 z
  have c : Tendsto (fun v : Fin n → ℚ_[ℓ] => (v j)⁻¹ • v) (𝓝 α) _ := (((continuous_apply j).tendsto α).inv₀ z).smul tendsto_id
  have ne := ((continuous_apply j).tendsto α).eventually_ne z
  have P (l) := one_pos.trans_le (big l)
  obtain ⟨C, R, L, p⟩ := ((eventually_all.2 fun l => 𝒮.readable_dir (B l) j (big l) (‖(α j)⁻¹ • α‖ + 1)).and
    ((eventually_all.2 fun l => eventually_log_act (B l).1 (P l)).and (eventually_forall_ge_atTop.2 ((eventually_ge_atTop 0).and
      (eventually_all.2 fun l => eventually_rpow_le (P l) (half_pos inv_p_pos)))))).exists
  rw [𝒮.farRank_chart T Y g big z] at h
  refine ((eventually_lt_rank (g' := fun _ => g) (U' := fun (v : Fin n → ℚ_[ℓ]) l => dirTube (B l) (fun i => algebraMap _ _ (((v j)⁻¹ • v) i)) (r l))
    (fun l => R l ((α j)⁻¹ • α) (inv_mul_cancel₀ z) (by simp)) ?_ (fun V m D => ?_) (p C le_rfl).1 h).and ne).mono
    fun v ⟨a, b⟩ => ⟨ne_iff.2 ⟨j, b⟩, by rwa [𝒮.farRank_chart T Y g big b]⟩
  · filter_upwards [ne, c.norm.eventually_le_const (lt_add_one _)] with v a b l using R l _ (inv_mul_cancel₀ a) b
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 c).eventually_le_const (p_rpow_pos (-D))] with v a l
  generalize (v j)⁻¹ • v = u, (α j)⁻¹ • α = w at a ⊢
  have C0 := (p C le_rfl).1
  refine Shift.covers (fun s ⟨s0, sD⟩ x I => ⟨fun i => (I.1 i).trans (by simpa [div_le_div_iff_of_pos_right (P l)]), fun i k => ?_⟩) m
  have X (i k) : ‖algebraMap _ ℂ_[ℓ] ((u - w) i) * log (x k)‖ ≤ (ℓ : ℝ) ^ (-s) := by
    have := L l s _ (fun i => log_le_of_apply (I.1 i) ((p _ (by linarith)).2 l).2) k
    rw [act_act_inv] at this
    grw [norm_mul, norm_algebraMap', norm_le_pi_norm, a, this, ← Real.rpow_add p_pos, p_rpow_le]; linarith [div_nonneg s0 (P l).le]
  exact le_of_eq_of_le (congrArg _ (by simp only [Pi.sub_apply, map_sub]; ring)) (add_le (sub_le (X i k) (X k i)) ((I.2 i k).trans (p_rpow_le.2 (by linarith))))

theorem dense_farRank (z : α ≠ 0) (h : s < 𝒮.farRank T Y g B r α) : Dense {α | α ≠ 0 ∧ s < 𝒮.farRank T Y g B r α} := by
  obtain ⟨j, z⟩ : ∃ j, α j ≠ 0 := ne_iff.1 z
  refine dense_closure.1 (((dense_compl_singleton (0 : ℚ_[ℓ])).preimage (isOpenMap_eval (X := fun _ => ℚ_[ℓ]) j)).mono fun v (y : v j ≠ 0) => ?_)
  refine Metric.mem_closure_iff.2 fun ε p => ?_
  rw [𝒮.farRank_chart T Y g big z] at h
  obtain ⟨t, st, h⟩ := exists_between h
  obtain ⟨c, o⟩ := NormedField.exists_lt_norm ℚ_[ℓ] (max ‖(α j)⁻¹ • α‖ ‖(v j)⁻¹ • v‖)
  rw [max_lt_iff] at o
  have c0 := (norm_nonneg _).trans_lt o.1
  have cz := norm_pos_iff.1 c0
  obtain ⟨e, e0, e1⟩ := NormedField.exists_norm_lt ℚ_[ℓ] (lt_min one_pos (div_pos p (norm_pos_iff.2 (mul_ne_zero y cz))))
  rw [lt_min_iff, lt_div_iff₀' (norm_pos_iff.2 (mul_ne_zero y cz))] at e1
  have inn {u : Fin n → ℚ_[ℓ]} (l : ‖u‖ < ‖c‖) (i) : ‖algebraMap _ Cl (u i / c)‖ < 1 := by rw [norm_algebraMap', norm_div, div_lt_one c0]; exact (norm_le_pi_norm u i).trans_lt l
  have q : 0 < (t - s) / 3 := by linarith
  obtain ⟨δ, d, Had⟩ := hadamard K (σ := σ) (η := fun _ => algebraMap _ Cl e) (inn o.1) (inn o.2) (fun _ => (norm_algebraMap' ..).trans_lt e1.1)
    (fun _ => (map_ne_zero _).2 (norm_pos_iff.1 e0)) q
  obtain ⟨C, R, C0⟩ := ((eventually_all.2 fun l => 𝒮.readableOn_dir (B l) j (algebraMap _ _ c) (big l)).and (eventually_ge_atTop 0)).exists
  obtain ⟨M, η, sl, up, lo⟩ := exists_models T Y g R C0
  obtain ⟨m, up, lo⟩ := ((up _ q).and (lo _ (fun i => (inn o.1 i).le) δ d t (by
    rwa [update_eq (α := (α j)⁻¹ • α) _ (inv_mul_cancel₀ z) fun _ _ => mul_div_cancel₀ _ cz]))).exists
  obtain ⟨D, l, sl⟩ := sl m
  choose u a I _ E using fun i => (sl (T.factor i) (T.site i, T.order i - η m)).2
  let P (i) : PolyMat σ (Fin n) _ _ := onFactor (fun b x => Fin (𝒮.dim (g (T.label b)) (T.degree b) (M m b).level x)) (T.factor i) fun x => (a i x).map (MvPolynomial.rename (↑))
  have ev (i) : (P i).eval = ((M m).mats · (η m) i) := funext fun w => (PolyMat.eval_onFactor ..).trans <| congrArg _ <| by
    refine .trans ?_ (E i w).symm; ext; simp [PolyMat.eval, MvPolynomial.eval_rename, comp_def]
  by_contra! N
  have := Had P Y (B := s + (t - s) / 3) m.cast_add_one_pos (fun i => PolyMat.IsInt.onFactor ((I i).imp fun 𝕜 H x u v d => ?_))
    (fun i w k => ev i ▸ (Model.slowAt sl (fun i => (k i).le) (fun i => (continuous_apply i).tendsto w) _ i).mono l) fun b => ?_
  · simp only [ev] at this; linarith [lo.trans this]
  · by_cases z : (MvPolynomial.rename Subtype.val (a i x u v)).coeff d = 0
    · exact z ▸ zero_mem 𝕜.int
    obtain ⟨d, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ z
    change (MvPolynomial.rename Subtype.val (a i x u v)).coeff _ ∈ _
    rw [MvPolynomial.coeff_rename_mapDomain _ Subtype.val_injective]; exact H ..
  have b1 (i) : ‖(b i : ℚ_[ℓ]) * e‖ ≤ ‖e‖ := by grw [norm_mul, (b i).2, one_mul]
  simp only [ev, Algebra.smul_def (b _ : ℚ_[ℓ]), ← map_mul, ← map_add]
  refine (up _ fun i => ?_).trans (add_le_add_left (not_lt.1 fun k => ?_) _)
  · rw [map_add]; exact add_le (inn o.2 i).le (by grw [norm_algebraMap', b1, e1.1])
  let w := v + update (fun i => v j * c * (b i * e)) j 0
  have wj : w j = v j := by simp [w]
  refine (N w ⟨ne_iff.2 ⟨j, wj ▸ y⟩, ?_⟩).not_gt ((dist_self_add_right ..).trans_lt ((pi_norm_lt_iff p).2 fun i => ?_))
  · rwa [𝒮.farRank_chart T Y g big (wj ▸ y), ← update_eq (α := (w j)⁻¹ • w) (c := c) (fun i => ((v j)⁻¹ • v) i / c + b i * e) (inv_mul_cancel₀ (wj ▸ y))
      fun i k => by simp [w, k]; field_simp]
  · rw [update_apply]; split; exacts [by simpa, by grw [norm_mul, b1]; exact e1.2]

end SteinbergForms.Local.Sections
