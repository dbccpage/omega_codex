import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.OneVariable.BaseChange

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MulOpposite DiscSeries
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries Matrix

variable {F E κ ι : Type} [VField F] [VField E] [Fintype κ] [Fintype ι] {s : ℝ} {K K' : RIdeal (𝒪 E)⟦X⟧} {p : κ → 𝒪 E} {b : κ → (𝒪 E)⟦X⟧} {f : (𝒪 E)⟦X⟧}

namespace DiscSeries

theorem exists_generator (h : IsBasisMod C K p b) : ∃ f, img f = K ∧ Division f p b := by
  classical
  obtain ⟨γ, W, l, r⟩ := exists_unit_row (a := padded h) (b := .replicateCol Unit (h.rem 1)) fun z =>
    let ⟨r, a, e⟩ := exists_padded_add h z; ⟨r, fun _ => a, funext fun i => by rw [← e i]; simp [Matrix.mulVec, dotProduct]⟩
  have e : Matrix.replicateCol Unit (h.rem 1) * γ.map (𝒪.ofConst E) = _ := (Matrix.vecMulVec_eq Unit _ fun i => 𝒪.ofConst E (γ () i)).symm
  exact ⟨_, generator_spec h (e ▸ l) (e ▸ r)⟩

theorem division (h : IsBasisMod C (img f) p b) : Division f p b := by
  obtain ⟨g, e, d⟩ := exists_generator h
  obtain ⟨⟨r, k⟩, q, rfl⟩ := img_eq_img.1 e
  have : q * r = 1 := d.cancel (by rw [← mul_assoc, ← k, mul_one])
  exact d.mul_unit (Series.isUnit_of_constantCoeff (.of_mul_eq_one (MvPowerSeries.constantCoeff r) (by rw [← map_mul, this, map_one])))

theorem mem_pi_img (i : ∀ m, p m * p m = p m) {y} : y ∈ Submodule.pi univ (fun m => img (p m)) ↔ ∀ m, p m * y m = y m := by simp [mem_img_idem (i _)]

theorem rk_pi_img (p : κ → 𝒪 E) : Rk (Submodule.pi univ fun m => img (p m)) ⊥ = .ofReal (∑ m, ‖(p m : E)‖) := by
  rw [← Submodule.pi_univ_bot, Gauge.pi, ENNReal.ofReal_sum_of_nonneg (by simp)]; simp

theorem range_rem {Z : Type} [Ring Z] {C : 𝒪 E →+* Z} {K b} (h : IsBasisMod C K p b) (y) :
    y ∈ Submodule.pi univ (fun m => img (p m)) ↔ ∃ f ∈ (⊤ : RIdeal _), h.rem f = y :=
  (mem_pi_img h.idem).trans ⟨fun k => ⟨∑ m, b m * C (y m), trivial, funext fun m => (h.rem_eq (r := y) (by simp) m).trans (k m)⟩, fun ⟨f, _, e⟩ => e ▸ h.idem_rem f⟩

theorem rk_basis {Z : Type} [Ring Z] {C : 𝒪 E →+* Z} {K b} (h : IsBasisMod C K p b) : Rk.along C ⊤ K = .ofReal (∑ m, ‖(p m : E)‖) :=
  (along_eq Rk h.rem (fun f a => funext (h.rem_mul f a)) (Y' := ⊥) (range_rem h) fun _ => h.rem_eq_zero.symm).trans (rk_pi_img p)

theorem exists_basis (j : (𝒪 E)⟦X⟧ →+ κ → 𝒪 E) (h : ∀ f a m, j (f * C a) m = j f m * a)
    (t : ∀ (f : ℕ → (𝒪 E)⟦X⟧) m, Tendsto (fun n => j (X ^ n * f n) m) atTop (𝓝 0)) (k : ∀ f, f ∈ K ↔ j f = 0) :
    ∃ (p : Fin ⌈(SRk ⊤ K).toReal⌉₊ → Const E) (b : _), IsBasisMod C K (fun m => 𝒪.ofConst E (p m)) b := by
  obtain ⟨Y, g, o⟩ : ∃ Y : Submodule (𝒪 E)ᵐᵒᵖ (κ → 𝒪 E), Y.FG ∧ ∀ y, y ∈ Y ↔ ∃ f ∈ (⊤ : RIdeal _), j f = y :=
    let ⟨φ, e⟩ := exists_square j h t
    ⟨Mx.img (.of fun m l => j ((𝒪.ofConst E).series (φ l)) m), fg_img _, fun y => ⟨fun ⟨r, e⟩ => ⟨_, trivial, (map_sum_C h _ r).trans e⟩, fun ⟨f, _, k⟩ => k ▸ e f⟩⟩
  have r : SRk ⊤ K = Rk Y ⊥ := along_eq Rk j (fun f a => funext (h f a)) o k
  set n := ⌈(SRk ⊤ K).toReal⌉₊
  obtain ⟨p, i, e⟩ := exists_idempotent (Const E) (r := (SRk ⊤ K).toReal / n) (by positivity) (div_le_one_of_le₀ (Nat.le_ceil _) (by simp))
  replace i : 𝒪.ofConst E p * 𝒪.ofConst E p = 𝒪.ofConst E p := by rw [← map_mul, i]
  let P := Submodule.pi univ fun _ : Fin n => img (𝒪.ofConst E p)
  have := IsLat.of_fg g
  have : IsLat (𝒪 E) P := IsLat.of_fg (Submodule.fg_pi fun _ => Submodule.fg_span_singleton _)
  obtain ⟨u⟩ := IsLat.nonempty_equiv (A := 𝒪 E) (M := Y) (N := P) (by
    rw [Gauge.top_bot_subtype, Gauge.top_bot_subtype, rk_pi_img]
    simp only [𝒪.coe_ofConst, Const.rank_coe, e, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel_of_imp' fun z => le_antisymm (z ▸ Nat.le_ceil _) (by simp), r]; simp)
  let l : (𝒪 E)⟦X⟧ →+ Fin n → 𝒪 E := (P.subtype ∘ₗ u.toLinearMap).toAddMonoidHom.comp (j.codRestrict Y fun f => (o _).2 ⟨f, trivial, rfl⟩)
  have mul (f a) : l (f * C a) = op a • l f := (congrArg _ (Subtype.ext (funext (h f a)))).trans ((P.subtype ∘ₗ u.toLinearMap).map_smul (op a) _)
  have ker (f) : f ∈ K ↔ l f = 0 := by simp [k, l, Subtype.ext_iff (a2 := (0 : Y))]
  have (m : Fin n) : ∃ f, l f = Pi.single m (𝒪.ofConst E p) := by
    obtain ⟨⟨y, a⟩, e⟩ := u.surjective ⟨Pi.single m (𝒪.ofConst E p), Submodule.le_comap_single_pi (fun _ => img _) (self_mem_img _)⟩
    obtain ⟨f, -, rfl⟩ := (o y).1 a
    exact ⟨f, congrArg Subtype.val e⟩
  choose b e using this
  have sum (r : Fin n → 𝒪 E) : l (∑ m, b m * C (𝒪.ofConst E p) * C (r m)) = (𝒪.ofConst E p * r ·) := funext fun m => by simp [mul, e, Pi.single_apply, i]
  refine ⟨fun _ => p, fun m => b m * C (𝒪.ofConst E p), fun _ => i, fun _ => by rw [mul_assoc, ← map_mul, i], fun f => ⟨l f, ?_⟩,
    fun r m => congrFun ((sum r).symm.trans ((ker _).1 m))⟩
  rw [ker, map_sub, sum, sub_eq_zero]
  exact (funext ((mem_pi_img fun _ => i).1 (u _).2)).symm

theorem colattice_of_map (j : (𝒪 E)⟦X⟧ →+ κ → 𝒪 E) (h : ∀ f a m, j (f * C a) m = j f m * a)
    (t : ∀ (f : ℕ → (𝒪 E)⟦X⟧) m, Tendsto (fun n => j (X ^ n * f n) m) atTop (𝓝 0)) (k : ∀ f, f ∈ K ↔ j f = 0) : Colattice K :=
  let ⟨_, _, e⟩ := exists_basis j h t k; ⟨_, _, _, e⟩

theorem exists_const [VComplete E] {p : κ → Const E} (h : IsBasisMod C K (fun m => 𝒪.ofConst E (p m)) b) :
    ∃ b : κ → (Const E)⟦X⟧, IsBasisMod C K (fun m => 𝒪.ofConst E (p m)) fun m => (𝒪.ofConst E).series (b m) := by
  classical
  obtain ⟨φ, o⟩ := exists_square h.rem h.rem_mul (tendsto_rem h tendsto_id)
  obtain ⟨γ, W, l, r⟩ := exists_unit_row (a := .diagonal fun m => 1 - 𝒪.ofConst E (p m)) (b := .of fun m l => h.rem ((𝒪.ofConst E).series (φ l)) m) fun z =>
    let ⟨y, e⟩ := Mx.mem_img.1 (o (∑ m, b m * C (z m)))
    ⟨z, y, funext fun m => by rw [e, Pi.add_apply, rem_sum, Matrix.mulVec_diagonal]; simp [sub_mul]⟩
  obtain ⟨ψ, U, l, r, e⟩ : ∃ (ψ : κ → (Const E)⟦X⟧) (U : Matrix κ κ (𝒪 E)), W * U = 1 ∧ U * W = 1 ∧
      ∀ x m, (U *ᵥ x) m = (1 - 𝒪.ofConst E (p m)) * x m + h.rem (∑ l, (𝒪.ofConst E).series (ψ l) * C (x l)) m :=
    ⟨fun m => ∑ l, φ l * C (γ l m), _, l, r, fun x m => by
      rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]⟩
  have i (m) : (1 - 𝒪.ofConst E (p m)) * 𝒪.ofConst E (p m) = 0 := by simp [sub_mul, h.idem]
  have k (x : κ → 𝒪 E) : h.rem (∑ l, (𝒪.ofConst E).series (ψ l * C (p l)) * C (x l)) = U *ᵥ fun m => 𝒪.ofConst E (p m) * x m :=
    funext fun m => by simp [e, ← mul_assoc, i]
  refine ⟨fun m => ψ m * C (p m), h.idem, fun m => ?_, fun f => ⟨W *ᵥ h.rem f, h.rem_eq_zero.1 ?_⟩, fun x m => ?_⟩
  · rw [map_mul, NHom.series_C₁, mul_assoc, ← map_mul, h.idem]
  · have (m : κ) : 𝒪.ofConst E (p m) * (W *ᵥ h.rem f) m = (W *ᵥ h.rem f) m := by
      have a := e (W *ᵥ h.rem f) m
      rw [Matrix.mulVec_mulVec, r, Matrix.one_mulVec] at a
      have c := congrArg (𝒪.ofConst E (p m) * ·) a
      simp only [mul_add, h.idem_rem, ← mul_assoc, mul_sub, mul_one, h.idem, sub_self, zero_mul, zero_add] at c
      rw [← c, right_eq_add, sub_mul, one_mul, sub_eq_zero] at a; exact a.symm
    rw [map_sub, k]; simp [this, r]
  · simpa [l, funext_iff] using congrArg W.mulVec ((k x).symm.trans (h.rem_eq_zero.2 m))

theorem le_v_rem (h : IsBasisMod C K p b) (d : f ∈ deep s) (m) : s ≤ v (h.rem f m : E) := by
  refine le_v_of_forall_lt fun r l => ?_
  obtain o | o := le_total r 0
  · exact le_v_of_le (s := 0) (𝒪.v_nonneg _) o
  obtain ⟨c, w⟩ := Levels.exists_near (E := E) o l
  choose q _ e using fun n => Levels.exists_quotient w (d (.single () n)) le_rfl
  rw [show f = .mk q * C c from PowerSeries.ext fun n => by rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, e]; rfl, h.rem_mul]
  exact w.le.trans (v_le_mul_left (𝒪.v_nonneg _) _)

theorem mul_mem_deep_left {g : MvPowerSeries ι (𝒪 E)} (h : g ∈ deep s) (f) : f * g ∈ deep s := fun m => by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact Finset.sum_induction _ (fun a : 𝒪 E => s ≤ v (a : E)) (fun _ _ => le_v_add) (by simp) fun _ _ => (h _).trans (v_le_mul_left (𝒪.v_nonneg _) _)

theorem C_mem_deep {a : 𝒪 E} (h : s ≤ v (a : E)) : (MvPowerSeries.C a : MvPowerSeries ι _) ∈ deep s := fun m => by
  classical
  rw [MvPowerSeries.coeff_C]; split <;> simp [h]

end DiscSeries

theorem IsBasisMod.mem_sup_deep_iff (B : IsBasisMod C K p b) : f ∈ K ⊔ deep s ↔ ∀ m, s ≤ v (B.rem f m : E) := by
  rw [Submodule.mem_sup]
  refine ⟨?_, fun h => ⟨_, B.sub_rem f, _, sum_mem fun m _ => mul_mem_deep_left (C_mem_deep (h m)) _, sub_add_cancel ..⟩⟩
  rintro ⟨f, h, g, k, rfl⟩
  simpa [B.rem_eq_zero.2 h] using le_v_rem B k

section
variable [VComplete E]

theorem IsBasisMod.division_at {E' : Type} [VField E'] [VComplete E'] (B : IsBasisMod C (img f) p b) (x : 𝒪 E →ᵣ 𝒪 E') (d : x.depth ≠ 0) :
    Division (x.series f) (fun m => x (p m)) fun m => x.series (b m) := division_map (division B) x.toRingHom (x.continuous_depth d)

theorem Colattice.exists_division (h : Colattice K) : ∃ (f : (𝒪 E)⟦X⟧) (m : ℕ) (p : Fin m → Const E) (b : Fin m → (Const E)⟦X⟧),
    img f = K ∧ m = ⌈(SRk ⊤ K).toReal⌉₊ ∧ Division f (fun i => 𝒪.ofConst E (p i)) fun i => (𝒪.ofConst E).series (b i) := by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨p, _, k⟩ := exists_basis h.rem h.rem_mul (tendsto_rem h tendsto_id) fun _ => h.rem_eq_zero.symm
  obtain ⟨b, k⟩ := DiscSeries.exists_const k
  exact (exists_generator k).imp fun f d => ⟨_, p, b, d.1, rfl, d.2⟩

theorem Colattice.inf (h : Colattice K) (k : Colattice K') : Colattice (K ⊓ K') := by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨_, _, _, k⟩ := k
  exact colattice_of_map (.mk' (fun f => Sum.elim (h.rem f) (k.rem f)) (by simp [Sum.elim_add_add])) (by simp)
    (fun f => Sum.rec (tendsto_rem h tendsto_id f) (tendsto_rem k tendsto_id f)) (by simp [← h.rem_eq_zero, ← k.rem_eq_zero, funext_iff])

theorem Colattice.colon (h : Colattice K) (f) : Colattice (RIdeal.colon K f) := by
  obtain ⟨_, _, _, h⟩ := h
  refine colattice_of_map (h.rem.comp (.mulLeft f)) (by simp [← mul_assoc]) (fun g m => ?_) fun _ => h.rem_eq_zero.symm
  simpa [(PowerSeries.commute_X_pow f _).left_comm] using tendsto_rem h tendsto_id (f * g ·) m

theorem Colattice.levelClosed (h : Colattice K) : LevelClosed K := let ⟨_, _, _, h⟩ := h; (firm_of_isBasisMod h).levelClosed

end

namespace SeriesSpace.IsKernel

variable {T : SeriesSpace F} {K K' : RIdeal (𝒪 F)⟦X⟧} {e : Const F →ᵣ 𝒪 E}

theorem colattice (h : T.IsKernel K) : Colattice K := h.lattice

variable [VComplete F] [VComplete E]

theorem inf (h : T.IsKernel K) (k : T.IsKernel K') : T.IsKernel (K ⊓ K') :=
  ⟨(QuaternionForms.lies_pair h.lies k.lies).of (by simp +contextual), fun a => RIdeal.mem_stab_inf (h.stable a) (k.stable a), h.colattice.inf k.colattice⟩

theorem exists_section (h : T.IsKernel K) : ∃ (f : (𝒪 F)⟦X⟧) (m : ℕ) (p : Fin m → Const F) (b : Fin m → (Const F)⟦X⟧),
    Lies (range (T.frames 0)) (f, p, b) ∧ img f = K ∧ IsBasisMod C K (fun i => 𝒪.ofConst F (p i)) fun i => (𝒪.ofConst F).series (b i) := by
  obtain ⟨f, m, p, b, rfl, -, d⟩ := h.colattice.exists_division
  obtain ⟨g, o, l⟩ := T.exists_lies_frames_zero (f, p, b)
  have := d.smul (by simp) g
  rw [h.lies.fixed o] at this
  exact ⟨g • f, m, g • p, g • b, l, by simpa using h.lies.fixed o, by simpa [Pi.smul_def] using this⟩

theorem exists_img (h : T.IsKernel K) : ∃ f, img f = K ∧ Lies (range (T.frames 0)) f :=
  let ⟨f, _, _, _, l, e, _⟩ := h.exists_section; ⟨f, e, (lies_prod.1 l).1⟩

theorem exists_division (h : T.IsKernel K) : ∃ (f : (𝒪 F)⟦X⟧) (m : ℕ) (p : Fin m → Const F) (b : Fin m → (Const F)⟦X⟧),
    Lies (range (T.frames 0)) (f, p, b) ∧ img f = K ∧ SRk ⊤ K = .ofReal (∑ i, ‖p i‖) ∧
      ∀ (E : Type) [VField E] [VComplete E] (e : Const F →ᵣ 𝒪 E) (x : Point e), x.depth ≠ 0 →
        Division (x.hom.series f) (fun i => e (p i)) fun i => e.series (b i) := by
  obtain ⟨f, m, p, b, l, rfl, B⟩ := h.exists_section
  exact ⟨f, m, p, b, l, rfl, rk_basis B, fun E _ _ e x d => by simpa using B.division_at x.hom d⟩

theorem levelClosed (h : T.IsKernel K) {x : Point e} (d : x.depth ≠ 0) : LevelClosed (RIdeal.push x.hom.series K) := by
  obtain ⟨f, m, p, b, -, rfl, B⟩ := h.exists_section
  simpa using (firm_of_isBasisMod (B.division_at x.hom d).toIsBasisMod).levelClosed

end SeriesSpace.IsKernel
end QuaternionForms
