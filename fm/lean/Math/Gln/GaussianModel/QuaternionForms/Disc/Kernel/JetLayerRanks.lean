import Gln.GaussianModel.QuaternionForms.Disc.Kernel.SeveralVariables
import Gln.GaussianModel.QuaternionForms.Disc.Kernel.AgreementSubfield

noncomputable section
namespace QuaternionForms.DiscKernel
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries Pointwise

variable {F D : Type} [VField F] {I J Y Y' : RIdeal (𝒪 F)⟦X⟧} {z w : (𝒪 F)⟦X⟧} {x : 𝒪 F →+* (𝒪 F)⟦X⟧} {ε : ℝ}

theorem smul_le (h : w ∈ I.stab) : w • I ≤ I := RIdeal.smul_le.2 h

theorem rk_add : SRk ((z + w) • I) J ≤ SRk (z • I) J + SRk (w • I) J :=
  (SRk.mono_left (RIdeal.smul_le.2 fun f m =>
    add_mul z w f ▸ Submodule.add_mem_sup (RIdeal.mul_mem_smul z m) (RIdeal.mul_mem_smul w m))).trans (SRk.sup_le_add ..)

theorem rk_left (h : w ∈ J.stab) : SRk (w • I) J ≤ SRk I J := (SRk.anti_right (smul_le h)).trans (SRk.smul_le ..)

theorem rk_mul {w'} (h : w ∈ J.stab) (k : w' ∈ I.stab) : SRk ((w * z * w') • I) J ≤ SRk (z • I) J := by
  rw [mul_smul, mul_smul]; exact (rk_left h).trans (SRk.mono_left (smul_mono_right z (smul_le k)))

theorem Lat.exists_mul_mem (h : Lat J) (m : z ∈ I) (p : 0 ≤ ε) (l : SRk I J ≤ .ofReal ε) : ∃ t : 𝒪 F, ‖((1 - t : 𝒪 F) : F)‖ ≤ ε ∧ z * C t ∈ J := by
  obtain ⟨_, _, b, B⟩ := h
  obtain ⟨t, i, e⟩ := saturated_iff_img.1 (Gauge.Closed.comap (saturated B) (Levels.gen (B.rem z)))
  rw [← Gauge.sup_self, along_eq B _ le_sup_right le_rfl] at l
  have l := (Rk.mono_left ((Submodule.span_singleton_le_iff_mem _ _).2 (rem_mem B m))).trans l
  rw [Levels.gauge_span, e, Rk_top_img, ← rkOf_one_sub i, ENNReal.ofReal_le_ofReal_iff p] at l
  have k := e.ge (self_mem_img t)
  rw [Submodule.mem_comap, Submodule.mem_comap, Levels.gen_apply, sec_smul] at k
  exact ⟨t, l, by simpa [sub_mul, sec_apply] using add_mem (RIdeal.mul_mem (B.sub_rem z) (C t)) k⟩

theorem rk_hom (i : ∀ a, x a ∈ I.stab) (j : ∀ a, x a ∈ J.stab) (a : 𝒪 F) : SRk (x a • I) J ≤ .ofReal (2 * ‖(a : F)‖) * SRk I J := by
  obtain rfl | ne := eq_or_ne a 0; · exact (SRk.eq_zero (RIdeal.smul_le.2 (by simp))).trans_le bot_le
  obtain ⟨f, hf, r, q⟩ := Bezout.exists_support a
  obtain ⟨u, e, he, r', c⟩ := 𝒪.exists_conj_const hf
  have r : ‖e‖ = ‖(a : F)‖ := r'.trans r
  have p : 0 < ‖e‖ := r ▸ norm_pos_iff.2 fun h => ne (𝒪.ext h)
  obtain ⟨n, l, g⟩ : ∃ n : ℕ, n * ‖e‖ ≤ 1 ∧ 1 ≤ 2 * ‖e‖ * n := by
    have h := (div_lt_iff₀ p).1 (Nat.lt_floor_add_one (1 / ‖e‖))
    have k : (1 : ℝ) ≤ ⌊1 / ‖e‖⌋₊ := by exact_mod_cast Nat.floor_pos.2 ((one_le_div p).2 (rank_le_one e))
    exact ⟨_, (le_div_iff₀ p).1 (Nat.floor_le (by positivity)), by nlinarith⟩
  let P := (Mx.exists_packing (Fin n) he (by simpa)).choose.map (𝒪.ofConst F)
  have (s : Finset (Fin n)) : ∃ Y ≤ I, (∀ m ∉ s, x (P.proj m) • Y ≤ J) ∧ s.card * SRk (x (𝒪.ofConst F e) • I) J ≤ SRk Y J := by
    induction s using Finset.induction with
    | empty => exact ⟨⊥, by simp⟩
    | insert m s o h =>
      obtain ⟨Y, l, k, h⟩ := h
      refine ⟨Y ⊔ x (P.inj m) • I, sup_le l (smul_le (i _)), fun m' o' => ?_, ?_⟩
      · rw [Finset.mem_insert, not_or] at o'
        rw [Submodule.smul_sup', smul_smul, ← map_mul, P.proj_inj_of_ne o'.1]; exact sup_le (k _ o'.2) (RIdeal.smul_le.2 (by simp))
      rw [Finset.card_insert_of_notMem o, Nat.cast_succ, add_one_mul, Gauge.sup_left]
      refine add_le_add h (le_trans ?_ (SRk.smul_le (x (P.proj m)) ..))
      rw [Submodule.smul_sup', smul_smul, ← map_mul, P.proj_inj]; exact SRk.anti_right (sup_le (k m o) (smul_le (j _)))
  obtain ⟨Y, l, -, h⟩ := this .univ
  have : x a = x u * x (𝒪.ofConst F e) * x (↑u⁻¹ * a) := by simp only [← map_mul, ← c]; simp [mul_assoc, q]
  grw [this, rk_mul (j _) (i _), ← SRk.mono_left (Y := J) l, ← h, ← mul_assoc, ← r]
  exact le_mul_of_one_le_left' (by simpa [ENNReal.ofReal_mul' n.cast_nonneg] using ENNReal.ofReal_le_ofReal g)

theorem rk_unit (f : SRk ⊤ J ≠ ∞) (j : ∀ a, x a ∈ J.stab) (h : ∀ a : 𝒪 F, len (a : F) ≠ ∞ → SLen ⊤ (J ⊔ img (x a)) ≠ ∞) {d : 𝒪 F} (u : IsUnit (d : F)) (Y) :
    SRk (x d • Y) J = SRk Y J := by
  have z : SRk ⊤ (J ⊔ img (x d)) = 0 := by
    have t := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))) (.inr f)
    refine bot_unique ((ge_of_tendsto t (eventually_nhdsWithin_of_forall fun ε p => ?_)).trans (by simp))
    obtain ⟨b, l, n⟩ := VField.isValuation.dense.exists_dist_lt (Ring.inverse (d : F)) (half_pos p)
    obtain ⟨s, -, l⟩ := EReal.lt_iff_exists_real_btwn.1 l
    obtain ⟨w, k⟩ := Levels.exists_near F (abs_nonneg s) (lt_add_one _)
    let q : 𝒪 F := .mk (b * w) (le_trans (by exact_mod_cast add_abs_nonneg s) (le_v_mul l.le k.le))
    have z : SRk ⊤ (J ⊔ img (x w)) = 0 := by_contra fun c => h w (ne_top_of_le_ne_top (by simp) k.len_le) (Len_eq_top c)
    have m : J ⊔ img (x w) ≤ J ⊔ img (x d) ⊔ x (w - d * q) • ⊤ := sup_le (le_sup_of_le_left le_sup_left) (img_le.2 (Submodule.mem_sup.2
      ⟨x d * x q, Submodule.mem_sup_right (by simp), _, RIdeal.mul_mem_smul _ (b := 1) trivial, by simp⟩))
    grw [SRk.triangle _ (J ⊔ img (x w)), z, zero_add, m, Gauge.self_sup, SRk.anti_right le_sup_left, rk_hom (by simp) j]
    have : ((w - d * q : 𝒪 F) : F) = d * (Ring.inverse (d : F) - b) * w := by simp [q, mul_sub, sub_mul, Ring.mul_inverse_cancel _ u, mul_assoc]
    gcongr
    grw [this, rank_mul_le_left, rank_mul_le_right, ← dist_eq_norm, id]; linarith
  have k : SRk (J.colon (x d)) J = 0 := by
    have a := SRk.add_of_le (le_top (a := J ⊔ img (x d))) le_sup_left
    have b := SRk.add_of_le le_top (RIdeal.mem_stab_iff_le.1 (j d))
    rw [z, zero_add, Gauge.self_sup, Gauge.img_left] at a
    exact (ENNReal.add_right_inj f).1 (by rwa [a, ← add_zero (SRk ⊤ J), add_right_comm, add_zero] at b)
  refine (rk_left (j d)).antisymm ?_
  simpa [k, Gauge.smul_left] using SRk.triangle Y (J.colon (x d)) J

variable [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D} (Δ : PreDisc S) (σ : D)

def outer : Frame := (exists_frame Δ.frames).choose

theorem outer_apart {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] (z : γ) : fresh (outer Δ) 0 z ⫫ Δ.frames :=
  (exists_frame Δ.frames).choose_spec.of_frame (fresh_apart ..)

def atX : 𝒪 F →+* (𝒪 F)⟦X⟧ := (Δ.actOver (𝒪.ofConst F)).toRingHom.comp (freshHom (outer Δ) 0)

def atY : 𝒪 F →+* (𝒪 F)⟦X⟧ := C.comp ((S.int σ).toRingHom.comp (freshHom (outer Δ) 0))

theorem atX_apply (a) : atX Δ a = Δ.actOver (𝒪.ofConst F) (fresh (outer Δ) 0 a) := rfl
theorem atY_apply (a) : atY Δ σ a = C (S.int σ (fresh (outer Δ) 0 a)) := rfl

theorem C_stab (P) {a : 𝒪 F} (h : a ⫫ Δ.frames 0) : C a ∈ (Δ.K P).stab := by
  obtain ⟨f, e, l⟩ := (Δ.isKernel P).exists_img
  exact e ▸ (Series.C_apart₁ (l.of_frame h)).comm.mem_stab

theorem atX_stab (P a) : atX Δ a ∈ (Δ.K P).stab := (Δ.isKernel P).stable (Δ.apart_frame (outer_apart Δ a))
theorem atY_stab (P a) : atY Δ σ a ∈ (Δ.K P).stab := C_stab Δ P ((S.int σ).apart (Δ.apart_frames (outer_apart Δ a) 0))

omit [VComplete F] in
theorem len_fresh (f) (a : 𝒪 F) : len ((fresh f 0 a : 𝒪 F) : F) = len (a : F) := by obtain ⟨g, e⟩ := exists_fresh_eq f 0 a; simp [e]

theorem rk_atX (P) {d : 𝒪 F} (u : IsUnit (d : F)) (Y) : SRk (atX Δ d • Y) (Δ.K P) = SRk Y (Δ.K P) := by
  refine rk_unit (by simp [Δ.rk_K]) (atX_stab Δ P) (fun a h => ?_) u Y
  have o := outer_apart Δ a
  rw [atX_apply, ← Δ.pair_fst (Δ.apart_frames o 0), Δ.len_eq P (NHom.apart _ o)]
  have := P.lintegral_adj fun _ => len (a : F)
  simp only [ConfigurationRing.lift_var, Matrix.cons_val_zero, Scaling.move_hom, Point.id_hom, NHom.id_comp, S.coe_int, S.len_apply, len_fresh, ← this, lintegral_const]
  finiteness

theorem rk_atY (P) {d : 𝒪 F} (u : IsUnit (d : F)) (Y) : SRk (atY Δ σ d • Y) (Δ.K P) = SRk Y (Δ.K P) := by
  refine rk_unit (by simp [Δ.rk_K]) (atY_stab Δ σ P) (fun a h => ?_) u Y
  have o := (S.int σ).apart (outer_apart Δ a)
  rw [atY_apply, ← Δ.pair_snd (Δ.apart_frames o 0), Δ.len_eq P (NHom.apart _ o)]
  simp only [ConfigurationRing.lift_var, Matrix.cons_val_one, Matrix.cons_val_zero, Point.id_hom, NHom.id_apply, S.coe_int, S.len_apply, len_fresh, lintegral_const]
  finiteness

def Slight (ε : ℝ) (z : (𝒪 F)⟦X⟧) : Prop := 0 ≤ ε ∧ ∀ᶠ β in Profile.thin σ, ∀ B, SRk (z • Δ.K B) (Δ.K (B + β)) ≤ .ofReal ε * .ofReal β.mass

theorem rk_K_add (B β : Profile D) : SRk (Δ.K B) (Δ.K (B + β)) = .ofReal β.mass := by
  simpa using rk_layer Δ (x := .id F) (by simp [Point.depth]) (le_self_add (a := B) (b := β))

theorem sizes : Sizes (atX Δ) (atY Δ σ) (Slight Δ σ) where
  mono h l := ⟨h.1.trans l, h.2.mono fun β k B => (k B).trans (by gcongr)⟩
  add h k := ⟨add_nonneg h.1 k.1, (h.2.and k.2).mono fun β m B => by grw [rk_add, m.1, m.2, ENNReal.ofReal_add h.1 k.1, add_mul]⟩
  mul h a b := ⟨h.1, h.2.mono fun β k B => (rk_mul (atX_stab Δ _ _) (atY_stab Δ σ _ _)).trans (k B)⟩
  left a := ⟨by positivity, .of_forall fun β B => rk_K_add Δ B β ▸ rk_hom (atX_stab Δ _) (atX_stab Δ _) a⟩
  right a := ⟨by positivity, .of_forall fun β B => rk_K_add Δ B β ▸ rk_hom (atY_stab Δ σ _) (atY_stab Δ σ _) a⟩
  cancel {ε e f d b t u} p q h := ⟨h.1, h.2.mono fun β k B => by
    have s : atX Δ b * atY Δ σ t - atX Δ d * atY Δ σ u ∈ (Δ.K (B + β)).stab :=
      sub_mem (mul_mem (atX_stab Δ _ _) (atY_stab Δ σ _ _)) (mul_mem (atX_stab Δ _ _) (atY_stab Δ σ _ _))
    generalize atX Δ b * atY Δ σ t - atX Δ d * atY Δ σ u = z at *
    have a := SRk.add_of_le (sup_le (smul_le (atY_stab Δ σ B f)) (Δ.anti (le_self_add (b := β)))) le_sup_right
    rw [Gauge.sup_self, rk_atY Δ σ _ q, rk_K_add] at a
    have a := (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (a.trans (zero_add _).symm)
    grw [← k B, mul_smul, mul_smul, rk_atX Δ _ p, SRk.triangle _ (z • (atY Δ σ f • Δ.K B ⊔ Δ.K (B + β))), SRk.smul_le z, a, zero_add, Submodule.smul_sup',
      Gauge.sup_le_add, SRk.eq_zero (smul_le s), add_zero]⟩

end QuaternionForms.DiscKernel
