import Gln.GaussianModel.QuaternionForms.ModularCurves.CuspForms.AtkinLehnerCosets

noncomputable section
namespace QuaternionForms.Modular.Forms
open CongruenceSubgroup Filter
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Manifold Topology

variable {N M Q p q : ℕ} {A B W : Mat} {f g : ℍ → ℂ}

def gl (A : Mat) : GL (Fin 2) ℝ := if h : A.det = 0 then 1 else .mkOfDetNeZero (A.map (↑)) (by rwa [← Int.cast_det, Int.cast_ne_zero])

theorem gl_apply (h : 0 < A.det) (i j) : gl A i j = A i j := by simp [gl, h.ne']

theorem det_gl (h : 0 < A.det) : (gl A).1.det = A.det := by simp [Matrix.det_fin_two, gl_apply h]

theorem det_mul_pos (hA : 0 < A.det) (hB : 0 < B.det) : 0 < (A * B).det := by rw [Matrix.det_mul]; positivity

theorem gl_mul (hA : 0 < A.det) (hB : 0 < B.det) : gl (A * B) = gl A * gl B := by
  ext; simp [gl_apply (det_mul_pos hA hB), Matrix.mul_apply, gl_apply hA, gl_apply hB]

theorem gl_coe (γ : SL(2, ℤ)) : gl γ.1 = Matrix.SpecialLinearGroup.mapGL ℝ γ := by ext; simp [gl_apply]

def den (A : Mat) (τ : ℍ) : ℂ := A 1 0 * τ + A 1 1

theorem denom_gl (h : 0 < A.det) (τ : ℍ) : denom (gl A) τ = den A τ := by simp [denom, den, gl_apply h]

theorem den_ne (h : 0 < A.det) (τ : ℍ) : den A τ ≠ 0 := denom_gl h τ ▸ denom_ne_zero _ τ

theorem coe_act (h : 0 < A.det) (τ : ℍ) : ((gl A • τ : ℍ) : ℂ) = (A 0 0 * τ + A 0 1) / den A τ := by
  rw [coe_smul_of_det_pos (by simpa [det_gl h]), denom_gl h]
  simp [num, gl_apply h]

def sl (A : Mat) : Module.End ℂ (ℍ → ℂ) where
  toFun f τ := f (gl A • τ) * (A.det / den A τ ^ 2)
  map_add' _ _ := by ext; simp [add_mul]
  map_smul' _ _ := by ext; simp [mul_assoc]

theorem sl_apply (τ : ℍ) : sl A f τ = f (gl A • τ) * (A.det / den A τ ^ 2) := rfl

theorem sl_eq (h : 0 < A.det) : sl A f = f ∣[(2 : ℤ)] gl A := by
  ext
  simp [sl_apply, ModularForm.slash_apply, σ, det_gl h, h, denom_gl h, abs_of_pos, div_eq_mul_inv, mul_assoc, zpow_ofNat]

theorem sl_mul (hA : 0 < A.det) (hB : 0 < B.det) : sl (A * B) f = sl B (sl A f) := by
  rw [sl_eq hA, sl_eq hB, sl_eq (det_mul_pos hA hB), gl_mul hA hB, SlashAction.slash_mul]

theorem IsAtkinLehnerMatrix.pos (h : IsAtkinLehnerMatrix N Q W) (hQ : 0 < Q := by simp) : 0 < W.det := by simpa [h.det]

theorem hecke_pos (hq : q.Prime) (i) : 0 < (heckeMatrix q i).det := by simp [hq.pos]

def tame : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | MDiff f ∧ ∃ C, ∀ τ : ℍ, τ.im * ‖f τ‖ ≤ C}
  zero_mem' := ⟨mdifferentiable_const, 0, by simp⟩
  add_mem' := fun ⟨h, C, hC⟩ ⟨k, D, hD⟩ => ⟨h.add k, C + D, fun τ => by grw [Pi.add_apply, norm_add_le, mul_add, hC, hD]⟩
  smul_mem' := fun c _ ⟨h, C, hC⟩ => ⟨h.const_smul c, ‖c‖ * C, fun τ => by grw [Pi.smul_apply, norm_smul, mul_left_comm, hC]⟩

theorem sl_tame (hf : f ∈ tame) (h : 0 < A.det) : sl A f ∈ tame := by
  refine ⟨sl_eq h ▸ hf.1.slash _ _, hf.2.imp fun C hC τ => le_of_eq_of_le ?_ (hC (gl A • τ))⟩
  simp [im_smul_eq_div_normSq, sl_apply, det_gl h, denom_gl h, Complex.normSq_eq_norm_sq]
  ring

theorem tame_zero (hf : f ∈ tame) : IsZeroAtImInfty f :=
  let ⟨C, hC⟩ := hf.2
  squeeze_zero_norm (fun τ => (le_div_iff₀' τ.im_pos).2 (hC τ)) ((tendsto_const_nhds (x := C)).div_atTop tendsto_comap)

def cusp (N : ℕ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | f ∈ tame ∧ ∀ γ, IsAtkinLehnerMatrix N 1 γ → sl γ f = f}
  zero_mem' := by simp
  add_mem' h k := ⟨add_mem h.1 k.1, fun γ hγ => by rw [map_add, h.2 γ hγ, k.2 γ hγ]⟩
  smul_mem' c _ h := ⟨tame.smul_mem c h.1, fun γ hγ => by rw [map_smul, h.2 γ hγ]⟩

theorem cusp_mono (h : M ∣ N) : cusp M ≤ cusp N := fun _ hf =>
  ⟨hf.1, fun γ hγ => hf.2 γ (.of_det hγ.det ((Int.natCast_dvd_natCast.2 h).trans hγ.c))⟩

def toCuspForm [NeZero N] (hf : f ∈ cusp N) : CuspForm (Gamma0 N) 2 where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨γ, h, rfl⟩
    rw [← gl_coe, ← sl_eq (by simp), hf.2 _ (.of_det γ.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 h)))]
  holo' := hf.1.1
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    refine (OnePoint.isZeroAt_iff_forall_SL2Z hc).2 fun γ _ => ?_
    have := tame_zero (sl_tame hf.1 (A := γ.1) (by simp))
    rwa [sl_eq (by simp), gl_coe] at this

theorem cusp_one (hf : f ∈ cusp 1) : f = 0 := by
  have e : ((Gamma0 1 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
    rw [show Gamma0 1 = ⊤ from top_unique fun _ _ => Gamma0_mem.2 (Subsingleton.elim _ _), MonoidHom.range_eq_map]
  have h := rank_zero_iff_forall_zero.1 (CuspForm.rank_eq_zero_of_weight_lt_twelve (k := 2) (by simp))
  have k : ∀ F : CuspForm 𝒮ℒ 2, ⇑F = 0 := fun F => congrArg _ (h F)
  rw [← e] at k
  exact k (toCuspForm hf)

def hecke (N q : ℕ) : Module.End ℂ (ℍ → ℂ) := ∑ i ∈ cosets N q, sl (heckeMatrix q i)

theorem hecke_apply : hecke N q f = ∑ i ∈ cosets N q, sl (heckeMatrix q i) f := LinearMap.sum_apply ..

theorem IsAtkinLehnerMatrix.sl_congr (hA : IsAtkinLehnerMatrix N Q A) (hB : IsAtkinLehnerMatrix N Q B) (hQ : Q ∣ N) (h0 : 0 < Q) (hf : f ∈ cusp N) : sl A f = sl B f := by
  obtain ⟨γ, h, rfl⟩ := hA.same_coset hB hQ h0.ne'
  rw [sl_mul h.pos (hB.pos h0), hf.2 γ h]

theorem IsAtkinLehnerMatrix.sl_hecke (hW : IsAtkinLehnerMatrix N Q W) (hQ : Q ∣ N) (hq : q.Prime) (hqQ : ¬ q ∣ Q) (hf : f ∈ cusp N) :
    sl W (hecke N q f) = hecke N q (sl W f) := by
  have h0 : 0 < Q := Nat.pos_of_ne_zero (by rintro rfl; simp at hqQ)
  obtain ⟨e, he, h⟩ := hW.perm hQ hq hqQ
  rw [hecke_apply, hecke_apply, map_sum]
  refine Finset.sum_equiv e he fun i hi => ?_
  obtain ⟨B, hB, h⟩ := h i hi
  rw [← sl_mul (hecke_pos hq _) (hW.pos h0), h, sl_mul (hB.pos h0) (hecke_pos hq _), hB.sl_congr hW hQ h0 hf]

theorem hecke_mem (hq : q.Prime) (hf : f ∈ cusp N) : hecke N q f ∈ cusp N :=
  ⟨hecke_apply ▸ sum_mem fun i _ => sl_tame hf.1 (hecke_pos hq i), fun γ h => by rw [h.sl_hecke (one_dvd _) hq hq.not_dvd_one hf, hf.2 γ h]⟩

theorem trace_mem (hp : p.Prime) (hW : IsAtkinLehnerMatrix (M * p) p W) (hf : f ∈ cusp (M * p)) : hecke (M * p) p f + sl W f ∈ cusp M := by
  refine ⟨add_mem (hecke_mem hp hf).1 (sl_tame hf.1 (hW.pos hp.pos)), fun γ hγ => ?_⟩
  have h0 := hp.ne_zero
  let R (i : Option (Fin p)) : Mat := i.elim W fun b => heckeMatrix p (some b)
  have hR (i) : ((M * p : ℕ) : ℤ) ∣ R i 1 0 ∧ (p : ℤ) ∣ R i 1 1 ∧ (R i).det = p := by
    cases i
    · exact ⟨hW.c, hW.d, hW.det⟩
    · simp [R, heckeMatrix]
  have pos (i) : 0 < (R i).det := by simp [(hR i).2.2, hp.pos]
  have hu (i) : ∃ u : Mat, R i = u * heckeMatrix p i := by
    cases i
    · obtain ⟨a, ha⟩ := hW.a
      obtain ⟨c, hc⟩ := hW.c
      exact ⟨!![a, W 0 1; M * c, W 1 1], by simp [mat_ext, R, heckeMatrix]; grind⟩
    · exact ⟨1, (one_mul _).symm⟩
  choose u hu using hu
  have : hecke (M * p) p f + sl W f = ∑ i, sl (R i) f := by simp [hecke_apply, cosets, Finset.sum_filter, R, add_comm]
  obtain ⟨e, he⟩ := exists_perm (W := γ) hp (by rw [hγ.det]; exact_mod_cast hp.not_dvd_one)
  rw [this, map_sum]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  obtain ⟨B, -, h⟩ := he i
  obtain ⟨h1, h2⟩ := same_coset (N := M * p) (A := R i * γ) (W := u i * B * (u (e i)).adjugate) h0 (by simp [(hR i).2.2, hγ.det]) (hR (e i)).2.2
    (by
      rw [hu, hu, mul_assoc (u i), h, Matrix.adjugate_mul_distrib]
      simp only [mul_assoc, ← mul_assoc (heckeMatrix _ _), Matrix.mul_adjugate, det_hecke, smul_one_mul, mul_smul_comm])
    (by rw [mul_entry]; exact ((hR i).1.mul_right _).add (by simpa [mul_comm] using mul_dvd_mul (hR i).2.1 hγ.c))
    (by rw [mul_entry]; exact ((Dvd.dvd.trans (by simp) (hR i).1).mul_right _).add ((hR i).2.1.mul_right _)) (hR _).1 (hR _).2.1
  rw [← sl_mul (pos i) hγ.pos, h2, sl_mul h1.pos (pos _), hf.2 _ h1]

abbrev up (p : ℕ) := sl (heckeMatrix p none)

theorem up_mem (hp : p.Prime) (hf : f ∈ cusp M) : up p f ∈ cusp (M * p) := by
  refine ⟨sl_tame hf.1 (hecke_pos hp _), fun γ h => ?_⟩
  obtain ⟨c, hc⟩ := h.c
  have hd := h.det
  rw [Matrix.det_fin_two] at hd
  have k : IsAtkinLehnerMatrix M 1 !![γ 0 0, p * γ 0 1; M * c, γ 1 1] := .of_det (by simp; grind) (by simp)
  conv_rhs => rw [← hf.2 _ k]
  rw [← sl_mul (hecke_pos hp _) h.pos, ← sl_mul k.pos (hecke_pos hp _)]
  congr 2
  simp only [mat_ext, mul_entry]; simp [heckeMatrix]; grind

theorem IsAtkinLehnerMatrix.sl_eq_up_of_mem_cusp (h : IsAtkinLehnerMatrix (M * p) p W) (hp : p.Prime) (hf : f ∈ cusp M) : sl W f = up p f := by
  obtain ⟨a, ha⟩ := h.a
  obtain ⟨c, hc⟩ := h.c
  have e : W = !![a, W 0 1; M * c, W 1 1] * heckeMatrix p none := by simp [mat_ext, heckeMatrix]; grind
  have k : IsAtkinLehnerMatrix M 1 !![a, W 0 1; M * c, W 1 1] := .of_det (by
    have := h.det
    rw [e, Matrix.det_mul, det_hecke] at this
    simpa [hp.ne_zero] using this) (by simp)
  rw [e, sl_mul k.pos (hecke_pos hp _), hf.2 _ k]

theorem IsAtkinLehnerMatrix.sl_sl (h : IsAtkinLehnerMatrix N Q W) (hQ : Q ∣ N) (h0 : 0 < Q) (hf : f ∈ cusp N) : sl W (sl W f) = f := by
  have k : IsAtkinLehnerMatrix N Q W.adjugate := ⟨by simp [Matrix.det_adjugate, h.det], by simp [Matrix.adjugate_fin_two, h.d],
    by simp [Matrix.adjugate_fin_two, h.c], by simp [Matrix.adjugate_fin_two, h.a]⟩
  have e : W.adjugate * W = !![(Q : ℤ), 0; 0, Q] := by rw [Matrix.adjugate_mul, h.det, Matrix.one_fin_two]; simp [-zsmul_eq_mul]
  rw [h.sl_congr k hQ h0 hf, ← sl_mul (k.pos h0) (h.pos h0), e]
  ext τ
  have : gl !![(Q : ℤ), 0; 0, Q] • τ = τ := by ext1; rw [coe_act (by simp [h0.ne'])]; simp [den, h0.ne']
  simp [sl_apply, this, den, sq, h0.ne']

def fricke (N : ℕ) : Mat := !![0, -1; N, 0]

theorem atkinLehner_fricke (N : ℕ) : IsAtkinLehnerMatrix N N (fricke N) := by constructor <;> simp [fricke]

theorem IsAtkinLehnerMatrix.mul (hA : IsAtkinLehnerMatrix (M * p) M A) (hB : IsAtkinLehnerMatrix (M * p) p B) : IsAtkinLehnerMatrix (M * p) (M * p) (A * B) := by
  refine ⟨by simp [hA.det, hB.det], ?_, ?_, ?_⟩ <;> rw [mul_entry]
  · exact (mul_dvd_mul hA.a hB.a).add (hB.c.mul_left _)
  · exact (hA.c.mul_right _).add (hB.c.mul_left _)
  · exact (hA.c.mul_right _).add (mul_dvd_mul hA.d hB.d)

end QuaternionForms.Modular.Forms
