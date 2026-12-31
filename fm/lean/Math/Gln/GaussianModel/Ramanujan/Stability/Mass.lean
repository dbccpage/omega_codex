import Gln.GaussianModel.Ramanujan.Stability.Rank

noncomputable section
namespace RamanujanBound.Stability
open CategoryTheory Limits Real Set MeasureTheory Slicing Filter Topology

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] [IsTriangulated D']
  (σ : Stability D) {τ : Stability D'} {θ a b w ε c : ℝ} {A B C E : D}

private theorem setIntegral_le {S : Set ℝ} (m : MeasurableSet S) (h : ∀ θ ∈ S, σ.rk θ B ≤ σ.rk θ A + σ.rk θ C) :
    ∫ θ in S, σ.rk θ B ≤ 2 * (σ.mass A + σ.mass C) := by
  have i := (σ.integrable_rk A).add (σ.integrable_rk C)
  rw [mul_add, ← integral_rk, ← integral_rk, ← integral_add' (σ.integrable_rk A) (σ.integrable_rk C)]
  exact (setIntegral_mono_on (σ.integrable_rk B).integrableOn i.integrableOn m h).trans (setIntegral_le_integral i (.of_forall (by simp [add_nonneg])))

theorem mass_hi_ext (t : IsExt A B C) (h : w ∈ Icc 0 π) (l : a + w ≤ b := by angles) :
    (1 - cos w) * σ.mass (σ.hi b B) ≤ 2 * (σ.mass (σ.hi a A) + σ.mass (σ.hi a C)) := by
  obtain ⟨_, _⟩ := h
  refine le_trans ?_ (setIntegral_le σ (B := σ.hi b B) measurableSet_Ici fun θ (k : a + π / 2 ≤ θ) => ?_)
  · simpa [mul_comm, sin_sub_pi_div_two, neg_add_eq_sub] using σ.le_setIntegral_rk (S := Ici (a + π / 2)) (b := w - π / 2) le_rfl (by angles) (by angles)
      ((σ.ae_of_above (σ.above_hi b B)).mono fun _ _ _ ⟨_, _⟩ => mem_Ici.2 (by angles))
  · rw [σ.rk_hi A k, σ.rk_hi C k]; exact (σ.rk_hi_le ..).trans (σ.rk_le₂ t θ)

theorem mass_lo_ext (t : IsExt A B C) (h : w ∈ Icc 0 π) (l : b + w ≤ a := by angles) :
    (1 - cos w) * σ.mass (σ.lo b B) ≤ 2 * (σ.mass (σ.lo a A) + σ.mass (σ.lo a C)) := by
  obtain ⟨_, _⟩ := h
  refine le_trans ?_ (setIntegral_le σ (B := σ.lo b B) measurableSet_Iic fun θ (k : θ ≤ a - π / 2) => ?_)
  · simpa [mul_comm, sin_pi_div_two_sub] using σ.le_setIntegral_rk (S := Iic (a - π / 2)) (a := π / 2 - w) (b := π / 2) (by angles) (by angles) le_rfl
      ((σ.ae_of_below (σ.below_lo b B)).mono fun _ _ _ ⟨_, _⟩ => mem_Iic.2 (by angles))
  · rw [σ.rk_lo A (by angles), σ.rk_lo C (by angles)]; exact (σ.rk_lo_le ..).trans (σ.rk_le₂ t θ)

private theorem exists_ext (h : (∃ f : A ⟶ E, ConeLE σ.mass f ε) ∨ ∃ f : E ⟶ A, ConeLE σ.mass f ε) :
    ∃ C, σ.mass C ≤ ε ∧ (IsExt A E C ∨ IsExt C E A) := by
  obtain ⟨_, C, _, t, l⟩ | ⟨_, C, _, t, l⟩ := h
  · exact ⟨C, l, .inl t.isExt⟩
  · exact ⟨_, (σ.mass_shift C _).trans_le l, .inr t.isExt.inv⟩

private theorem isZero_of_small (p : 0 < c) (h : ∀ w ∈ Icc 0 π, ∀ ε > 0, ε + w ≤ c → (1 - cos w) * σ.mass E ≤ 2 * ε) : IsZero E := by
  obtain ⟨w, p, q⟩ := exists_between (lt_min p pi_pos)
  obtain ⟨q, r⟩ := lt_min_iff.1 q
  have k : 0 < 1 - cos w := by simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl r.le p
  by_contra n
  obtain ⟨ε, e, l⟩ := exists_between (lt_min (sub_pos.2 q) (half_pos (mul_pos k (σ.mass_pos n))))
  obtain ⟨_, _⟩ := lt_min_iff.1 l
  linarith [h w ⟨p.le, r.le⟩ ε e (by linarith)]

theorem below_of_approx (h : ∀ ε > 0, ∃ A, σ.below (θ + ε) A ∧ ((∃ f : A ⟶ E, ConeLE σ.mass f ε) ∨ ∃ f : E ⟶ A, ConeLE σ.mass f ε)) :
    σ.below θ E := σ.below_of_forall_gt fun b l => isZero_hi.1 <| isZero_of_small σ (sub_pos.2 l) fun w k ε p _ => by
  obtain ⟨A, a, f⟩ := h ε p
  obtain ⟨C, _, t | t⟩ := exists_ext σ f <;> linarith [σ.mass_hi_ext (a := θ + ε) (b := b) t k, σ.mass_hi_eq_zero.2 a, σ.mass_hi_le (θ + ε) C]

theorem above_of_approx (h : ∀ ε > 0, ∃ A, σ.above (a - ε) A ∧ ((∃ f : A ⟶ E, ConeLE σ.mass f ε) ∨ ∃ f : E ⟶ A, ConeLE σ.mass f ε))
    (l : θ < a) : σ.above θ E := isZero_lo.1 <| isZero_of_small σ (sub_pos.2 l) fun w k ε p _ => by
  obtain ⟨A, q, f⟩ := h ε p
  obtain ⟨C, _, t | t⟩ := exists_ext σ f <;> linarith [σ.mass_lo_ext (a := a - ε) (b := θ) t k, σ.mass_lo_eq_zero.2 q, σ.mass_lo_le (a - ε) C]

omit [IsTriangulated D] in
theorem _root_.RamanujanBound.Slicing.nonempty_lo_biprod (σ : Slicing D) (θ : ℝ) (A B : D) : Nonempty (σ.lo θ (A ⊞ B) ≅ σ.lo θ A ⊞ σ.lo θ B) :=
  have := preservesBinaryBiproducts_of_preservesBiproducts (σ.loFunctor θ); ⟨(σ.loFunctor θ).mapBiprod A B⟩

theorem rk_biprod (θ : ℝ) (A B : D) : σ.rk θ (A ⊞ B) = σ.rk θ A + σ.rk θ B := by
  simp only [rk_eq_sub, fun a => (σ.proj_additive θ).iso (σ.nonempty_lo_biprod a A B).some, (σ.proj_additive θ).biprod]; ring

@[simp] theorem mass_biprod (A B : D) : σ.mass (A ⊞ B) = σ.mass A + σ.mass B := by
  have := integral_add (σ.integrable_rk A) (σ.integrable_rk B)
  simp only [← rk_biprod, integral_rk] at this; linarith

theorem mass_retract (r : Retract A B) : σ.mass A ≤ σ.mass B := have ⟨_, ⟨e⟩⟩ := exists_biprod_of_retract r; by simp [σ.mass_iso e]

theorem mass_le_of_turns {F : D → D'} (x : ∀ ⦃A B C⦄, IsExt A B C → IsExt (F A) (F B) (F C)) (h : σ.Turns τ.toSlicing F ε) (l : ε ∈ Ico 0 (π / 2))
    (z : ∀ E, ‖τ.Z (F E)‖ ≤ c * σ.mass E) (E : D) : τ.mass (F E) * cos ε ≤ c * σ.mass E := by
  obtain ⟨_, l⟩ := l
  refine le_of_tendsto (x := 𝓝[>] ε) (continuous_cos.continuousWithinAt.tendsto.const_mul _) ?_
  filter_upwards [Ioo_mem_nhdsGT l] with w ⟨p, q⟩
  refine σ.le_mass_of_thin (φ := fun E => τ.mass (F E) * cos w) (sub_pos.2 p) (fun _ A E B t => ?_) (fun θ E k => ?_) E
  · rw [← add_mul]; exact mul_le_mul_of_nonneg_right (τ.isNorm.le_add (x t.1)) (cos_nonneg_of_mem_Icc ⟨by angles, q.le⟩)
  · exact (τ.mass_mul_cos_le (θ := θ) (h.between k).mono (by angles)).trans ((τ.proj_le ..).trans (z E))

def rotate (a : ℝ) : Stability D where
  toSlicing := σ.toSlicing.rotate a
  Z E := Complex.exp (a * Complex.I) * σ.Z E
  additive := σ.additive.const_mul _
  sector {θ θ' E} p q l n := by
    obtain ⟨m, k, t, ⟨_, _⟩, e⟩ := σ.sector (θ := θ - a) (θ' := θ' - a) p q (by angles) n
    exact ⟨m, k, t + a, ⟨by angles, by angles⟩, by simp [e, add_mul, Complex.exp_add]; ring⟩

def scale (c : ℝ) (h : 0 < c) : Stability D where
  toSlicing := σ.toSlicing
  Z E := c * σ.Z E
  additive := σ.additive.const_mul _
  sector p q l n := have ⟨m, k, t, i, e⟩ := σ.sector p q l n; ⟨c * m, mul_pos h k, t, i, by simp [e, mul_assoc]⟩

def comap (F : D' ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.IsEquivalence] : Stability D' where
  toSlicing := σ.toSlicing.comap F
  Z E := σ.Z (F.obj E)
  additive := σ.additive.comp F
  sector p q l n := σ.sector p q l (mt (IsZero.of_full_of_faithful_of_isZero F _) n)

@[simp] theorem mass_rotate : (σ.rotate a).mass = σ.mass := funext fun E => by
  simpa using σ.mass_map (τ := σ.rotate a) (F := id) (a := a) (fun _ _ _ _ t => ⟨t.1, below_rotate.2 t.2.mono, above_rotate.2 t.3.mono⟩) (fun _ => rfl) E

@[simp] theorem mass_scale (h : 0 < c) : (σ.scale c h).mass E = c * σ.mass E := by
  simpa [abs_of_pos h] using σ.mass_map (τ := σ.scale c h) (F := id) (a := 0) (fun _ _ _ _ t => by rwa [add_zero]) (fun _ => rfl) E

@[simp] theorem mass_comap (F : D' ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.IsEquivalence] (E : D') : (σ.comap F).mass E = σ.mass (F.obj E) := by
  simpa using ((σ.comap F).mass_map (τ := σ) (F := F.obj) (a := 0) (fun _ _ _ _ t => by rw [add_zero]; exact ⟨t.1.map F, t.2, t.3⟩)
    (fun _ => (one_mul _).symm) E).symm

end RamanujanBound.Stability
