import Gln.GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve.DigitExpansion

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Filter
open scoped NNReal Topology
namespace Curve
variable [SteinbergRankThree.Datum]

def PeriodRingAtRadius (_ : Set.Ioi (0 : ℝ)) := Formal
instance (p) : CommRing (PeriodRingAtRadius p) := inferInstanceAs (CommRing Formal)
def PeriodRingAtRadius.of (p) : Formal ≃+* PeriodRingAtRadius p := .refl _
def PeriodRingAtRadius.val (p) : Valuation (PeriodRingAtRadius p) ℝ≥0 := (pre p.2).comap (PeriodRingAtRadius.of p).symm.toRingHom
instance (p) : SeminormedCommRing (PeriodRingAtRadius p) where
  __ := RingSeminorm.toSeminormedRing
    { toFun x := PeriodRingAtRadius.val p x
      map_zero' := by simp
      add_le' x y := ((PeriodRingAtRadius.val p).map_add x y).trans (max_le le_self_add le_add_self)
      neg' := by simp
      mul_le' := by simp }
  mul_comm := mul_comm

structure Model where
  B : Type
  [ring : CommRing B]
  [space : UniformSpace B]
  [group : IsUniformAddGroup B]
  [top : IsTopologicalRing B]
  [sep : T0Space B]
  complete : CompleteSpace B
  of : Formal →+* B
  dense : DenseRange of
  val : Set.Ioi (0 : ℝ) → Valuation B ℝ≥0
  val_of (p x) : val p (of x) = pre p.2 x
  cont (p) : Continuous (val p)
  nhds (l) : (∀ p, Tendsto (val p) l (𝓝 0)) → l ≤ 𝓝 0

open UniformSpace in
theorem nonempty_model : Nonempty Model := by
  let j : Formal →+* ∀ p, Completion (PeriodRingAtRadius p) := RingHom.pi fun p => Completion.coeRingHom.comp (PeriodRingAtRadius.of p).toRingHom
  have e (p) (x : PeriodRingAtRadius p) : ‖(x : Completion (PeriodRingAtRadius p))‖₊ = PeriodRingAtRadius.val p x := Completion.nnnorm_coe x
  let w (p : Set.Ioi (0 : ℝ)) : Valuation (Completion (PeriodRingAtRadius p)) ℝ≥0 :=
    { toFun := nnnorm
      map_zero' := nnnorm_zero
      map_one' := (e p 1).trans (map_one _)
      map_mul' x y := Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) fun x y => by simp only [← Completion.coe_mul, e, map_mul]
      map_add_le_max' x y := Completion.induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) fun x y => by
        simp only [← Completion.coe_add, e, Valuation.map_add] }
  exact ⟨{
    B := j.range.topologicalClosure
    group := inferInstanceAs (IsUniformAddGroup j.range.topologicalClosure.toAddSubgroup)
    complete := isClosed_closure.completeSpace_coe
    of := j.codRestrict _ fun x => subset_closure ⟨x, rfl⟩
    dense := Subtype.dense_iff.2 (by rw [← Set.range_comp]; exact le_rfl)
    top := Subring.instIsTopologicalRing j.range.topologicalClosure
    val p := (w p).comap ((Pi.evalRingHom (fun p => Completion (PeriodRingAtRadius p)) p).comp j.range.topologicalClosure.subtype)
    val_of p x := e p (PeriodRingAtRadius.of p x)
    cont p := ((continuous_apply p).comp continuous_subtype_val).nnnorm
    nhds l h := tendsto_id'.1 <| tendsto_subtype_rng.2 <| tendsto_pi_nhds.2 fun p => tendsto_zero_iff_norm_tendsto_zero.2 (NNReal.tendsto_coe.2 (h p)) }⟩
@[irreducible] def model : Model := nonempty_model.some
end Curve

def Curve [SteinbergRankThree.Datum] : Type := Curve.model.B
open SteinbergForms.Leaf.Curve
variable [SteinbergRankThree.Datum] {ρ : ℝ}

instance : CommRing Curve := model.ring
instance : UniformSpace Curve := model.space
instance : IsUniformAddGroup Curve := model.group
instance : IsTopologicalRing Curve := model.top
instance : T0Space Curve := model.sep
instance : CompleteSpace Curve := model.complete
instance : Algebra ℚ_[ℓ] Curve := RingHom.toAlgebra (S := Curve) (model.of.comp (algebraMap ..))
def Curve.of : Formal →ₐ[ℚ_[ℓ]] Curve := ⟨model.of, fun _ => rfl⟩
theorem Curve.dense_of : DenseRange of := model.dense

def gauss (ρ : ℝ) : Valuation Curve ℝ≥0 := model.val (if p : 0 < ρ then ⟨ρ, p⟩ else ⟨1, Set.mem_Ioi.2 one_pos⟩)
theorem Curve.gauss_eq (p : 0 < ρ) : gauss ρ = model.val ⟨ρ, p⟩ := congrArg model.val (by simp [p])
theorem Curve.gauss_of (p : 0 < ρ) (x) : gauss ρ (of x) = pre p x := gauss_eq p ▸ model.val_of ..
theorem Curve.gauss_sym (a) : gauss ρ (of (sym a)) = ‖a‖₊ := (model.val_of ..).trans ((digitExpansion_fit_of_pos _).val a)
@[fun_prop] theorem Curve.continuous_gauss (ρ) : Continuous (gauss ρ) := model.cont _
theorem Curve.tendsto_zero {ι} {l : Filter ι} {f : ι → Curve} : Tendsto f l (𝓝 0) ↔ ∀ ρ > 0, Tendsto (fun i => gauss ρ (f i)) l (𝓝 0) :=
  ⟨fun h ρ _ => ((continuous_gauss ρ).tendsto' 0 0 (map_zero _)).comp h, fun h => model.nhds _ fun p => by have := h _ p.2; rwa [gauss_eq p.2] at this⟩
attribute [irreducible] gauss Curve.of Curve

theorem Curve.eq_zero {f : Curve} (h : ∀ ρ > 0, gauss ρ f = 0) : f = 0 :=
  tendsto_const_nhds_iff.1 ((tendsto_zero (l := pure ())).2 fun ρ p => tendsto_const_nhds_iff.2 (h ρ p))
def teich : Tilted →*₀ Curve := { of.toMonoidHom.comp sym with map_zero' := eq_zero fun _ _ => (gauss_sym 0).trans nnnorm_zero }
@[simp] theorem Curve.of_sym (a) : of (sym a) = teich a := (rfl)
attribute [irreducible] teich

theorem gauss_algebraMap (p : 0 < ρ) (c : ℚ_[ℓ]) : gauss ρ (algebraMap _ _ c) = ‖c‖₊ ^ ρ := by rw [← of.commutes, gauss_of p, (digitExpansion_fit_of_pos p).scalar]
@[simp] theorem gauss_teich (a) : gauss ρ (teich a) = ‖a‖₊ := by rw [← of_sym, gauss_sym]
theorem teich_add (p : 0 < ρ) (a b) : gauss ρ (teich (a + b) - (teich a + teich b)) ≤ pw ρ * max ‖a‖₊ ‖b‖₊ := by
  simpa [← gauss_of] using (digitExpansion_fit_of_pos p).add a b

namespace Curve
theorem gauss_ell (p : 0 < ρ) : gauss ρ ℓ = pw ρ := by rw [← map_natCast of, gauss_of p, (digitExpansion_fit_of_pos p).ell]

theorem extend {T : Type} [CommRing T] [Algebra ℚ_[ℓ] T] [UniformSpace T] [IsUniformAddGroup T] [IsTopologicalRing T] [T0Space T] [CompleteSpace T]
    (g : Formal →ₐ[ℚ_[ℓ]] T) (h : ∀ l, (∀ ρ (p : 0 < ρ), Tendsto (pre p) l (𝓝 0)) → Tendsto g l (𝓝 0)) :
    ∃ G : Curve →ₐ[ℚ_[ℓ]] T, Continuous G ∧ ∀ x, G (of x) = g x := by
  let _ : UniformSpace Formal := .comap of inferInstance
  have : IsUniformAddGroup Formal := .comap of
  have i : IsUniformInducing of.toRingHom := ⟨rfl⟩
  have u : UniformContinuous g.toRingHom := uniformContinuous_of_tendsto_zero <| h _ fun ρ p =>
    (tendsto_zero.1 (i.uniformContinuous.continuous.tendsto' 0 0 (map_zero _)) ρ p).congr (gauss_of p)
  have e (x : Formal) : IsDenseInducing.extendRingHom i dense_of u (of x) = g x := uniformly_extend_of_ind i dense_of u x
  exact ⟨⟨IsDenseInducing.extendRingHom i dense_of u, fun c => by rw [← of.commutes, ← g.commutes]; exact e _⟩,
    (uniformContinuous_uniformly_extend i dense_of u).continuous, e⟩

theorem exists_theta : ∃ G : Curve →ₐ[ℚ_[ℓ]] ℂ_[ℓ], Continuous G ∧ (∀ a, G (teich a) = untilt a) ∧ ∀ f, ‖G f‖₊ ≤ gauss 1 f := by
  obtain ⟨g, s⟩ : ∃ g : Formal →ₐ[ℚ_[ℓ]] ℂ_[ℓ], ∀ a, g (sym a) = untilt a := ⟨_, MonoidAlgebra.lift_of untilt.toMonoidHom⟩
  have h : Fit 1 (NormedField.valuation.comap g.toRingHom) := ⟨one_pos, by simp [-MonoidAlgebra.coe_algebraMap], by simp [s], by simpa [s] using untilt_add⟩
  obtain ⟨G, c, e⟩ := extend g fun l t => tendsto_zero_iff_norm_tendsto_zero.2 (NNReal.tendsto_coe.2 (squeeze (t 1 one_pos) h.le))
  exact ⟨G, c, fun a => by rw [← of_sym, e, s], fun f => dense_of.induction_on f (isClosed_le c.nnnorm (by fun_prop)) fun x => by
    rw [e, gauss_of one_pos]; exact h.le x⟩
def theta : Curve →ₐ[ℚ_[ℓ]] ℂ_[ℓ] := exists_theta.choose
theorem continuous_theta : Continuous theta := exists_theta.choose_spec.1
@[simp] theorem _root_.SteinbergForms.Leaf.theta_teich (a) : (teich a).theta = untilt a := exists_theta.choose_spec.2.1 a
theorem theta_le (f : Curve) : ‖f.theta‖₊ ≤ gauss 1 f := exists_theta.choose_spec.2.2 f

omit [SteinbergRankThree.Datum] in
theorem exists_rpow {A} [CommRing A] (v : Valuation A ℝ≥0) (p : 0 < ρ) : ∃ w : Valuation A ℝ≥0, ∀ x, w x = v x ^ ρ :=
  ⟨v.map { NNReal.rpowMonoidHom ρ with map_zero' := NNReal.zero_rpow p.ne' } (NNReal.monotone_rpow_of_nonneg p.le), fun _ => rfl⟩
theorem exists_map (σ : Tilted ≃+* Tilted) {k : ℝ} (q : 0 < k) (n : ∀ a, ‖σ a‖₊ ^ k⁻¹ = ‖a‖₊) : ∃ G : Curve →ₐ[ℚ_[ℓ]] Curve,
    Continuous G ∧ (∀ a, G (teich a) = teich (σ a)) ∧ ∀ ρ > 0, ∀ f, gauss (k * ρ) (G f) ≤ gauss ρ f ^ k := by
  obtain ⟨g, s⟩ : ∃ g : Formal →ₐ[ℚ_[ℓ]] Curve, ∀ a, g (sym a) = teich (σ a) := ⟨_, MonoidAlgebra.lift_of (teich.toMonoidHom.comp σ.toMonoidHom)⟩
  have l {ρ} (p : 0 < ρ) (x) : gauss (k * ρ) (g x) ≤ pre p x ^ k := by
    obtain ⟨w, e⟩ := exists_rpow ((gauss (k * ρ)).comap g.toRingHom) (inv_pos.2 q)
    have e (x : Formal) : w x = gauss (k * ρ) (g x) ^ k⁻¹ := e x
    have c : k * ρ * k⁻¹ = ρ := by field_simp
    rw [← NNReal.rpow_inv_le_iff q, ← e]
    refine Fit.le ⟨p, fun _ => ?_, fun a => by rw [e, s, gauss_teich, n], fun a b => ?_⟩ x
    · rw [e, g.commutes, gauss_algebraMap (mul_pos q p), ← NNReal.rpow_mul, c]
    · grw [e, map_sub, map_add g, s, s, s, map_add σ, teich_add (mul_pos q p), NNReal.mul_rpow, negPower_rpow, c,
        (NNReal.monotone_rpow_of_nonneg (inv_pos.2 q).le).map_max, n, n]
  obtain ⟨G, c, e⟩ := extend g fun _ t => tendsto_zero.2 fun ρ p => squeeze (g := (pre (div_pos p q) · ^ k))
    (by simpa [q.ne'] using (t _ (div_pos p q)).nnrpow (tendsto_const_nhds (x := k)) (.inr q)) (by simpa only [mul_div_cancel₀ _ q.ne'] using l (div_pos p q))
  exact ⟨G, c, fun a => by rw [← of_sym, e, s], fun ρ p f => dense_of.induction_on f
    (isClosed_le (by fun_prop) ((NNReal.continuous_rpow_const q.le).comp (by fun_prop))) fun x => by rw [e, gauss_of p]; exact l p x⟩
theorem eq_id {G : Curve →ₐ[ℚ_[ℓ]] Curve} (c : Continuous G) (h : ∀ a, G (teich a) = teich a) : G = .id .. :=
  DFunLike.coe_injective <| dense_of.equalizer c continuous_id <| funext fun x => show G (of x) = of x by
    induction x using MonoidAlgebra.induction_on with
    | of a => exact (of_sym a).symm ▸ h a
    | add _ _ a b => simp only [map_add, a, b]
    | smul _ _ a => simp only [map_smul, a]
theorem exists_frob : ∃ G : Curve ≃ₐ[ℚ_[ℓ]] Curve,
    Continuous G ∧ (∀ a, G (teich a) = teich a ^ ℓ) ∧ ∀ ρ > 0, ∀ f, gauss (ℓ * ρ) (G f) = gauss ρ f ^ ℓ := by
  have q : (0 : ℝ) < ℓ := two_pos.trans_le two_le
  obtain ⟨G, c, t, l⟩ := exists_map (frobeniusEquiv _ ℓ) q fun a => by simp [frobenius_def, NNReal.pow_rpow_inv_natCast _ prime.ne_zero]
  obtain ⟨H, d, u, k⟩ := exists_map (frobeniusEquiv _ ℓ).symm (inv_pos.2 q) fun a => by simp [← nnnorm_pow]
  have e := eq_id (G := H.comp G) (d.comp c) (by simp [t, u])
  refine ⟨.ofAlgHom G H (eq_id (c.comp d) (by simp [t, u])) e, c, fun a => (t a).trans (map_pow ..), fun ρ p f => le_antisymm (by simpa using l ρ p f) ?_⟩
  simpa [← AlgHom.comp_apply, e, q.ne', NNReal.le_rpow_inv_iff q] using k _ (mul_pos q p) (G f)
def frob : Curve ≃ₐ[ℚ_[ℓ]] Curve := exists_frob.choose
@[fun_prop] theorem continuous_frob : Continuous frob := exists_frob.choose_spec.1
@[simp] theorem _root_.SteinbergForms.Leaf.frob_teich (a) : (teich a).frob = teich a ^ ℓ := exists_frob.choose_spec.2.1 a
theorem gauss_frob (p : 0 < ρ) (f : Curve) : gauss (ℓ * ρ) f.frob = gauss ρ f ^ ℓ := exists_frob.choose_spec.2.2 ρ p f
attribute [irreducible] frob theta

end Curve
end SteinbergForms.Leaf
