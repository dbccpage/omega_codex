import Gln.GaussianModel.RankTwo.Planes.Codes.Defs
import Gln.GaussianModel.RankTwo.Planes.Matrices.Frame
import Gln.GaussianModel.RankTwo.Planes.PascalLattice.SublatticePolynomials

noncomputable section
namespace RankTwoForms.Planes.Codes
open GaussianFoundations Maass Pascal Filter
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {ι ι' : τ → Type} {Λ : Submodule FldInt Pt} {α : Qbar} {s w : ℝ} {L : Lin} [World L] {W : AllFields τ L} {V : L.Div}

theorem exists_field (K K' : Subfield Qbar) [NumberField K] [NumberField K'] (α : Qbar) :
    ∃ (E : Subfield Qbar) (_ : NumberField E), K ≤ E ∧ K' ≤ E ∧ α ∈ E := by
  let f (K : Subfield Qbar) : IntermediateField ℚ Qbar := K.toIntermediateField fun q => by simp
  have (K : Subfield Qbar) [NumberField K] : FiniteDimensional ℚ (f K) :=
    Module.Finite.of_surjective (M := K) (AddMonoidHom.toRatLinearMap (M₂ := f K) (AddMonoidHom.id K)) Function.surjective_id
  have i : IsIntegral ℚ α := (AlgebraicClosure.isAlgebraic ℚ).isIntegral.isIntegral α
  have := IntermediateField.adjoin.finiteDimensional i
  let E := f K ⊔ f K' ⊔ IntermediateField.adjoin ℚ {α}
  exact ⟨E.toSubfield, NumberField.of_module_finite ℚ E, (le_sup_left.trans le_sup_left : f K ≤ E), (le_sup_right.trans le_sup_left : f K' ≤ E),
    (le_sup_right : _ ≤ E) (IntermediateField.mem_adjoin_simple_self ℚ α)⟩

theorem mem_subfieldIntegers_iff₃ {K : Subfield Qbar} {x} : x ∈ subfieldIntegers₃ K ↔ x ∈ K ∧ IsIntegral ℤ x := .rfl

def AreInt (Λ : Submodule FldInt Pt) (α : Qbar) (s w : ℝ) (f : ∀ i, ι i → Pt → Qbar) : Prop :=
  ∃ (K : Subfield Qbar) (_ : NumberField K), ∀ᶠ i in τ.𝒰, ∀ m, IsIntOn Λ K α (s * τ.N i) (w * τ.N i) (f i m)

def Small (Λ : Submodule FldInt Pt) (f : ∀ i, ι i → Pt → Qbar) : Prop :=
  ∀ (ϱ : ℝ) x, (∀ᶠ i in τ.𝒰, ∃ m, ∃ t ∈ Λ, (∀ j, ‖(t j : Adele)‖ ≤ ϱ * fldRoot (τ.N i) ^ 2) ∧ f i m t = x i) → Adm x

theorem AreInt.exists_field {f : ∀ i, ι i → Pt → Qbar} (h : AreInt Λ α s w f) (K' : Subfield Qbar) [NumberField K'] :
    ∃ (K : Subfield Qbar) (_ : NumberField K), K' ≤ K ∧ α ∈ K ∧ ∀ᶠ i in τ.𝒰, ∀ m, IsIntOn Λ K α (s * τ.N i) (w * τ.N i) (f i m) :=
  let ⟨K, _, h⟩ := h
  let ⟨E, n, a, b, c⟩ := Codes.exists_field K K' α
  ⟨E, n, b, c, h.mono fun _ h m => (h m).enlarge a⟩

variable (τ Λ α s w) in
structure Family where
  ι : τ → Type
  [fintype : ∀ i, Fintype (ι i)]
  κ : Type
  [finite : Finite κ]
  space : Space (area τ) ι κ
  f (i) : ι i → Pt → Qbar
  int : AreInt Λ α s w f
  small : Small Λ f

attribute [instance] Family.fintype Family.finite

instance : Nonempty (Family τ Λ α s w) :=
  ⟨{ ι _ := Empty, κ := Unit, space := ⟨fun _ => Empty.elim, .of_forall fun _ => Function.injective_of_subsingleton _⟩, f := 0
     int := ⟨(Rat.castHom Qbar).fieldRange, .of_ringEquiv ℚ _ (Rat.castHom Qbar).rangeRestrictFieldEquiv, by simp⟩
     small := fun _ _ h => h.exists.elim fun _ ⟨m, _⟩ => m.elim }⟩

@[reducible] def Family.sum (Φ Ψ : Family τ Λ α s w) : Family τ Λ α s w where
  ι _ := _
  κ := _
  space := Φ.space.sum Ψ.space
  f i := Sum.elim (Φ.f i) (Ψ.f i)
  int := let ⟨K, _, h⟩ := Φ.int
    let ⟨E, n, l, _, k⟩ := Ψ.int.exists_field K
    ⟨E, n, (h.and k).mono fun _ h => Sum.forall.2 ⟨fun m => (h.1 m).enlarge l, h.2⟩⟩
  small ϱ x h := (Ultrafilter.eventually_or.1 (h.mono fun _ => Sum.exists.1)).elim (Φ.small ϱ x) (Ψ.small ϱ x)

variable (W V) in
structure Depth where
  π : Qbar
  k : τ → ℕ
  ne_zero : π ≠ 0
  integral : IsIntegral ℤ π
  short : Short k
  modulus : Modulus W V
  vanishes : W.Vanishes V fun i => π ^ k i

theorem infty_inf (m : Modulus W V) : W.infty ⊓ V = 0 := by
  obtain ⟨S, c, l⟩ := m.finite
  have h := Reduction.inf_sum_eq_zero (s := S) (V := W.splitting.div) W.infty_nonneg fun p _ => W.rat.div_inf (by simp)
  generalize ∑ p ∈ S, W.splitting.div p = D at *
  ext z
  have h : min (W.infty.1 z) (D.1 z) = 0 := congr($(h).1 z)
  have l : V.1 z ≤ c * D.1 z := l z
  have p : 0 ≤ V.1 z := m.nonneg z
  show min (W.infty.1 z) (V.1 z) = 0
  rcases min_eq_iff.1 h with ⟨e, _⟩ | ⟨e, k⟩
  · rwa [e, min_eq_left_iff]
  · rw [e, mul_zero] at l; rwa [l.antisymm p, min_eq_right_iff, ← e]

theorem nonempty_depth (m : Modulus W V) : Nonempty (Depth W V) := by
  classical
  obtain ⟨S, c, l⟩ := m.finite
  have r := (Width.N τ).ratio_ceil (t := |c| / Real.log 2) (by positivity)
  refine ⟨∏ p ∈ S, ((p : ℕ) : Qbar), _, Finset.prod_ne_zero_iff.2 fun p _ => mod_cast p.2.ne_zero, .prod _ fun _ _ => isIntegral_natCast _, .of_ratio r, m, ?_⟩
  refine AllFields.SizeOn.mono (D := -(c • ∑ p ∈ S, W.splitting.div p)) ?_ (neg_le_neg l)
  clear l
  induction S using Finset.induction with
  | empty => simpa using AllFields.SizeOn.const 1
  | insert p S n h =>
    simp only [Finset.prod_insert n, Finset.sum_insert n, mul_pow, smul_add, neg_add]
    refine .mul ((AllFields.SizeOn.pow _ r).mono_on subset_rfl fun z (v : V.1 z ≠ 0) => ?_) h
    have e : min (W.infty.1 z) (V.1 z) = 0 := congr($(infty_inf m).1 z)
    have q : 0 ≤ (W.splitting.div p).1 z := W.splitting.div_nonneg p z
    have : c ≤ |c| / Real.log 2 * Real.log p := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; gcongr; exacts [le_abs_self c, mod_cast p.2.two_le]
    rw [W.size_prime]
    show _ * (_ * (W.infty.1 z - (W.splitting.div p).1 z)) ≤ -(c * (W.splitting.div p).1 z)
    rw [show W.infty.1 z = 0 by grind]; nlinarith

namespace Depth
variable (d : Depth W V)

def Dvd (i : τ) (x : Qbar) : Prop := IsIntegral ℤ (x / d.π ^ d.k i)

theorem dvd_zero {i} : d.Dvd i 0 := by simp [Dvd, isIntegral_zero]
variable {d} in
theorem Dvd.add {i x y} (h : d.Dvd i x) (h' : d.Dvd i y) : d.Dvd i (x + y) := by rw [Dvd, add_div]; exact IsIntegral.add h h'
variable {d} in
theorem Dvd.mul {i x y} (h : d.Dvd i x) (h' : IsIntegral ℤ y) : d.Dvd i (y * x) := by rw [Dvd, mul_div_assoc]; exact h'.mul h
variable {d} in
theorem Dvd.symm {i x y} (h : d.Dvd i (x - y)) : d.Dvd i (y - x) := by simpa using h.mul isIntegral_one.neg
variable {d} in
theorem Dvd.trans {i x y z} (h : d.Dvd i (x - y)) (h' : d.Dvd i (y - z)) : d.Dvd i (x - z) := by simpa using h.add h'

theorem exists_int : ∃ n : τ → ℤ, (∀ i, (n i : Qbar) ≠ 0 ∧ d.Dvd i (n i)) ∧
    ∃ c, ∀ᶠ i in τ.𝒰, ∀ x C, Below x (Real.exp (C * τ.N i)) → Below (x * n i) (Real.exp ((C + c) * τ.N i)) := by
  obtain ⟨n, z, h⟩ := d.integral.isAlgebraic.inv.exists_integral_multiple
  obtain ⟨c, l⟩ := d.short
  refine ⟨fun i => n ^ d.k i, fun i => ⟨by simp [z], by simpa [Dvd, div_eq_mul_inv, mul_pow] using h.pow (d.k i)⟩, |(n : ℝ)| * c, l.mono fun i l x C b σ => ?_⟩
  rw [map_mul, norm_mul, add_mul, Real.exp_add]; gcongr
  · exact b σ
  · have : |(n : ℝ)| ≤ Real.exp |(n : ℝ)| := by linarith [Real.add_one_le_exp |(n : ℝ)|]
    grw [Int.cast_pow, map_pow, norm_pow, map_intCast, Complex.norm_intCast, pow_le_pow_left₀ (abs_nonneg _) this, ← Real.exp_nat_mul, l]
    exact (congrArg _ (by push_cast; ring)).le

theorem exists_small [Heights] {f : ∀ i, ι i → Pt → Qbar} (h : AreInt Λ α s w f) (hs : 0 < s) (hw : 0 < w) :
    ∃ g, AreInt Λ α s w g ∧ Small Λ g ∧ ∀ᶠ i in τ.𝒰, ∀ m t, d.Dvd i (f i m t - g i m t) := by
  obtain ⟨K, _, b, a, h⟩ := h.exists_field fldRange
  obtain ⟨n, z, c, l⟩ := d.exists_int
  obtain ⟨C, r⟩ := Heights.round K b a hs hw
  obtain ⟨g, k⟩ := skolem.1 (((τ.tendsto_N.eventually r).and h).mono fun i ⟨r, h⟩ => Classical.skolem.1 fun m =>
    r ((n i : Qbar)⁻¹ • f i m) (Submodule.smul_mem _ _ (h m).poly) fun t => mul_mem (inv_mem (intCast_mem ..)) ((h m).field t))
  have I : ∀ᶠ i in τ.𝒰, ∀ m, IsIntOn Λ K α (s * τ.N i) (w * τ.N i) (f i m - (n i : Qbar) • g i m) := (h.and k).mono fun i ⟨h, k⟩ m =>
    (h m).sub (((k m).1.smul (intCast_mem ..)).on b)
  refine ⟨_, ⟨K, ‹_›, I⟩, fun ϱ x e => Adm.of_conj K (c := C ϱ + c) ?_, k.mono fun i k m t => ?_⟩
  · filter_upwards [e, I, k, l] with i ⟨m, t, M, b, e⟩ I k l
    rw [← e]; refine ⟨((I m).mem M).1, ((I m).mem M).2, ?_⟩
    have := l _ _ ((k m).2 ϱ t b)
    rwa [sub_mul, Pi.smul_apply, smul_eq_mul, mul_comm, mul_inv_cancel_left₀ (z i).1, mul_comm] at this
  · simpa [mul_comm] using (z i).2.mul ((k m).1.mem t).2

theorem exists_adm (K : Subfield Qbar) [NumberField K] [Heights] {a : ∀ i, Matrix (ι' i) (ι i) Qbar} (h : ∀ᶠ i in τ.𝒰, ∀ u v, a i u v ∈ subfieldIntegers₃ K) :
    ∃ b, Entries Adm b ∧ ∀ᶠ i in τ.𝒰, ∀ u v, IsIntegral ℤ (b i u v) ∧ d.Dvd i (a i u v - b i u v) := by
  obtain ⟨n, z, c, l⟩ := d.exists_int
  obtain ⟨C, r⟩ := Heights.round_int K
  choose! y m b using r
  have k i x (h : x ∈ subfieldIntegers₃ K) : x / n i ∈ K := div_mem h.1 (intCast_mem ..)
  have I i x (h : x ∈ subfieldIntegers₃ K) : x - y (x / n i) * n i ∈ subfieldIntegers₃ K := sub_mem h (mul_mem (m _ (k i x h)) (intCast_mem ..))
  refine ⟨fun i => (a i).map fun x => x - y (x / n i) * n i, fun x e => Adm.of_conj K (c := 1 + c) ?_,
    h.mono fun i h u v => ⟨(I i _ (h u v)).2, by simpa using (z i).2.mul (m _ (k i _ (h u v))).2⟩⟩
  filter_upwards [e, h, l, τ.tendsto_cast.eventually_ge_atTop C] with i ⟨u, v, e⟩ h l g
  rw [← e]; refine ⟨(I i _ (h u v)).1, (I i _ (h u v)).2, ?_⟩
  have := l _ 1 fun σ => (b _ (k i _ (h u v)) σ).trans (by linarith [Real.add_one_le_exp (1 * τ.N i)])
  rwa [sub_mul, div_mul_cancel₀ _ (z i).1] at this

theorem entries {a : ∀ i, Matrix (ι' i) (ι i) Qbar} (h : Entries Adm a) (k : ∀ᶠ i in τ.𝒰, ∀ u v, d.Dvd i (a i u v)) : Entries (W.Vanishes V) a := fun x e =>
  ((AllFields.integral_of_isIntegral (infty_inf d.modulus) ((h e).mul (.pow d.π⁻¹ d.short))
    ((k.and e).mono fun i ⟨k, u, v, e⟩ => by simpa [Dvd, e, div_eq_mul_inv] using k u v)).mul_left d.vanishes).congr (.of_forall fun _ => by simp [d.ne_zero])

end Depth

theorem entries_integral (m : Modulus W V) {a : ∀ i, Matrix (ι' i) (ι i) Qbar} (h : Entries Adm a) (k : ∀ᶠ i in τ.𝒰, ∀ u v, IsIntegral ℤ (a i u v)) :
    Entries (W.Integral V) a := fun _ e => AllFields.integral_of_isIntegral (infty_inf m) (h e) ((k.and e).mono fun _ ⟨k, u, v, e⟩ => e ▸ k u v)

end RankTwoForms.Planes.Codes
