import Gln.GaussianModel.RankTwo.Planes.Matrices.Entries

namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Matrix Topology NumberField
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Motives.Fields (layer layer_mono exists_mem_layer)
variable {τ : Scale} {ι ι' : τ → Type} {x y : τ → Qbar} {m n : τ → ℕ} {K : Type} [Field K] [NumberField K]

def Short (n : τ → ℕ) : Prop := ∃ C : ℕ, ∀ᶠ i in τ.𝒰, n i ≤ C * τ.N i

namespace Width
variable (Q : Width τ)

theorem cast_pos (i) : (0 : ℝ) < Q i := mod_cast Q.pos i
theorem tendsto_cast : Tendsto (fun i => (Q i : ℝ)) τ.𝒰 atTop := tendsto_natCast_atTop_atTop.comp Q.tendsto
theorem ratio_floor {t : ℝ} (h : 0 ≤ t) : Q.Ratio (fun i => ⌊t * Q i⌋₊) t := (tendsto_nat_floor_mul_div_atTop h).comp Q.tendsto_cast
theorem ratio_ceil {t : ℝ} (h : 0 ≤ t) : Q.Ratio (fun i => ⌈t * Q i⌉₊) t := (tendsto_nat_ceil_mul_div_atTop h).comp Q.tendsto_cast
theorem ratio_const (c : ℕ) : Q.Ratio (fun _ => c) 0 := Q.tendsto_cast.const_div_atTop _
theorem ratio_self : Q.Ratio Q 1 := by simp [Ratio, (Q.pos _).ne']
theorem ratio_add {s t} (h : Q.Ratio m s) (h' : Q.Ratio n t) : Q.Ratio (fun i => m i + n i) (s + t) := by simpa [Ratio, add_div] using h.add h'
theorem ratio_mul {t} (c : ℕ) (h : Q.Ratio n t) : Q.Ratio (fun i => c * n i) (c * t) := by simpa [Ratio, mul_div_assoc] using h.const_mul (c : ℝ)
theorem ratio_nonneg {t} (h : Q.Ratio n t) : 0 ≤ t := ge_of_tendsto' h fun _ => by positivity

theorem ratio_le {s t} (h : Q.Ratio m s) (h' : Q.Ratio n t) (l : ∀ᶠ i in τ.𝒰, m i ≤ n i) : s ≤ t :=
  le_of_tendsto_of_tendsto h h' (l.mono fun i l => by dsimp only; gcongr)

theorem exists_ratio {C : ℕ} (h : ∀ᶠ i in τ.𝒰, n i ≤ C * Q i) : ∃ t, Q.Ratio n t :=
  ((isCompact_Icc (a := (0 : ℝ)) (b := C)).ultrafilter_le_nhds' (τ.𝒰.map fun i => (n i / Q i : ℝ))
    (h.mono fun i h => ⟨by positivity, (div_le_iff₀ (Q.cast_pos i)).2 (mod_cast h)⟩)).imp fun _ h => h.2

end Width

theorem Short.exists_ratio (h : Short n) : ∃ t, (Width.N τ).Ratio n t := (Width.N τ).exists_ratio h.choose_spec

theorem Short.of_ratio {t} (h : (Width.N τ).Ratio n t) : Short n := (exists_nat_gt t).imp fun _ l =>
  (h.eventually_le_const l).mono fun i h => mod_cast (div_le_iff₀ ((Width.N τ).cast_pos i)).1 h

theorem Short.mono (h : Short n) (l : ∀ᶠ i in τ.𝒰, m i ≤ n i) : Short m := h.imp fun _ h => (l.and h).mono fun _ h => h.1.trans h.2
theorem Short.const (c : ℕ) : Short fun _ : τ => c := .of_ratio (Width.ratio_const _ c)

theorem Short.add (h : Short m) (h' : Short n) : Short fun i => m i + n i :=
  .of_ratio (Width.ratio_add _ h.exists_ratio.choose_spec h'.exists_ratio.choose_spec)

theorem Short.mul (c : ℕ) (h : Short n) : Short fun i => c * n i := .of_ratio (Width.ratio_mul _ c h.exists_ratio.choose_spec)

namespace Adm

theorem eventually_layer (e : K →+* Qbar) : ∀ᶠ n in atTop, ∃ f : K →+* layer n, (algebraMap (layer n) Qbar).comp f = e := by
  let b := Module.finBasis ℚ K
  filter_upwards [eventually_all.2 fun j => let ⟨n, h⟩ := exists_mem_layer (e (b j)); (eventually_ge_atTop n).mono fun _ l => layer_mono l h] with n h
  refine ⟨e.codRestrict (layer n) fun y => ?_, rfl⟩
  rw [← b.sum_repr y, map_sum]
  exact sum_mem fun j _ => by rw [Rat.smul_def, map_mul, map_ratCast]; exact mul_mem (SubfieldClass.ratCast_mem ..) (h j)

def box (e : K →+* Qbar) (D : Spot K →₀ ℝ) (N : ℕ) : Set Qbar := {x | ∃ y, e y = x ∧ ∀ v, Spot.abs v y ≤ Real.exp (D v * N)}

theorem box_mono (e : K →+* Qbar) : Monotone (box e) := fun _ _ l _ _ ⟨y, e, h⟩ => ⟨y, e, fun v => (h v).trans (by gcongr; exact l v)⟩

def Boxed (B : ℕ → Set Qbar) : Prop := ∀ᶠ n in atTop, ∃ D, B ≤ box (algebraMap (layer n) Qbar) D

theorem boxed (e : K →+* Qbar) (D) : Boxed (box e D) := (eventually_layer e).mono fun n ⟨f, h⟩ => ⟨Adic.liftSize f D, fun N x ⟨y, k, l⟩ =>
  ⟨f y, by rw [← k, ← h]; rfl, fun v => by rw [Adic.liftSize_apply, mul_assoc]; exact Motives.Fields.NumberFieldEmbedding.abs_map_le f v (l _)⟩⟩

theorem Boxed.sup {B C} (h : Boxed B) (h' : Boxed C) : Boxed (B ⊔ C) := (h.and h').mono fun _ ⟨⟨D, h⟩, E, h'⟩ =>
  ⟨D ⊔ E, sup_le (h.trans (box_mono _ le_sup_left)) (h'.trans (box_mono _ le_sup_right))⟩

instance : Countable (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  have : Countable (𝓞 K) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  have : Countable (Ideal (𝓞 K)) := Function.Surjective.countable (f := fun s : Finset (𝓞 K) => Ideal.span s) fun I => IsNoetherian.noetherian I
  Function.Injective.countable fun _ _ => IsDedekindDomain.HeightOneSpectrum.ext

theorem exists_chain : ∃ B : ℕ → ℕ → Set Qbar, Monotone B ∧ (∀ m, Boxed (B m)) ∧ ∀ C, Boxed C → ∃ m, C ≤ B m := by
  have : Nonempty (Σ n, Spot (layer n) →₀ ℕ) := ⟨⟨0, 0⟩⟩
  obtain ⟨f, s⟩ := exists_surjective_nat (Σ n, Spot (layer n) →₀ ℕ)
  let B (t : Σ n, Spot (layer n) →₀ ℕ) := box (algebraMap (layer t.1) Qbar) (t.2.mapRange Nat.cast Nat.cast_zero)
  refine ⟨partialSups (B ∘ f), (partialSups _).mono, fun m => Finset.sup'_induction Finset.nonempty_Iic _ (fun _ h _ => h.sup) fun _ _ => boxed _ _, fun C h => ?_⟩
  obtain ⟨n, D, h⟩ := h.exists
  obtain ⟨m, e⟩ := s ⟨n, D.mapRange Nat.ceil Nat.ceil_zero⟩
  refine ⟨m, h.trans (.trans ?_ (le_partialSups _ m))⟩
  rw [Function.comp_apply, e]; exact box_mono _ fun _ => Nat.le_ceil _

theorem uniform {s : τ → Set Qbar} (h : ∀ x, (∀ᶠ i in τ.𝒰, x i ∈ s i) → Adm x) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (e : K →+* Qbar) (D : _), ∀ᶠ i in τ.𝒰, s i ⊆ box e D (τ.N i) := by
  obtain ⟨B, mono, b, big⟩ := exists_chain
  suffices ∃ m, ∀ᶠ i in τ.𝒰, s i ⊆ B m (τ.N i) from
    let ⟨m, h⟩ := this; let ⟨n, D, l⟩ := (b m).exists; ⟨_, _, inferInstance, _, D, h.mono fun _ h => h.trans (l _)⟩
  by_contra n
  simp only [not_exists, ← Ultrafilter.eventually_not, Set.not_subset] at n
  obtain ⟨m, t, n⟩ := τ.exists_slow n
  obtain ⟨x, n⟩ := n.choice
  obtain ⟨K, _, _, e, D, h⟩ := h x (n.mono fun _ h => h.1)
  obtain ⟨k, l⟩ := big _ (boxed e D)
  obtain ⟨i, n, h, t⟩ := (n.and (h.and (t.eventually_ge_atTop k))).exists
  exact n.2 (mono t _ (l _ h))

end Adm

instance : RingClosed (Adm (τ := τ)) where
  congr := fun ⟨_, _, _, e, D, h⟩ k => ⟨_, _, _, e, D, (h.and k).mono fun _ h => h.2 ▸ h.1⟩
  neg := fun ⟨_, _, _, e, D, h⟩ => ⟨_, _, _, e, D, h.mono fun _ ⟨y, h⟩ => ⟨-y, by simpa⟩⟩
  one := ⟨ℚ, _, inferInstance, Rat.castHom _, 0, .of_forall fun _ => ⟨1, by simp⟩⟩
  mul := fun ⟨_, _, _, e, D, h⟩ ⟨_, _, _, e', D', h'⟩ => by
    obtain ⟨n, ⟨E, l⟩, E', l'⟩ := ((Adm.boxed e D).and (Adm.boxed e' D')).exists
    refine ⟨_, _, inferInstance, algebraMap (layer n) Qbar, E + E', (h.and h').mono fun i h => ?_⟩
    obtain ⟨⟨y, a, b⟩, z, c, d⟩ := And.intro (l _ h.1) (l' _ h.2)
    exact ⟨y * z, by rw [map_mul, a, c], fun v => (Adic.abs_mul_le_exp (b v) (d v)).trans_eq (by simp [add_mul])⟩
  long_sum {_ s f} p h := by
    obtain ⟨K, _, _, e, D, h⟩ := Adm.uniform (s := fun i => {x | ∃ u ∈ s i, f i u = x}) h
    refine ⟨K, _, inferInstance, e, .single none (Module.finrank ℚ K) + D, ?_⟩
    filter_upwards [h, p.le_exp one_pos] with i h l
    choose! y a b using fun u m => @h (f i u) ⟨u, m, rfl⟩
    exact ⟨∑ u ∈ s i, y u, (map_sum ..).trans (Finset.sum_congr rfl a), fun v => by simpa [add_mul] using v.abs_sum_le _ y l fun u m => b u m v⟩

theorem Entries.of_admissible (e : K →+* Qbar) {a : ∀ i, Matrix (ι' i) (ι i) K} (h : Adic.Admissible a) : Entries Adm fun i => (a i).map e :=
  fun _ k => let ⟨D, h⟩ := h; ⟨K, _, inferInstance, e, D, (h.and k).mono fun _ ⟨h, u, v, k⟩ => ⟨_, k, (h · u v)⟩⟩

theorem Entries.exists_admissible {a : ∀ i, Matrix (ι' i) (ι i) Qbar} (h : Entries Adm a) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (e : K →+* Qbar)
    (b : ∀ i, Matrix (ι' i) (ι i) K), Adic.Admissible b ∧ ∀ᶠ i in τ.𝒰, a i = (b i).map e := by
  obtain ⟨K, _, _, e, D, h⟩ := Adm.uniform (s := fun i => {x | ∃ u v, a i u v = x}) h
  refine ⟨K, _, inferInstance, e, fun i => (a i).map (Function.invFun e), ⟨D, h.mono fun i h w u v => ?_⟩, h.mono fun i h => Matrix.ext fun u v => ?_⟩
  all_goals obtain ⟨y, k, l⟩ := h ⟨u, v, rfl⟩; simp [← k, Function.leftInverse_invFun e.injective y, l]

theorem house_le_of_conj (e : K →+* Qbar) {y : K} {c : ℝ} (p : 0 ≤ c) (h : ∀ σ : Qbar →+* ℂ, ‖σ (e y)‖ ≤ c) : house y ≤ c := by
  let _ := e.toAlgebra
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K Qbar := .tower_top (K := ℚ) K
  exact (pi_norm_le_iff_of_nonneg p).2 fun φ => (congrArg _ (ComplexEmbedding.lift_algebraMap_apply (K := Qbar) φ y)).ge.trans (h _)

namespace Adm
theorem congr (h : Adm x) (e : ∀ᶠ i in τ.𝒰, x i = y i) : Adm y := SumClosed.congr h e
theorem neg (h : Adm x) : Adm fun i => -x i := SumClosed.neg h
theorem add (h : Adm x) (h' : Adm y) : Adm fun i => x i + y i := SumClosed.add h h'
theorem sub (h : Adm x) (h' : Adm y) : Adm fun i => x i - y i := SumClosed.sub h h'
theorem mul (h : Adm x) (h' : Adm y) : Adm fun i => x i * y i := RingClosed.mul h h'

theorem of_admissible (e : K →+* Qbar) {y : τ → K} (h : Adic.Admissible (Adic.asMatrix y)) : Adm fun i => e (y i) := (Entries.of_admissible e h).entry 0 0

theorem pow (c : Qbar) (h : Short n) : Adm fun i => c ^ n i := by
  obtain ⟨⟨k, m⟩, C, h⟩ := And.intro (exists_mem_layer c) h
  simpa using of_admissible (algebraMap (layer k) Qbar) (.pow ⟨c, m⟩ (n := n) (C := C) (h.mono fun _ h => mod_cast h))

theorem const (c : Qbar) : Adm fun _ : τ => c := by simpa using pow c (.const (τ := τ) 1)

theorem int {n : τ → ℤ} {C : ℝ} (h : ∀ᶠ i in τ.𝒰, |(n i : ℝ)| ≤ Real.exp (C * τ.N i)) : Adm fun i => (n i : Qbar) := by
  simpa using of_admissible (Rat.castHom _) (y := fun i => n i) (Adic.Below.of_isIntegral (C := C)
    (h.mono fun i h _ _ => ⟨isIntegral_intCast _, by simpa⟩)).admissible

theorem choose (h : Short n) (k : τ → ℕ) : Adm fun i => ((n i).choose (k i) : Qbar) := by
  obtain ⟨C, h⟩ := h
  simpa using int (n := fun i => (n i).choose (k i)) (C := C) (h.mono fun i h => calc
    _ ≤ (2 : ℝ) ^ n i := mod_cast Nat.choose_le_two_pow ..
    _ ≤ Real.exp 1 ^ n i := by gcongr; linarith [Real.add_one_le_exp 1]
    _ ≤ _ := by rw [Real.exp_one_pow]; gcongr; exact mod_cast h)

theorem of_conj (K : Subfield Qbar) [NumberField K] {c : ℝ}
    (h : ∀ᶠ i in τ.𝒰, x i ∈ K ∧ IsIntegral ℤ (x i) ∧ ∀ σ : Qbar →+* ℂ, ‖σ (x i)‖ ≤ Real.exp (c * τ.N i)) : Adm x := by
  obtain ⟨y, e⟩ := (h.mono fun i h => (⟨⟨_, h.1⟩, rfl⟩ : ∃ y, K.subtype y = x i)).choice
  refine (of_admissible K.subtype (Adic.Below.of_isIntegral (C := c) ((h.and e).mono fun i ⟨h, e⟩ _ _ => ?_)).admissible).congr e
  rw [← e] at h
  exact ⟨(isIntegral_algHom_iff K.subtype.toIntAlgHom K.subtype.injective).1 h.2.1, house_le_of_conj _ (Real.exp_nonneg _) h.2.2⟩

end Adm
end RankTwoForms.Planes
