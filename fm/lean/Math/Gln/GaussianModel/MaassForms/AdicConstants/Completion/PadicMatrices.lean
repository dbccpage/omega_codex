import Gln.GaussianModel.MaassForms.AdicConstants.Completion.GeneralPlace
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.RationalApproximation
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Basic

noncomputable section
namespace Maass.Adic
open Filter GaussianFoundations GaussianFoundations.Galois Matrix
open scoped Kronecker

section
variable {σ : Scale} {ι κ : σ → Type} {E : Type} [NormedField E] {a b : ∀ i, Matrix (ι i) (ι i) E} {C D : ℝ}

def BoundedBy (a : ∀ i, Matrix (ι i) (ι i) E) (C : ℝ) : Prop := ∀ᶠ i in σ.𝒰, ∀ u v, ‖a i u v‖ ≤ Real.exp (C * σ.N i)

theorem BoundedBy.congr (h : BoundedBy a C) (e : ∀ i, a i = b i) (e' : C = D := by ring) : BoundedBy b D := e' ▸ funext e ▸ h

theorem BoundedBy.kronecker {b : ∀ i, Matrix (κ i) (κ i) E} (h : BoundedBy a C) (h' : BoundedBy b D) : BoundedBy (fun i => a i ⊗ₖ b i) (C + D) := by
  filter_upwards [h, h'] with i h h' u v
  grw [kroneckerMap_apply, norm_mul, h, h', add_mul, Real.exp_add]

variable [IsUltrametricDist E]

theorem BoundedBy.add (h : BoundedBy a C) (h' : BoundedBy b D) (e : C = D := by ring) : BoundedBy (fun i => a i + b i) C := by
  filter_upwards [h, e ▸ h'] with i h h' u v using (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h u v) (h' u v))

theorem BoundedBy.sub (h : BoundedBy a C) (h' : BoundedBy b C) : BoundedBy (fun i => a i - b i) C := by
  simpa only [sub_eq_add_neg] using h.add (b := fun i => -b i) (D := C) (by simpa [BoundedBy] using h')

theorem BoundedBy.mul [∀ i, Fintype (ι i)] (h : BoundedBy a C) (h' : BoundedBy b D) : BoundedBy (fun i => a i * b i) (C + D) := by
  filter_upwards [h, h'] with i h h' u v
  rw [add_mul, Real.exp_add]; exact norm_dotProduct_le (Real.exp_nonneg _) (Real.exp_nonneg _) (h u) (h' · v)

end

variable {τ : Scale} {𝒱 : Ultrafilter ℕ} {ι κ : τ.outer 𝒱 → Type} {L k : Lin} [World L] [Tensor k] {F : Type} [Field F] [NumberField F]
  (ℓ : ℕ) [Fact ℓ.Prime] (𝓦 : Wide τ ℚ L)

def spot : Spot ℚ := (exists_spot ℓ).choose

theorem Admissible.bounded {ι : τ → Type} {a : ∀ i, Matrix (ι i) (ι i) ℚ} : Admissible a → Bounded fun i => (a i).map (algebraMap ℚ ℚ_[ℓ])
  | ⟨D, h⟩ => let ⟨c, p, e⟩ := (exists_spot ℓ).choose_spec
    ⟨D (spot ℓ) / c, h.mono fun _ h u v => (e ..).1 ((h (spot ℓ) u v).trans_eq (by field_simp))⟩

theorem exists_hasSize : ∃ c > (0 : ℝ), ∀ {ι : τ → Type} (R : Chart ι) {a C}, Admissible a → BoundedBy (fun i => (a i).map (algebraMap ℚ ℚ_[ℓ])) C →
    HasSize 𝓦 (spot ℓ) (𝓦.act (R.kernel a)) (c * C) := by
  classical
  obtain ⟨c, p, e⟩ := (exists_spot ℓ).choose_spec
  refine ⟨c, p, fun R a C h b => ?_⟩
  obtain ⟨D, d⟩ := id h
  refine ⟨𝓦.bdl_graph R h, D.update (spot ℓ) (c * C), by simp, 𝓦.deg_graph R h (Below.sizeLe ?_)⟩
  filter_upwards [d, b] with i d b w u v
  obtain rfl | n := eq_or_ne w (spot ℓ)
  exacts [((e ..).2 (b u v)).trans_eq (by simp [mul_assoc]), by simpa [n] using d w u v]

def Levelwise (a : ∀ i, Matrix (ι i) (ι i) F) : Prop := ∀ m, Admissible fun i : τ => a (m, i)

abbrev levels (𝓜 : Matrices τ F Admissible L) (R : Chart ι) (a : ∀ i, Matrix (ι i) (ι i) F) (m : ℕ) : L.Map Unit Unit :=
  𝓜.act ((R.slice m).kernel fun i => a (m, i))

variable {ℓ 𝓦} {hat : Point (FieldUltrapower 𝒱 L) k} (deep : IsDeep 𝓦 (spot ℓ) hat) (free : (𝒱 : Filter ℕ) ≤ atTop)

private def Near (b : ∀ i, Matrix (ι i) (ι i) ℚ) (a : ∀ i, Matrix (ι i) (ι i) ℚ_[ℓ]) : Prop := ∀ C, BoundedBy (fun i => (b i).map (algebraMap ℚ _) - a i) C

private theorem Near.bounded {a : ∀ i, Matrix (ι i) (ι i) ℚ_[ℓ]} {b} (n : Near b a) (h : Bounded a) : ∃ C, BoundedBy (fun i => (b i).map (algebraMap ℚ ℚ_[ℓ])) C :=
  h.imp fun C h => ((n C).add h).congr (by simp)

include deep free

private theorem exists_act : ∃ T : (∀ i, (τ.outer 𝒱).BasisConfiguration i → (τ.outer 𝒱).BasisConfiguration i → ℚ_[ℓ]) → k.Map Unit Unit,
    ∀ {ι : τ.outer 𝒱 → Type} {a : ∀ i, Matrix (ι i) (ι i) ℚ_[ℓ]}, Bounded a → (∃ b, Levelwise b ∧ Near b a) ∧ ∀ (R : Chart ι) b,
      (∀ m, (∀ᶠ i in τ.𝒰, Nonempty ((R.slice m).Copy i)) → Admissible fun i : τ => b (m, i)) → Near b a → Reduces hat (levels 𝓦.toMatrices R b) (T (R.kernel a)) := by
  choose φ z adm near using fun m : ℕ => exists_approx ℓ τ m
  obtain ⟨c, p, size⟩ := exists_hasSize ℓ 𝓦
  refine ⟨fun a => Classical.epsilon (Reduces hat fun m => 𝓦.act fun i x y => φ m i (a (m, i) x y)), fun {ι a} h => ?_⟩
  have n : Near (fun i : τ.outer 𝒱 => (a i).map (φ i.1 i.2)) a := fun C => by
    obtain ⟨D, h⟩ := h
    have : ∀ᶠ i : ℕ × τ in (τ.outer 𝒱).𝒰, max D (-C) ≤ i.1 :=
      Scale.eventually_outer.2 (((tendsto_natCast_atTop_atTop.mono_left free).eventually_ge_atTop _).mono fun _ l => .of_forall fun _ => l)
    filter_upwards [h, this] with i h l u v
    rw [max_le_iff, neg_le] at l
    exact (near _ _ _ ((h u v).trans (by grw [l.1]))).trans (by grw [l.2])
  refine ⟨⟨_, fun m => adm m _, n⟩, fun R b s n' => ?_⟩
  obtain ⟨C, l⟩ := n.bounded h
  have x := Classical.epsilon_spec (deep.bounded ((Scale.eventually_outer.1 l).mono fun m => size (R.slice m) (adm m fun i => a (m, i))))
  have y : Reduces hat (fun m => levels 𝓦.toMatrices R b m - levels 𝓦.toMatrices R (fun i => (a i).map (φ i.1 i.2)) m) 0 := deep.null fun C => by
    filter_upwards [Scale.eventually_outer.1 ((n' (C / c)).sub (n _))] with m l
    rw [← mul_div_cancel₀ C p.ne']
    by_cases e : ∀ᶠ i in τ.𝒰, Nonempty ((R.slice m).Copy i)
    · rw [← 𝓦.act_sub _ (s m e) (adm m _)]; exact size _ ((s m e).sub (adm m _)) (by simpa [BoundedBy] using l)
    · simpa [levels, 𝓦.act_of_isEmpty _ e] using size (R.slice m) (C := C / c) .zero (by simp [BoundedBy, Real.exp_nonneg])
  convert y.add x using 1
  · simp
  · simp only [zero_add, fun m => (R.slice m).kernel_map (fun i => a (m, i)) (φ m) (z m)]; rfl

theorem exists_padic : ∃ 𝒜 : Adic (τ.outer 𝒱) ℚ_[ℓ] k, ∀ {ι : τ.outer 𝒱 → Type} (R : Chart ι) {a}, Levelwise a →
    (Bounded fun i => (a i).map (algebraMap ℚ ℚ_[ℓ])) → Reduces hat (levels 𝓦.toMatrices R a) (𝒜.act (R.kernel fun i => (a i).map (algebraMap ℚ _))) := by
  obtain ⟨T, t⟩ := exists_act deep free
  have red {ι : τ.outer 𝒱 → Type} (R : Chart ι) {a b} (h : Bounded a) (l : Levelwise b) := (t h).2 R b fun m _ => l m
  refine ⟨⟨⟨T, ?_, fun R _ _ h h' e => ?_, fun R _ _ h h' => ?_, fun R _ _ h h' => ?_, fun R R' d _ _ h h' => ?_, fun R g _ h => ?_⟩, fun R _ h => ?_⟩,
    fun R a l h => red R h l (by simp [Near, BoundedBy, Real.exp_nonneg])⟩
  · exact (red (.unit _) (b := fun _ => 1) Bounded.one (fun _ => .one) (by simp [Near, BoundedBy, Real.exp_nonneg])).unique (Reduces.one.congr fun _ => 𝓦.act_unit.symm)
  rotate_right
  · refine (red R (b := fun _ => 0) (bounded_iff.2 h.moderate) (fun _ => .zero) fun C => (h C).mono (by simp)).unique (Reduces.zero.congr (by simp))
  all_goals obtain ⟨b, l, n⟩ := (t h).1
  rotate_right
  · exact (red R h l n).perm (red _ h l n) fun m => 𝓦.perm_act _ g (l m)
  · exact (red R h l n).unique (red R h' l fun C => ((n C).and e).mono fun _ h => by simpa only [h.2] using h.1)
  all_goals obtain ⟨b', l', n'⟩ := (t h').1
  · refine (red R (b := fun i => b i + b' i) (h.add h') (fun m => (l m).add (l' m)) fun C => ((n C).add (n' C)).congr fun i => ?_).unique
      (((red R h l n).add (red R h' l' n')).congr fun m => (𝓦.act_add _ (l m) (l' m)).symm)
    ext; simp; ring
  all_goals obtain ⟨C, p⟩ := id h; obtain ⟨C', p'⟩ := n'.bounded h'
  · refine ((t (h.mul h')).2 R (fun i => b i * b' i) (fun m e => (l m).mul (l' m) ((R.slice m).poly e))
      fun D => (((n (D - C')).mul p').add (BoundedBy.mul p (n' (D - C)))).congr fun i => ?_).unique
      (((red R h l n).mul (red R h' l' n')).congr fun m => (𝓦.act_mul _ (l m) (l' m)).symm)
    rw [Matrix.map_mul]; noncomm_ring
  · refine (red _ (b := fun i => b i ⊗ₖ b' i) (h.kronecker h') (fun m => (l m).kronecker (l' m))
      fun D => (((n (D - C')).kronecker p').add (BoundedBy.kronecker p (n' (D - C)))).congr fun i => ?_).unique
      (((red R h l n).mul (red R' h' l' n')).congr fun m => (𝓦.act_tens _ _ d (l m) (l' m)).symm)
    ext; simp; ring

end Maass.Adic
