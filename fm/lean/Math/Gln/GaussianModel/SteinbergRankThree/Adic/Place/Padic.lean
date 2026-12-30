import Gln.GaussianModel.SteinbergRankThree.Adic.Place.Defs

noncomputable section

namespace SteinbergRankThree.Place
open Filter GaussianFoundations.Galois Maass Maass.Adic Matrix Half
open GaussianFoundations hiding Admissible SizeLe
open scoped Kronecker

variable [Datum] {τ : Scale} {𝒱 : Ultrafilter ℕ} {ι : τ.outer 𝒱 → Type} {L k : Lin} [World L] [Tensor k] (𝓦 : Wide τ ℚ L) {C : ℝ}

theorem abs_ellSpot (x : ℚ) : ellSpot.abs x = ‖(x : ℚ_[ℓ])‖ := by
  obtain ⟨w, c, p, e⟩ := exists_spot ℓ
  have a := Reduction.ValuationRanks.Valuations.abs_zpow ⟨ℓ, Fact.out⟩ w 1
  have l := log_pos
  have (r : ℝ) : Reduction.ValuationRanks.Valuations.sizes ⟨ℓ, Fact.out⟩ w * Real.log ℓ / c ≤ r ↔ -Real.log ℓ ≤ r := by
    rw [div_le_iff₀' p, ← Real.exp_le_exp, ← Real.exp_le_exp (y := r), Real.exp_neg, Real.exp_log (mod_cast ell_pos)]
    simpa [show w.abs ℓ = _ by simpa using a] using e ℓ r
  have s : Reduction.ValuationRanks.Valuations.sizes ⟨ℓ, Fact.out⟩ w = -c := by
    have := eq_of_forall_ge_iff this; field_simp at this; exact this
  obtain ⟨rfl, rfl⟩ : ellSpot = w ∧ c = 1 := by
    classical
    simp only [Reduction.ValuationRanks.Valuations.sizes, Finsupp.sub_apply, Finsupp.single_apply] at s
    split_ifs at s with _ _ n <;> first | exact ⟨n, by linarith⟩ | (exfalso; linarith)
  have z : 0 ≤ ellSpot.abs x := apply_nonneg (NumberField.HeightOneSpectrum.adicAbv ℚ _) x
  replace e {r : ℝ} (p : 0 < r) : ellSpot.abs x ≤ r ↔ ‖(x : ℚ_[ℓ])‖ ≤ r := by simpa only [one_mul, Real.exp_log p] using e x r.log
  exact le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r h => (e ((norm_nonneg _).trans_lt h)).2 h.le)
    (le_of_forall_gt_imp_ge_of_dense fun r h => (e (z.trans_lt h)).1 h.le)

theorem hasSize_act {ι : τ → Type} (R : Chart ι) {a} (h : Admissible a) (b : BoundedBy (fun i => (a i).map (algebraMap ℚ ℚ_[ℓ])) C) :
    HasSize 𝓦 ellSpot (𝓦.act (R.kernel a)) C := by
  classical
  obtain ⟨D, d⟩ := id h
  refine ⟨𝓦.bdl_graph R h, D.update ellSpot C, by simp, 𝓦.deg_graph R h (Below.sizeLe ?_)⟩
  filter_upwards [d, b] with i d b w u v
  obtain rfl | n := eq_or_ne w ellSpot
  exacts [(abs_ellSpot _).trans_le ((b u v).trans_eq (by simp)), by simpa [n] using d w u v]

structure IsDeep (hat : Point (FieldUltrapower 𝒱 L) k) : Prop where
  free : (𝒱 : Filter ℕ) ≤ atTop
  bounded {f : ℕ → L.Map Unit Unit} {C} : (∀ᶠ m in 𝒱, HasSize 𝓦 ellSpot (f m) C) → ∃ g, Reduces hat f g
  null {f : ℕ → L.Map Unit Unit} : (∀ C, ∀ᶠ m in 𝒱, HasSize 𝓦 ellSpot (f m) C) → Reduces hat f 0

def Near (b : ∀ i, Matrix (ι i) (ι i) ℚ) (a : ∀ i, Matrix (ι i) (ι i) ℚ_[ℓ]) : Prop := ∀ C, BoundedBy (fun i => (b i).map (algebraMap ℚ _) - a i) C

theorem Near.boundedBy {a : ∀ i, Matrix (ι i) (ι i) ℚ_[ℓ]} {b} (n : Near b a) (h : BoundedBy a C) : BoundedBy (fun i => (b i).map (algebraMap ℚ ℚ_[ℓ])) C :=
  ((n C).add h).congr (by simp)

variable (τ) in
theorem exists_near (free : (𝒱 : Filter ℕ) ≤ atTop) : ∃ φ : τ.outer 𝒱 → ℚ_[ℓ] → ℚ, (∀ i, φ i 0 = 0) ∧
    ∀ {ι : τ.outer 𝒱 → Type} {a : ∀ i, Matrix (ι i) (ι i) ℚ_[ℓ]}, Bounded a → (Levelwise fun i => (a i).map (φ i)) ∧ Near (fun i => (a i).map (φ i)) a := by
  choose φ z adm near using fun m : ℕ => exists_approx ℓ τ m
  refine ⟨fun i => φ i.1 i.2, fun _ => z .., fun ⟨D, h⟩ => ⟨fun m => adm m _, fun C => ?_⟩⟩
  have : ∀ᶠ i : ℕ × τ in (τ.outer 𝒱).𝒰, max D (-C) ≤ i.1 :=
    Scale.eventually_outer.2 (((tendsto_natCast_atTop_atTop.mono_left free).eventually_ge_atTop _).mono fun _ l => .of_forall fun _ => l)
  filter_upwards [h, this] with i h l u v
  rw [max_le_iff, neg_le] at l
  exact (near _ _ _ ((h u v).trans (by grw [l.1]))).trans (by grw [l.2])

variable {𝓦} {hat : Point (FieldUltrapower 𝒱 L) k} (deep : IsDeep 𝓦 hat)
include deep

private theorem exists_act : ∃ T : (∀ i, (τ.outer 𝒱).BasisConfiguration i → (τ.outer 𝒱).BasisConfiguration i → ℚ_[ℓ]) → k.Map Unit Unit,
    ∀ {ι : τ.outer 𝒱 → Type} {a : ∀ i, Matrix (ι i) (ι i) ℚ_[ℓ]}, Bounded a → (∃ b, Levelwise b ∧ Near b a) ∧ ∀ (R : Chart ι) b,
      (∀ m, (∀ᶠ i in τ.𝒰, Nonempty ((R.slice m).Copy i)) → Admissible fun i : τ => b (m, i)) → Near b a → Reduces hat (levels 𝓦.toMatrices R b) (T (R.kernel a)) := by
  obtain ⟨φ, z, near⟩ := exists_near τ deep.free
  refine ⟨fun a => Classical.epsilon (Reduces hat fun m => 𝓦.act fun i x y => φ (m, i) (a (m, i) x y)), fun {ι a} h => ⟨⟨_, near h⟩, fun R b s n' => ?_⟩⟩
  obtain ⟨adm, n⟩ := near h
  obtain ⟨C, l⟩ := h
  have x := Classical.epsilon_spec (deep.bounded ((Scale.eventually_outer.1 (n.boundedBy l)).mono fun m => hasSize_act 𝓦 (R.slice m) (adm m)))
  have y : Reduces hat (fun m => levels 𝓦.toMatrices R b m - levels 𝓦.toMatrices R (fun i => (a i).map (φ i)) m) 0 := deep.null fun C => by
    filter_upwards [Scale.eventually_outer.1 ((n' C).sub (n _))] with m l
    by_cases e : ∀ᶠ i in τ.𝒰, Nonempty ((R.slice m).Copy i)
    · rw [← 𝓦.act_sub _ (s m e) (adm m)]; exact hasSize_act _ _ ((s m e).sub (adm m)) (by simpa [BoundedBy] using l)
    · simpa [levels, 𝓦.act_of_isEmpty _ e] using hasSize_act 𝓦 (R.slice m) (C := C) .zero (by simp [BoundedBy, Real.exp_nonneg])
  convert y.add x using 1
  · simp
  · simp only [zero_add, fun m => (R.slice m).kernel_map (fun i => a (m, i)) (fun i => φ (m, i)) fun _ => z _]; rfl

theorem IsDeep.exists_padic : ∃ 𝒜 : Adic (τ.outer 𝒱) ℚ_[ℓ] k, ∀ {ι : τ.outer 𝒱 → Type} (R : Chart ι) {a b}, Bounded a → Levelwise b → Near b a →
    Reduces hat (levels 𝓦.toMatrices R b) (𝒜.act (R.kernel a)) := by
  obtain ⟨T, t⟩ := exists_act deep
  have red {ι : τ.outer 𝒱 → Type} (R : Chart ι) {a b} (h : Bounded a) (l : Levelwise b) := (t h).2 R b fun m _ => l m
  refine ⟨⟨⟨T, ?_, fun R _ _ h h' e => ?_, fun R _ _ h h' => ?_, fun R _ _ h h' => ?_, fun R R' d _ _ h h' => ?_, fun R g _ h => ?_⟩, fun R _ h => ?_⟩, red⟩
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
  all_goals obtain ⟨C, p⟩ := id h; obtain ⟨C', p'⟩ := id h'; replace p' := n'.boundedBy p'
  · refine ((t (h.mul h')).2 R (fun i => b i * b' i) (fun m e => (l m).mul (l' m) ((R.slice m).poly e))
      fun D => (((n (D - C')).mul p').add (BoundedBy.mul p (n' (D - C)))).congr fun i => ?_).unique
      (((red R h l n).mul (red R h' l' n')).congr fun m => (𝓦.act_mul _ (l m) (l' m)).symm)
    rw [Matrix.map_mul]; noncomm_ring
  · refine (red _ (b := fun i => b i ⊗ₖ b' i) (h.kronecker h') (fun m => (l m).kronecker (l' m))
      fun D => (((n (D - C')).kronecker p').add (BoundedBy.kronecker p (n' (D - C)))).congr fun i => ?_).unique
      (((red R h l n).mul (red R' h' l' n')).congr fun m => (𝓦.act_tens _ _ d (l m) (l' m)).symm)
    ext; simp; ring

end SteinbergRankThree.Place
