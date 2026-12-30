import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticCharacter.QuadraticReciprocity

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Quadratic
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped Classical
attribute [-simp] Valued.toNormedField.norm_le_one_iff Valued.toNormedField.norm_lt_one_iff Valued.toNormedField.norm_le_iff
variable {E : Type} [Field E] [NumberField E] {c : E} {u v : Place E}

theorem exists_tame {K F : Type} [Field K] [NormedField F] [IsUltrametricDist F] (ι : K →+* F) (dense : DenseRange ι) (σ : Kˣ →* ℂ)
    (tame : ∀ a : Kˣ, ‖ι a - 1‖ < 1 → σ a = 1) :
    ∃ χ : Fˣ →* ℂ, (∀ (a : Kˣ) x, x.1 = ι a → χ x = σ a) ∧ (∀ x, ∃ a, χ x = σ a) ∧ ∀ x, ‖x.1 - 1‖ < 1 → χ x = 1 := by
  let π := QuotientGroup.mk' (near F one_pos).toSubgroup
  have ker (x) : π x = 1 ↔ ‖x.1 - 1‖ < 1 := (QuotientGroup.eq_one_iff x).trans (and_iff_right_of_imp fun h => by
    simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x.1 - 1) (y := 1) (by simpa using h.ne))
  let f := π.comp (Units.map ι.toMonoidHom)
  have onto : Function.Surjective f := (QuotientGroup.mk'_surjective _).forall.2 fun x => by
    obtain ⟨a, h⟩ := dense.exists_dist_lt x.1 x.norm_pos
    lift a to Kˣ using Ne.isUnit (by rintro rfl; simp at h)
    refine ⟨a, div_eq_one.1 ((map_div π (a.map ι.toMonoidHom) x).symm.trans ((ker _).2 ?_))⟩
    rwa [Units.val_div_eq_div_val, div_sub_one x.ne_zero, norm_div, div_lt_one x.norm_pos, ← dist_eq_norm']
  obtain ⟨χ, e⟩ : ∃ χ : _ →* ℂˣ, ∀ a, χ (f a) = σ.toHomUnits a :=
    ⟨_, f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv onto) ⟨σ.toHomUnits, fun a m => Units.ext (tame a ((ker _).1 m))⟩⟩
  have val (a x) (h : f a = π x) : (Units.coeHom ℂ).comp (χ.comp π) x = σ a := by simp [← h, e]
  exact ⟨_, fun a x h => val a x (congrArg π (Units.ext h.symm)), fun x => (onto _).imp (val · x), fun x h => by simp [(ker x).2 h]⟩

variable (c u) in
def signs : Idele E →* ℂ where
  toFun x := ∏ᶠ p, if p = u then 1 else sign (algebraMap E (Loc p) c) (ev p x.1)
  map_one' := by simp [sign_unit]
  map_mul' x y := by
    have (x : Idele E) : Function.HasFiniteMulSupport fun p => if p = u then 1 else sign (algebraMap E (Loc p) c) (ev p x.1) :=
      (eventually_unit x).mono fun p e => ite_eq_left_iff.2 fun _ => sign_unit e
    rw [← finprod_mul_distrib (this x) (this y)]
    refine finprod_congr fun p => ?_
    split
    exacts [(mul_one 1).symm, sign_mul (fin p x).ne_zero (fin p y).ne_zero]

theorem signs_apply (x) : signs c u x = ∏ᶠ p, if p = u then 1 else sign (algebraMap E (Loc p) c) (ev p x.1) := rfl

theorem signs_sq (x) : signs c u x ^ 2 = 1 :=
  finprod_induction (· ^ 2 = (1 : ℂ)) (one_pow 2) (fun _ _ p q => by rw [mul_pow, p, q, mul_one]) fun p => by split; exacts [one_pow 2, sign_sq]

variable (odd : ‖(4 : Loc u)‖ = 1) (ne : 1 + 4 * c ≠ 0) (int : ∀ p : Place E, ‖algebraMap E (Loc p) c‖ ≤ 1)
  (unit : ∀ p, p ≠ u → ‖1 + 4 * algebraMap E (Loc p) c‖ = 1) (real : ∃ r, r * r = mixedEmbedding E c + r)
include odd ne int unit real

theorem signs_near {a : Eˣ} (h : ‖algebraMap E (Loc u) a - 1‖ < 1) : signs c u (GaussianFoundations.Ideles.diag a) = 1 := by
  obtain ⟨s, e⟩ := isSquare_of_near odd h
  have nz : s ≠ 0 := by rintro rfl; simp at e
  have lim : Tendsto (algebraMap E (Loc u) a * · ^ 2) (𝓝 s⁻¹) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by rw [e]; field_simp)
  obtain ⟨b, ⟨law, close⟩, nz⟩ := (u.denseRange_algebraMap (K := E)).mem_nhds
    ((lim.eventually ((reciprocity ne int unit real).and (Metric.ball_mem_nhds 1 one_pos))).and (eventually_ne_nhds (inv_ne_zero nz)))
  lift b to Eˣ using ((map_ne_zero _).1 nz).isUnit
  suffices signs c u (GaussianFoundations.Ideles.diag (a * b ^ 2)) = 1 by simpa only [map_mul, map_pow, signs_sq, mul_one] using this
  have law := law (a * b ^ 2) (by simp)
  simp only [signs_apply, diag_val, ev_algebraMap]
  refine .trans (finprod_congr fun p => ite_eq_right_iff.2 ?_) law
  rintro rfl
  refine (sign_unit ((norm_eq_of_near (y := (1 : Loc p)) ?_).trans norm_one)).symm
  simpa [dist_eq_norm] using close

theorem exists_symbol : ∃ χ : (Loc u)ˣ →* ℂ, (∀ a, χ (fin u (GaussianFoundations.Ideles.diag a)) = signs c u (GaussianFoundations.Ideles.diag a)) ∧ (∀ x, χ x ^ 2 = 1) ∧
    ∀ x, ‖x.1 - 1‖ < 1 → χ x = 1 := by
  obtain ⟨χ, val, onto, tame⟩ := exists_tame (algebraMap E (Loc u)) (u.denseRange_algebraMap (K := E)) ((signs c u).comp GaussianFoundations.Ideles.diag)
    fun a h => by rw [MonoidHom.comp_apply, signs_near odd ne int unit real h]
  simp only [MonoidHom.comp_apply] at val onto
  exact ⟨χ, fun a => val _ _ (fin_diag a), fun x => (onto x).elim fun a e => by rw [e, signs_sq], tame⟩

end RamanujanBound.Change.Quadratic
