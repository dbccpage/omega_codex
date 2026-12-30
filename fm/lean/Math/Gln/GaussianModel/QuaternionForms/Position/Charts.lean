import Gln.GaussianModel.QuaternionForms.Position.Variety.Poisson
import Gln.GaussianModel.QuaternionForms.Position.Nahm.ConeChart
import Gln.GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.Places

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Quaternion
open ConfigurationRing (var)
set_option linter.unusedSectionVars false

variable {F E D ι : Type} [VField F] [VComplete F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D}
  {Δ : Disc S} {Γ : Ground Δ} [Calculus Γ.Cone] [Solves D Γ.Cone] {o a b : Γ.Cone} {ray : Γ.Cone → S3} {P : Profile D} {c : Const F →ᵣ 𝒪 E} {σ : D}

theorem norm_place (τ q) : ‖place τ q‖ ^ 2 = Real.exp (-τ) := by simp [place, norm_smul, sq, ← Real.exp_add]
theorem place_ne_zero (τ q) : place τ q ≠ 0 := fun z => Real.exp_ne_zero (-τ) (by simp [← norm_place τ q, z])

theorem mem_unequal_place {x y p q} : σ ∈ unequal D (place x p) (place y q) ↔ pos σ ≠ x - y := by
  simp only [unequal, mem_ofPred_eq, norm_place, expo, ← Real.exp_add, ne_eq, Real.exp_eq_exp]; grind

theorem green_eq_newton (r : ∀ a, RotatesRayTo o a (ray a)) (off : Off P (level a - level b)) :
    .ofReal (Γ.green P a b) = ∫⁻ σ, (shape D o).density (place (level a) (ray a)) (place (level b) (ray b)) σ ∂P.measure := by
  have under {P : Profile D} {a b : Γ.Cone} (u : Under P (level a - level b)) :
      .ofReal (Γ.green P a b) = ∫⁻ σ, (shape D o).density (place (level a) (ray a)) (place (level b) (ray b)) σ ∂P.measure := by
    have f := Profile.lintegral_lt_top ((shape D o).measure_lt_top (a := place (level a) (ray a)) (b := place (level b) (ray b)) _
      (fun σ m => mem_unequal_place.2 (u.off σ m)) P.compact)
    rw [Shape.lintegral_measure] at f
    rw [← ENNReal.ofReal_toReal f.ne, ← integral_toReal (by fun_prop) (ae_lt_top (by fun_prop) f.ne), P.integral_measure, Ground.green_eq,
      ker_eq_model r fun x e σ m => by have := u _ (mem_tsupport_adj.1 m); rw [pos_inv] at this; rw [e]; linarith]
    simp [model, Real.exp_neg]
  have nonneg {P : Profile D} {a b : Γ.Cone} (o : Off P (level a - level b)) : 0 ≤ Γ.green P a b := by
    obtain ⟨q, f, g⟩ := Ground.exists_two a b; rw [← f.gr g o]; exact gr_nonneg
  obtain ⟨A, B, rfl, u, v⟩ := off.split
  rw [neg_sub] at v
  rw [Ground.green_add off, ← Ground.green_adj (P := B) (off.mono fun _ => by simp), ENNReal.ofReal_add (nonneg u.off) (nonneg v.off), under u, under v,
    Profile.measure_add, lintegral_add_measure, B.lintegral_adj]
  simp only [← Shape.density_comm]

theorem Ground.Matches.places (r : ∀ a, RotatesRayTo o a (ray a)) {x : ι → Point c} {a : ι → Γ.Cone} (h : Γ.Matches (ConfigurationRing.lift x).pt a) :
    Δ.Places (shape D o) x fun i => place (level (a i)) (ray (a i)) := by
  obtain ⟨φ, e⟩ : ∃ φ, ConfigurationRing.lift x = φ := ⟨_, rfl⟩
  obtain rfl : φ.comp (ConfigurationRing.base F ι) = c := by ext1; simp [← e]
  have v (i) : (var F i).map φ = x i := by ext1; simp [← e]
  rw [e] at h
  refine ⟨fun _ => place_ne_zero _ _, fun i => ?_, fun i j => Profile.restrict_eq_restrict (isOpen_unequal ..) (Shape.measure_lt_top _) fun P s => ?_⟩
  · rw [← v, ← Point.depthAt_pt, depth_iff.2 (h.lev i), norm_place, Real.exp_neg, inv_inv]
  have o : Off P (level (a i) - level (a j)) := fun σ m => mem_unequal_place.1 (s m)
  rw [Shape.lintegral_measure, ← green_eq_newton r o, ← h.gr i j o, ofReal_gr (h.lev j).1 (by rwa [(h.lev i).2, (h.lev j).2]), Δ.greenAt_point_eq_green, v, v, PreDisc.G]

theorem good_lift {x : ι → Point c} (i) : (var F i).depthAt (ConfigurationRing.lift x).pt = (x i).depth := by
  rw [Point.depthAt_pt]; exact congrArg NHom.depth (NHom.ext (ConfigurationRing.lift_var x i))

theorem obeys_shape (o : Γ.Cone) : Δ.Obeys (shape D o) := fun E ι _ c x z t => by
  choose ray r using exists_at D o
  obtain ⟨a, h⟩ := Γ.exists_matches (ConfigurationRing.lift x).pt fun i => ⟨by rw [good_lift]; exact z i, by rw [good_lift]; exact t i⟩
  exact ⟨_, h.places r⟩

theorem exists_ray (o : Γ.Cone) (τ q) : ∃ a, level a = τ ∧ RotatesRayTo o a q := by
  have k := isCompact_level (C := Γ.Cone) (isCompact_singleton (x := τ))
  have := isCompact_iff_compactSpace.1 k
  have emb := MeasurableEmbedding.subtype_coe k.measurableSet
  have := emb.isProbabilityMeasure_comap (μ := law τ) (by simpa using ae_level τ)
  obtain ⟨a, h⟩ := exists_same_values (X := level ⁻¹' {τ}) (B := harm Γ.Cone) (μ := (law τ).comap Subtype.val) (ν := haarOn ⊤) (y := q)
    ⟨⟨⟨⟨fun Y => ⟨fun a => Y.1 a.1, by fun_prop⟩, by ext; simp⟩, fun _ _ => by ext; exact El.mul_apply ..⟩, by ext; simp, fun _ _ => by ext; exact El.add_apply ..⟩,
      fun _ => by ext; simp [Algebra.algebraMap_eq_smul_one]⟩
    ((ContinuousMap.coeFnAlgHom ℝ).comp (hat o)) (fun Y => (hat o Y).continuous) (fun Y => integrable_haarOn (hat o Y).continuous)
    (fun Y => (integral_subtype_comap k.measurableSet Y.1).trans (by
      rw [Measure.restrict_eq_self_of_ae_mem (by exact ae_level τ)]; exact (integral_hat_eq D o Y τ).symm)) (by simp [support_haarOn])
  exact ⟨a, a.2, fun Y => (h Y).symm⟩

theorem fills_shape (o : Γ.Cone) : Δ.Fills (shape D o) := fun ι b n => by
  choose ray r using exists_at D o
  choose q e using fun i => Spin.exists_polar (b i)
  choose a l t using fun i => exists_ray o (-2 * Real.log ‖b i‖) (q i)
  obtain ⟨p, h⟩ := Ground.exists_shows a
  obtain ⟨E, _, k, c, x, rfl⟩ := ConfigurationRing.exists_points p
  refine ⟨E, _, k, c, x, ?_⟩
  convert (h.matches.places r).mul_mem fun i => mem_H_of_hat fun Y => (r (a i) Y).trans (t i Y).symm with i
  simpa [place, l, Real.exp_log (norm_pos_iff.2 (n i)), ne_zero_of_mem_unit_sphere] using e i

theorem _root_.QuaternionForms.Disc.exists_obeys (Δ : Disc S) : ∃ Z, Δ.Obeys Z ∧ Δ.Fills Z := by
  have one (i) : (var F i).depthAt (ConfigurationRing.lift fun _ : Unit => Point.id F).pt = 1 := by rw [good_lift]; simp [Point.depth]
  obtain ⟨Γ, -⟩ := exists_ground Δ (ConfigurationRing.lift fun _ : Unit => Point.id F).pt fun i => ⟨by simp only [one]; simp, by simp only [one]; simp⟩
  obtain ⟨_, _, _, _, -⟩ := exists_calculus (Vars.option F Γ.ι) (conf_var Γ.pt)
  exact ⟨_, obeys_shape (Γ.member Γ.nonempty.some), fills_shape _⟩

end QuaternionForms.Position
