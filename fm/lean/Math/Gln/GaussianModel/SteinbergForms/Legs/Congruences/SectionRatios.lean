import Gln.GaussianModel.SteinbergForms.Legs.Congruences.UniformPoleLift
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.IntegralSections
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.LinearSystems

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries Filter

variable {V ι α R : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [CommRing R] {A : Torus V ι} {Λ : Submodule ℤ V} {p i j vol : ℕ}
  (X : Scheme A Λ p R) (H : Matrix ι ι ℂ) {f g : tame Λ p → MvPowerSeries ι R}

def grade (j : ℕ) : Submodule R (tame Λ p → MvPowerSeries ι R) := if j = 0 then 1 else X.Θ (j • H)

variable (α) in
structure Pole where
  ample : A.Ample Λ H
  site : α ↪ tame Λ p
  inv : α → MvPowerSeries ι R
  spec : ∃ f ∈ X.Θ H, ∀ a, inv a * f (site a) = 1

variable {X H}

@[simp] theorem grade_zero : grade X H 0 = 1 := rfl
theorem grade_eq (h : 0 < j) : grade X H j = X.Θ (j • H) := by simp [grade, h.ne']
@[simp] theorem grade_one : grade X H 1 = X.Θ H := by simp [grade]

theorem grade_mul (h : A.Ample Λ H) : grade X H i * grade X H j ≤ grade X H (i + j) := by
  obtain rfl | a := i.eq_zero_or_pos; · simp
  obtain rfl | b := j.eq_zero_or_pos; · simp
  rw [grade_eq a, grade_eq b, grade_eq (by omega), add_smul]
  exact X.mul_le (h.nsmul a) (h.nsmul b)

theorem grade_pow (h : A.Ample Λ H) (m : f ∈ X.Θ H) : ∀ j, f ^ j ∈ grade X H j
  | 0 => Submodule.one_le.1 le_rfl
  | j + 1 => grade_mul h (Submodule.mul_mem_mul (grade_pow h m j) (by simpa))

theorem grade_sat (h : A.Ample Λ H) (m : f ∈ grade X H j) {r : R} {a} (d : C r ∣ f a) : ∃ g ∈ grade X H j, f = r • g := by
  choose c e using C_dvd_iff.1 d
  obtain rfl | z := j.eq_zero_or_pos
  · obtain ⟨s, rfl⟩ := Submodule.mem_one.1 m
    exact ⟨_, Submodule.algebraMap_mem (c 0), by rw [Algebra.smul_def, ← map_mul, ← e]; simp [MvPowerSeries.algebraMap_apply]⟩
  rw [grade_eq z] at m ⊢
  obtain ⟨ρ, k⟩ := (X.exists_retraction h).choose_spec j z a
  refine ⟨_, (ρ (c ·)).2, (congrArg Subtype.val (k ⟨f, m⟩)).symm.trans ?_⟩
  simp only [e]; exact congrArg Subtype.val (ρ.map_smul r (c ·))

theorem exists_pole [Finite α] (X : Scheme A Λ p R) (h : A.Ample Λ H) (s : α ↪ tame Λ p) : ∃ z : Pole α X H, z.site = s := by
  obtain ⟨f, m, u⟩ := X.exists_unit h (Set.finite_range s).toFinset
  choose w e using fun a => (u (s a) (by simp)).exists_left_inv
  exact ⟨⟨h, s, w, f, m, e⟩, rfl⟩

namespace Pole
variable (z : Pole α X H)

def ratio (j : ℕ) : (tame Λ p → MvPowerSeries ι R) →ₗ[R] α → MvPowerSeries ι R := LinearMap.mulLeft R (z.inv ^ j) ∘ₗ .funLeft R _ z.site

theorem ratio_apply (a) : z.ratio j f a = z.inv a ^ j * f (z.site a) := rfl
theorem ratio_mul : z.ratio (i + j) (f * g) = z.ratio i f * z.ratio j g := by ext1; simp only [ratio_apply, Pi.mul_apply]; ring
theorem isUnit (a) : IsUnit (z.inv a) := let ⟨_, _, e⟩ := z.spec; .of_mul_eq_one _ (e a)

def tower (e : vol = A.vol Λ H) : Tower α ι R vol where
  T j := (grade X H j).map (z.ratio j)
  one j := let ⟨f, m, e⟩ := z.spec; ⟨_, grade_pow z.ample m j, funext fun a => by simp [ratio_apply, ← mul_pow, e]⟩
  mul := by rintro i j _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩; exact ⟨_, grade_mul z.ample (Submodule.mul_mem_mul a b), z.ratio_mul⟩
  sat := by
    rintro j _ ⟨f, m, rfl⟩ r a d
    obtain ⟨g, k, rfl⟩ := grade_sat z.ample m (((z.isUnit a).pow j).dvd_mul_left.1 d)
    exact ⟨_, ⟨g, k, rfl⟩, map_smul ..⟩
  dim {j} h := by
    obtain ⟨r, b, -, v, -⟩ := X.exists_basis (z.ample.nsmul h)
    obtain rfl : r = vol * j ^ Fintype.card ι := by rw [Torus.vol_nsmul, ← e, mul_comm] at v; exact_mod_cast v
    exact ⟨z.ratio j ∘ Submodule.subtype _ ∘ b, by rw [Set.range_comp, Set.range_comp, Submodule.span_image, Submodule.span_image, b.span_eq, Submodule.map_subtype_top, grade_eq h]⟩
  separates a b n := by
    obtain ⟨f, m, o, u⟩ := X.separates z.ample _ _ (z.site.injective.ne n)
    obtain ⟨r, e⟩ := (((z.isUnit b).mul u).map constantCoeff).exists_left_inv
    exact ⟨r • z.ratio 1 f, Submodule.smul_mem _ _ ⟨f, by simpa, rfl⟩, by simp [ratio_apply, o], by simpa [ratio_apply] using e⟩
  coords a i := by
    classical
    obtain ⟨f, m, o, u⟩ := X.exists_coords z.ample (z.site a) i
    obtain ⟨r, e⟩ := ((z.isUnit a).map constantCoeff).exists_left_inv
    refine ⟨r • z.ratio 1 f, Submodule.smul_mem _ _ ⟨f, by simpa, rfl⟩, ?_⟩
    convert add_mem (mul_mem_deep (mem_deep_one (f := r • z.inv a - 1).2 (by simp [e])) (mem_deep_one.2 o))
      (mem_deep_two (f := f (z.site a) - .X i).2 (by simp [o, u, coeff_X, Finsupp.single_left_inj, eq_comm (a := i)])) using 1
    simp [ratio_apply, sub_mul]

end Pole

variable [DecidableEq ι] [Finite α] {P : QPlace} {x : Problem V ι α}

theorem Chart.exists_jets (C : Chart P x) (t : ∀ a, x.Λ.mkQ (x.site a) ∈ tame x.Λ P.p) :
    ∃ G ∈ integralSections₂ P x 1, ∃ w : α → MvPowerSeries ι Qbar, (∀ a, IsBoundedOnPolydisc P.v 1 1 (w a) ∧ w a * C.jet 1 a G = 1) ∧
      ∀ M f, IsBoundedOnPolydisc P.v 1 1 f → ∀ᶠ c in atTop, ∃ F ∈ integralSections₂ P x c, ∀ a, w a ^ c * C.jet c a F - f ∈ deep ι Qbar M := by
  let s (a) : tame x.Λ P.p := ⟨_, t a⟩
  have := Fintype.ofFinite (Set.range s)
  obtain ⟨z, hz⟩ := exists_pole (α := Set.range s) C.X.toScheme x.ample (.subtype _)
  obtain ⟨vol, -, -, v, -⟩ := C.X.exists_basis x.ample
  obtain ⟨g, m, e⟩ := z.spec
  obtain ⟨G, mG, r⟩ := exists_mem_ints_rel C.X one_pos (f := g) (by simpa)
  let i := Set.rangeFactorization s
  have J {n f F} (r : C.X.Rel (n • x.H) f F) (a) : C.jet n a F = C.η.pull ((f (z.site (i a))).map P.ring.subtype) := by rw [C.jet_apply, jet_rel r (t a), hz]; rfl
  refine ⟨G, mG, fun a => C.η.pull ((z.inv (i a)).map P.ring.subtype), fun a => ⟨C.aut.maps.pull (le_map _), by simp only [J r, ← map_mul, e, map_one]⟩, fun M f l => ?_⟩
  have H (d) : ∀ᶠ c in atTop, ∃ F ∈ integralSections₂ P x c, ∀ a, C.η.pull (monomial d 1) - C.η.pull ((z.inv (i a)).map P.ring.subtype) ^ c * C.jet c a F ∈ deep ι Qbar M := by
    obtain ⟨c, f, m, d⟩ := (z.tower v).exists_jets (fun _ => monomial d 1) M
    filter_upwards [eventually_gt_atTop c] with n l
    obtain ⟨f, k, rfl⟩ := (z.tower v).up m l.le
    obtain ⟨F, m, r⟩ := exists_mem_ints_rel C.X l.pos (f := f) (by rwa [← grade_eq l.pos])
    exact ⟨F, m, fun a => by simpa [J r, Pole.ratio_apply] using C.η.pull_deep (map_mem_deep P.ring.subtype (d (i a)))⟩
  let S := (Finsupp.finite_of_degree_le (σ := ι) M).toFinset
  filter_upwards [S.eventually_all.2 fun d _ => H d] with c h
  choose! F m d using h
  refine ⟨∑ d ∈ S, coeff d (C.η.inv.pull f) • F d, sum_mem fun d k => (integralSections₂ P x c).smul_mem ⟨_, (C.aut.inv.maps.pull l).coeff_le d⟩ (m d k), fun a => ?_⟩
  have := C.η.pull_deep (m := M) (f := ∑ d ∈ S, coeff d (C.η.inv.pull f) • monomial d 1 - C.η.inv.pull f) (mem_deep.2 fun d k => by simp [coeff_monomial, S, k.le])
  convert sub_mem this (sum_mem fun e k => Submodule.smul_of_tower_mem _ (coeff e (C.η.inv.pull f)) (d e k a)) using 1
  simp only [map_sub, map_sum, map_smul, C.aut.pull_inv, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_smul_comm]; ring

end SteinbergForms.Legs.Congr
