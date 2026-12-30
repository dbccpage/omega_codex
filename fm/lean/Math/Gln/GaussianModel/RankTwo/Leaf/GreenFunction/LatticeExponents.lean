import Gln.GaussianModel.RankTwo.Leaf.GreenFunction.JensenOnChains
import Gln.GaussianModel.RankTwo.Leaf.GreenFunction.Orders
import Gln.GaussianModel.RankTwo.Leaf.Jensen.DegreeProperties

noncomputable section
namespace RankTwoForms.Leaf.Green
open GaussianFoundations Filter Topology Finset MeasureTheory ValuedField

variable {τ : Maass.Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {V : Place 𝓕 K} {ι : Type} [Finite ι]
  {A : Pt → F.Sub ι} {H : Heights 𝓕} {x : Orbit} {t : ℚ}

def Orbit.point (x : Orbit) : Ultrafilter Pt := x.𝒰.map (0, ·)

theorem Orbit.generic (x : Orbit) : (x.point : Filter Pt) ≤ generic := tendsto_comap_iff.2 x.le
theorem Orbit.Over.point {w} (o : x.Over V w t) : V.Over x.point w t := o

theorem exists_orbit {P} (o : V.Over P 0 t) : ∃ (x : Orbit) (φ : 𝕋), x.Over V 0 t ∧ ∀ f, Regular f → ∀ θ, value P f θ = value x.point f (θ + φ) := by
  let x : Orbit := ⟨P.map Prod.snd, le_trans o (V.gauss_le_cofinite 0 t)⟩
  obtain ⟨ψ, l⟩ : ∃ ψ, Tendsto Prod.fst (P : Filter Pt) (𝓝 ψ) := ⟨_, (P.map Prod.fst).le_nhds_lim⟩
  refine ⟨x, ψ, o, fun f r θ => tendsto_nhds_unique (r.tendsto_value o.generic θ) ?_⟩
  refine (((r.continuous_value x.generic).tendsto _).comp (l.const_add θ)).congr_dist
    (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun η p => ?_)
  filter_upwards [show ∀ᶠ z in (P : Filter Pt), ∀ θ, |f ((0, z.2) + (θ, 0)) - value x.point f θ| ≤ η from r.eventually_near x.generic p] with ⟨φ, z⟩ l
  simpa [Real.dist_eq, abs_sub_comm, add_comm] using l (θ + φ)

def latticeExponentFunction (V : Place 𝓕 K) (A : Pt → F.Sub ι) (M : K.Mod ι) : Fun := fun x => expC V A x.point M

theorem latticeExponentFunction_apply (h : 𝓕.Fn A) {M : K.Mod ι} (w : M ≋ ball 0) (x θ) : latticeExponentFunction V A M x θ = value x.point (V.expAt A M (ball 0)) θ := by
  rw [latticeExponentFunction, expC_apply h x.generic θ w, V.exponent_eq_value]

variable [Complete F] [Maass.IsRich F] (J : V.Jensen H)

def degrees : Degrees V where
  Has n W := ∃ U, V.Degree H n U ∧ (∀ i, Regular (U i)) ∧ ∀ i x θ, W i x θ = value x.point (U i) θ
  const c := ⟨_, .const c, fun _ => .const _, by simp⟩
  add := fun ⟨_, d, r, e⟩ ⟨_, d', r', e'⟩ => ⟨_, d.add d', fun i => (r i).add (r' i), by simp [e, e']⟩
  smul := fun p ⟨_, d, r, e⟩ => ⟨_, d.smul p, fun i => .mul (.const _) (r i), by simp [e]⟩
  inf := fun ⟨_, d, r, e⟩ => ⟨_, d.min .inl .inr, fun _ => (r _).min (r _), fun i x θ => by simp [e, (r _).value_min (r _) x.generic]⟩
  sub := fun ⟨U, d, r, e⟩ => ⟨fun i z => U (some i) z - U none z, (d.comp some).congr (by simp), fun _ => (r _).sub (r _), by simp [e]⟩
  affine := fun {_ _ k _} z w φ ⟨U, d, r, e⟩ => by
    have n := z
    refine ⟨_, d.affine n (φ, w), fun i => (r i).affine n _, fun i x θ => (e ..).trans (ultrafilterLimitMean_eq ?_).symm⟩
    simpa [Orbit.point, Orbit.add, Orbit.mul, Function.comp_def] using (r i).tendsto_value ((x.mul z).add w).generic (k • θ + φ)
  jensen := fun C _ _ _ ⟨U, d, r, e⟩ o p => by simpa only [avg_apply, Pi.sub_apply, ContinuousMap.sub_apply, e, value_sub] using forest V J C d (fun j t => (o j t).point) p

theorem exists_system {α : Type} {n} {U : α → Pt → ℝ} (d : V.Degree H n U) (r : ∀ i, Regular (U i)) :
    ∃ M : System (degrees J) n, ∀ i (f : Fun), (∀ x θ, f x θ = value x.point (U i) θ) → f ∈ M := by
  have : Deg (degrees J) n {f | ∃ i, ∀ x θ, f x θ = value x.point (U i) θ} := fun β _ W m => by
    choose i e using m; exact subset_closure ⟨_, d.comp i, fun _ => r _, e⟩
  exact this.exists_system.imp fun M h i f e => h f ⟨i, e⟩

variable (h : 𝓕.Fn A)
include h

theorem exists_lattices {n} (l : H.ht A ≤ n) : ∃ S : System (degrees J) n, 0 ∈ S ∧ ∀ M : K.Mod ι, M ≋ ball 0 → latticeExponentFunction V A M ∈ S :=
  (exists_system J ((Place.Degree.of_lattices (M := fun M : {M : K.Mod ι // M ≋ ball 0} => M.1) h (·.2)).mono l) fun M => V.regular_expAt h _ _ M.2).imp
    fun _ m => ⟨m ⟨_, .refl _⟩ _ (by simp [value]), fun M w => m ⟨M, w⟩ _ (latticeExponentFunction_apply h w)⟩

theorem exists_ideals {v : ℕ} (p : 0 < v) {T : ℚ} (l : t ≤ T) : ∃ S : System (degrees J) (H.ht A + v * target A), 0 ∈ S ∧
    ∀ (Y L : K.Mod ι), Y ≲ ball 0 → L ≋ ball 0 → ∀ o ∈ Set.Icc (0 : ℝ) v, ∃ f ∈ S, ∀ (x : Orbit) s, x.Over V 0 s → t ≤ s → s ≤ T →
      f x = latticeExponentFunction V A (Y ⊔ twist (o * (s - t)) L) x := by
  let α := {Y : K.Mod ι // Y ≲ ball 0} × {L : K.Mod ι // L ≋ ball 0} × Set.Icc (0 : ℝ) v
  have r (i : α) := V.regular_ideal h i.1.2 i.2.1.2 t T i.2.2
  refine (exists_system J (Place.Degree.ideal (α := α) (a := t) (b := T) h (·.1.2) (·.2.1.2) p (by simpa) (·.2.2.2)) r).imp fun S m =>
    ⟨m ⟨⟨ball 0, by within⟩, ⟨_, .refl _⟩, 0, by simp⟩ _ (by simp [twist_zero]), fun Y L y w o b => ?_⟩
  let i : α := ⟨⟨Y, y⟩, ⟨twist (-(o * t)) L, by within⟩, o, b⟩
  refine ⟨fun x => ⟨_, (r i).continuous_value x.generic⟩, m i _ fun _ _ => rfl, fun x s g a b => ContinuousMap.ext fun θ => ?_⟩
  rw [latticeExponentFunction_apply h (by within)]
  dsimp only [ContinuousMap.coe_mk]; apply value_congr
  rw [Orbit.point, Ultrafilter.coe_map, eventually_map]
  filter_upwards [g (V.eventually_abs_eq 0 s)] with z (e : _ = _)
  rw [sub_zero] at e
  simp [i, Place.clamp, Place.valuation, e, a, b, twist_twist, mul_add, sub_eq_add_neg]

end RankTwoForms.Leaf.Green
