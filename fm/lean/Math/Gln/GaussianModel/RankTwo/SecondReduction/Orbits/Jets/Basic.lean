import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.ThinCollisions

noncomputable section
namespace RankTwoForms.Integers.Orbits.Row
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Polynomial
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {κ κ' α : Type} [Finite κ] [Finite κ'] {K : Lin} [Tensor K] [ValuedField K]
  {𝒜 : Ordinary Q R K} {a m σ σ' ω : ℝ} {A B : α → K.Sub Unit} {D : α →₀ ℝ} {S : Set Site} {f : τ → Qbar[X]}

structure HasJets (x : Row α 𝒜) (A : α → K.Sub Unit) (σ : ℝ) : Prop where
  on (k) : On 𝒜.sitesᶜ (A k)
  mem : σ ∈ Set.Icc 0 1
  error : Tendsto (fun D => x.error A D σ / mass D) (heavy α) (𝓝 0)
  tendsto {κ : Type} [Finite κ] {m : ℝ} : 0 ≤ m → m ≤ Nat.card κ → Tendsto (fun D => x.window κ A D (mass D / 2) m) (heavy α) (𝓝 (x.jets κ A m))

variable (α) in
theorem eventually_le_half_mass (m : ℝ) : ∀ᶠ D in heavy α, 0 ≤ D ∧ 0 < mass D / 2 ∧ m ≤ mass D / 2 :=
  eventually_nonneg_largeMassFilter.and ((tendsto_mass.atTop_div_const two_pos).eventually ((eventually_gt_atTop 0).and (eventually_ge_atTop m)))

variable [PolyClosed R] [Q.Linear] {x : Row α 𝒜}

variable (x) in
theorem on_window (o : ∀ k, On S (A k)) (z : 0 ≤ D) : On (𝒜.sites ∪ S) (x.window κ A D a m) :=
  Class.HasMap.preimage (On.inl (𝒜.on_res_oper (.mul (.X_pow (Q.short_len a))))) (Class.sup _ (Point.on _ (x.on_relations o z)) (On.inl 𝒜.on_deep))

namespace HasJets
variable [Infinite α] (h : x.HasJets A σ) (hm : 0 ≤ m) (fit : m ≤ Nat.card κ)
include h hm fit

theorem rk_jets : rk (x.jets κ A m) = Nat.card κ - σ * m := by
  refine tendsto_nhds_unique ((continuous_rk.tendsto _).comp (h.tendsto hm fit)) (tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (by simpa using h.error.const_mul (2 * m)))
  filter_upwards [eventually_le_half_mass α m] with D ⟨z, p, l⟩
  rw [Function.comp, Real.dist_eq, abs_sub_le_iff, show 2 * m * (x.error A D σ / mass D) = m / (mass D / 2) * x.error A D σ by field_simp]
  constructor <;> linarith [x.rk_window_le h.on z h.mem.1 hm fit p p.le (add_halves _).le l, x.le_rk_window h.on z h.mem.1 hm fit p le_rfl,
    mul_le_mul_of_nonneg_left (x.torsion_le_error (A := A) (σ := σ) z) (div_nonneg hm p.le)]

theorem isIdeal : 𝒜.res.IsIdeal (x.jets κ A m) := 𝒜.res.isClosed_isIdeal.mem_of_tendsto (h.tendsto hm fit) <|
  (eventually_le_half_mass α m).mono fun _ ⟨z, p, _⟩ => (x.isIdeal_fibre h.on z).window p.le hm fit

theorem deep_le : 𝒜.res.deep κ m ≤ x.jets κ A m := ge_of_tendsto (h.tendsto hm fit) <| (eventually_le_half_mass α m).mono fun _ h => 𝒜.res.deep_le_window h.2.1.le hm

theorem sup_deep (z : 0 ≤ a) (l : a ≤ m) : x.jets κ A m ⊔ 𝒜.res.deep κ a = x.jets κ A a :=
  tendsto_nhds_unique_of_eventuallyEq ((h.tendsto hm fit).sup_nhds tendsto_const_nhds) (h.tendsto z (l.trans fit)) <|
    (eventually_le_half_mass α m).mono fun _ h => 𝒜.res.window_sup_deep h.2.1.le z l fit

theorem count_jets (z : 0 ≤ a) (l : a ≤ m) : 𝒜.res.count (x.jets κ A m) a = σ * a := by
  rw [Acts.count_eq, h.sup_deep hm fit z l, h.rk_jets z (l.trans fit), sub_sub_cancel]

theorem times_mem (fit' : m ≤ Nat.card κ') (p : IsPoly R f) {y} (w : y ∈ x.jets κ A m) : 𝒜.res.times κ κ' f y ∈ x.jets κ' A m := by
  refine Lin.Map.mem_preimage.1 (le_of_tendsto_of_tendsto (h.tendsto hm fit) (((𝒜.res.times κ κ' f).continuous_preimage.tendsto _).comp (h.tendsto hm fit')) ?_ w)
  filter_upwards [eventually_le_half_mass α m] with D ⟨z, q, _⟩ y w
  exact Lin.Map.mem_preimage.2 (𝒜.res.times_mem_window (x.isIdeal_fibre h.on z) ((𝒜.res.deep_eq_bot le_rfl).trans_le bot_le) q.le le_rfl hm fit' p w)

theorem preimage_jets (fit' : m ≤ Nat.card κ') : (𝒜.res.oper κ κ' fun _ p => p).preimage (x.jets κ' A m) = x.jets κ A m := by
  ext y
  refine Lin.Map.mem_preimage.trans ⟨fun w => ?_, fun w => by simpa [Acts.times] using h.times_mem hm fit fit' .one w⟩
  simpa [Acts.times] using sub_mem (h.times_mem hm fit' fit .one w) (h.deep_le hm fit (𝒜.res.deep_anti fit' (𝒜.res.times_times_sub' .one .one y)))

theorem on_jets (o : ∀ k, On S (A k)) : On (𝒜.sites ∪ S) (x.jets κ A m) :=
  (On.closed _ κ).mem_of_tendsto (h.tendsto hm fit) (eventually_nonneg_largeMassFilter.mono fun _ => x.on_window o)

theorem mono (h' : x.HasJets B σ') (l : A ≤ B) : x.jets κ A m ≤ x.jets κ B m :=
  le_of_tendsto_of_tendsto' (h.tendsto hm fit) (h'.tendsto hm fit) fun _ => 𝒜.res.window_mono (Lax.mono _ (x.relations_mono l))

theorem dist_le (h' : x.HasJets B σ') (n : ∀ k, dist (A k) (B k) ≤ ω) : dist (x.jets κ A m) (x.jets κ B m) ≤ 8 * m * ω := by
  refine le_of_tendsto_of_tendsto ((h.tendsto hm fit).dist (h'.tendsto hm fit)) (by simpa using (h.error.add_const ω).const_mul (8 * m)) ?_
  filter_upwards [eventually_le_half_mass α m] with D ⟨z, p, l⟩
  have : 0 < mass D := by linarith
  exact (x.dist_window_near h.on z h.mem.1 hm fit p l le_rfl (add_halves _).le h'.on fun k _ => n k).trans_eq (by field_simp; ring)

end HasJets
end RankTwoForms.Integers.Orbits.Row
