import Gln.GaussianModel.Varieties.CycleClasses.GaugeVanishing
import Gln.GaussianModel.Varieties.CycleClasses.CoordinateInvariance
import Gln.GaussianModel.Varieties.CycleClasses.Countable
import Gln.GaussianModel.Varieties.Germ.TestLimit
import Gln.GaussianModel.Varieties.Germ.Ultrapower

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety GaussianVarieties.Class GaussianVarieties.Class.Family

variable {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks}

@[irreducible] def Germs.cl [IsHard (lin R)] [AlgClosed R] [Fintype α] (γ : Germs F R) (X : Variety Qbar) [Embedded X S] (W : Problem S F α) : Λ X γ :=
  Classical.epsilon fun x => ∀ᶠ g in atTop, ∀ μ L, Computes μ L → Tendsto (fun s => value γ g μ (GaussianVarieties.Class.lifted X γ (W.part s))) atTop (𝓝 (L (ray X γ g * x)))

variable [Fintype α] {γ : Germs F R} {X : Variety Qbar} [e : Embedded X S] {V W : Problem S F α} {P : ℕ → Problem S R α} {a₀ : ℕ} {g : ℤ}

namespace Germs

theorem IsCycle.exists_nat (h : γ.IsCycle W) : ∃ a₀ : ℕ, ∀ a : S.ι → ℝ, (∀ k, a₀ ≤ a k) → γ.defect W a = 0 :=
  have ⟨b, h⟩ := eventually_atTop.1 h
  (eventually_all.2 fun k => tendsto_natCast_atTop_atTop.eventually_ge_atTop (b k)).exists.imp fun _ l a m => h a fun k => (l k).trans (m k)

theorem isTest_of_subset_of_dim_eq (h : ∀ a : S.ι → ℝ, (∀ k, a₀ ≤ a k) → γ.defect W a = 0) (sub : V ⊆ W) (eq : ∀ a : S.ι → ℝ, (∀ k, 0 < a k) → γ.dim V a = γ.dim W a) :
    (∀ a : S.ι → ℝ, (∀ k, (a₀ + 1 : ℕ) ≤ a k) → γ.defect V a = 0) ∧ ∀ {μ grid C c}, γ.IsTest (S := S) μ grid C → (∀ a ∈ grid, ∀ k, (a₀ + 1 : ℕ) ≤ a k) →
      Tendsto (fun s => μ (V.part s)) atTop (𝓝 c) → Tendsto (fun s => μ (W.part s)) atTop (𝓝 c) := by
  have le {a : S.ι → ℝ} (l : ∀ k, (a₀ + 1 : ℕ) ≤ a k) : (∀ k, a₀ ≤ a k) ∧ ∀ k, 0 < a k := ⟨fun k => le_trans (by simp) (l k), fun k => lt_of_lt_of_le (by positivity) (l k)⟩
  have z (a : S.ι → ℝ) (l : ∀ k, (a₀ + 1 : ℕ) ≤ a k) : γ.defect V a = 0 := by
    simpa [h a (le l).1, fun n : ℕ => eq (a · + n) fun k => add_pos_of_pos_of_nonneg ((le l).2 k) n.cast_nonneg] using γ.abs_defect_sub (a := a) sub
  refine ⟨z, fun {μ grid C c} t high v => ?_⟩
  let p (s : Finset W) : Finset V := s.preimage (Set.inclusion sub) (Set.inclusion_injective sub).injOn
  have q : Tendsto p atTop atTop := tendsto_finset_preimage_atTop_atTop (Set.inclusion_injective sub)
  refine (v.comp q).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun s => (dist_comm ..).trans_le
    (t.abs_sub_le (V := Problem.part V (p s)) (W.part_finite s) fun _ ⟨x, m, e⟩ => ⟨_, Finset.mem_preimage.1 m, e⟩)) ?_)
  have := (tendsto_finsetSum grid fun a _ => ((γ.tendsto_defect_part W a).add ((γ.tendsto_defect_part V a).comp q)).add
    (((γ.tendsto_dim_part V a).comp q).sub (γ.tendsto_dim_part W a))).const_mul C
  rwa [Finset.sum_eq_zero (s := grid) fun a m => by simp [z a (high a m), h a (le (high a m)).1, eq a (le (high a m)).2], mul_zero] at this

end Germs

namespace Class

variable (γ) in
def _root_.GaussianVarieties.Germs.toAll : γ.Hom γ.all := ⟨γ.emb, id, tendsto_id, fun _ => rfl, fun x => γ.mk_lift x ▸ (UltraPower.reindex_mk _).symm⟩

variable (S) in
def _root_.GaussianVarieties.Blocks.Iso.refl : S.Iso S := ⟨.refl _, fun _ => rfl, fun _ => rfl⟩

theorem reindex_refl {F α} (W : Problem S F α) : W.reindex (.refl S) = W := Set.image_id _

variable (X) in
theorem isMap_transport (Y) [e' : Embedded Y S] : (Blocks.Iso.refl S).IsMap (e'.transport e) := ⟨fun _ => e'.transport_reduce .., fun _ => e'.transport_degree ..⟩

instance (Y) [e' : Embedded Y S] : (e'.transport e).Moderate := ⟨1, fun n _ => by rw [deg_unit (isMap_transport X Y), one_smul, sub_self]; exact .zero⟩

theorem Follows.of_all (h : Follows (X := X) γ.all g (W.map γ.emb) P) : Follows (X := X) γ g W P :=
  ⟨h.finite, fun c m => h.mem _ ⟨c, m, rfl⟩, fun j l => γ.toAll.dim_map W _ ▸ h.tendsto j l, fun j l => γ.toAll.defect_map W _ ▸ h.defect j l⟩

theorem regularFrom_all (h : γ.RegularFrom a₀ W) : γ.all.RegularFrom a₀ (W.map γ.emb) := ⟨h.countable.image _, fun a l => (γ.toAll.defect_map W a).trans (h.defect a l)⟩

variable [IsHard (lin R)] [AlgClosed R]

omit [Fintype α] in
theorem exists_limCl {w : ℕ → ℝ} {y : ℕ → ClassSpace X R} (p : ∀ i, 0 < w i) (h : (bdd S γ).times w fun i => e.norm R (S.units (γ.n i)) (y i)) :
    ∃ x, γ.LimCl (fun i => (w i)⁻¹ • y i) x :=
  Germs.boundedCl_iff.1 (((Order.times_iff _ (γ.volAt_pos S)).1 ((Order.times_iff _ p).1 h)).imp fun _ h => h.mono fun i h => by
    rwa [map_smul_eq_mul, Real.norm_of_nonneg (inv_pos.2 (p i)).le, inv_mul_eq_div, ← div_le_iff₀ (γ.volAt_pos S i)])

omit [IsHard (lin R)] [AlgClosed R] in
variable (X γ) in
theorem unit_family {D : Type*} : EventuallyRegularSections (axesAt X γ (Prod.snd (α := D))) ⟨fun _ => X.O.times R R⟩ ∧
    Small (.pi fun _ : D => bdd S γ) (axesAt X γ Prod.snd) ⟨fun _ => X.O.times R R⟩ :=
  ⟨.of_cone ((eventually_good_structureSheaf X _).mono fun _ h i v => ClassSpace.Line.good_copies _ (h i v)), .of_forall fun j _ =>
    Order.le _ (bdd_of (tendsto_dim X γ (Set.finite_empty (α := S.Mark × (Unit → F))) j)) fun i => by
      simp only [Problem.map, Set.image_empty]; exact (dim_congr (Rep.isoOfBijective _ (exists_unit R X _).choose_spec) _).le⟩

variable (X γ a₀) in
theorem eventually_has : ∀ᶠ g in atTop, ∀ {α : Type} [Fintype α] {W : Problem S F α}, γ.RegularFrom a₀ W →
    ∃ P x, Follows (X := X) γ a₀ W P ∧ Has ((reps X γ P).twist (axesAt X γ id) g) 1 (ray X γ g * x) := by
  have dies (D : Type 1) (μ : D → {μ // Computes (X := S.var Qbar) (γ := γ) μ 0}) (o b) (E : Family (S.var Qbar) R (D × ℕ)) (h : Suits S γ o b)
      (good : E.EventuallyRegularSections (axesAt _ γ Prod.snd)) (s : E.Small b (axesAt _ γ Prod.snd)) : VanishesAfterConvolutions γ (fun d => (μ d).1) 0 o E := by
    obtain ⟨w, p, rfl, rfl⟩ := h
    rw [Order.pi_times] at s ⊢
    refine (eventually_forall_ge_atTop.2 (good.and s)).mono fun g h d => (nul_times_abs_iff_tendsto fun _ => p _).2 ?_
    let M := Family.twist (axesAt _ γ id) ⟨fun i => E (d, i)⟩ g
    have good (i) (j : ℤ) (l : 0 ≤ j) : (M i).Good (j • (axesAt _ γ id i).deg) := Mod.good_twist.2 (by rw [← add_smul]; exact (h _ (by omega)).1 (d, i))
    have s : M.SmallFrom ((bdd S γ).times fun i => w (d, i)) 0 (axesAt _ γ id) := fun j l =>
      Order.le _ ((h (j + g) (by omega)).2 d) fun _ => (dim_twist ..).trans_le (by rw [← add_smul]; rfl)
    obtain ⟨x, l⟩ := exists_limCl (fun _ => p _) (Res.norm (s := γ.stages S) (M := M) (.zero (eventually_atTop.2 ⟨0, fun j l i => good i j l⟩)) (eventually_atTop.2 ⟨0, s⟩))
    exact (μ d).2.tendsto M _ x (fun _ => p _) good s l
  obtain ⟨G, lost⟩ := exists_lost (γ := γ.all) (k := 0) (fun μ : {μ // Computes (X := S.var Qbar) (γ := γ) μ 0} => μ.1) (fun μ => ⟨μ.2.1.1, μ.2.1.2⟩) dies
    (dies _ id _ _ _ suits (unit_family γ _).1 (unit_family γ _).2) a₀
  refine (eventually_ge_atTop (S.width + 1 + (G + a₀) : ℤ)).mono fun g le α _ W h => ?_
  classical
  have f {X} [Embedded X S] := (follows_of_regularFrom (X := X) (regularFrom_all h)).of_all
  have f₀ := (f (X := S.var Qbar)).mono (j := G + a₀) (by omega)
  generalize hM : reps (S.var Qbar) γ (γ.all.chosenLift (W.map γ.emb)) = M
  have r := hM ▸ f₀.regular
  have s := hM ▸ f₀.small
  let x : Λ (S.var Qbar) γ := fun k => value γ (G + a₀) (coord (γ := γ) (LinearMap.proj k)) M
  have l : γ.LimCl (fun i => (1 : ℝ)⁻¹ • ρ _ γ i (M.twist (axesAt _ γ id) (G + a₀) i)) x := tendsto_pi_nhds.2 fun k =>
    ((computes_coord (γ := γ) (X := S.var Qbar) (LinearMap.proj k)).gauge.tendsto s).congr fun i => (congrArg (· / _) (div_one _).symm).trans (coord_div ..)
  have has : Has (M.twist (axesAt _ γ id) (G + a₀)) 1 (ray _ γ (G + a₀) * (ray _ γ (-(G + a₀)) * x)) := by
    refine ⟨by simp, fun j l => by simpa [add_smul] using r (j + (G + a₀)) (by omega), fun j l => by simpa [add_smul] using s (j + (G + a₀)) (by omega), fun {μ L} m => ?_⟩
    have d : Computes (γ := γ) (fun i M => μ i M - coord L i M) 0 := ⟨m.gauge.diff (computes_coord L).gauge, fun E w x p g s l => by
      simpa [sub_div] using (m.tendsto E w x p g s l).sub ((computes_coord L).tendsto E w x p g s l)⟩
    have t := (d.gauge.tendsto s).add ((L.continuous_of_finiteDimensional.tendsto _).comp l)
    rw [show value γ _ _ M = 0 from hM ▸ lost ⟨_, d⟩ ⟨_, regularFrom_all h⟩ _ (by omega), zero_add] at t
    rw [ray_ray, add_neg_cancel, ray_zero, one_mul]
    exact t.congr fun i => by rw [Function.comp_apply, ← coord_div, Pi.one_apply]; ring
  exact ⟨_, _, f, (Has.rename (isMap_transport (S.var Qbar) X) f₀.finite (by simpa only [reindex_refl, hM] using has)).mono le⟩

theorem cl_eq {x : Λ X γ} (h : ∀ᶠ g in atTop, ∀ μ L, Computes μ L → Tendsto (fun s => value γ g μ (GaussianVarieties.Class.lifted X γ (W.part s))) atTop (𝓝 (L (ray X γ g * x)))) : γ.cl X W = x := by
  have : ∀ᶠ g in atTop, ∀ μ L, Computes μ L → Tendsto (fun s => value γ g μ (GaussianVarieties.Class.lifted X γ (W.part s))) atTop (𝓝 (L (ray X γ g * γ.cl X W))) := by
    rw [Germs.cl]; apply Classical.epsilon_spec (p := fun x => ∀ᶠ g in atTop, ∀ μ L, Computes μ L → Tendsto _ atTop (𝓝 (L (ray X γ g * x)))); exact ⟨x, h⟩
  obtain ⟨g, a, b⟩ := (this.and h).exists
  simpa [ray_ray] using congrArg (ray X γ (-g) * ·) ((SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun L =>
    tendsto_nhds_unique (a _ _ (computes_coord L.1)) (b _ _ (computes_coord L.1)))

variable (X γ a₀) in
theorem eventually_value : ∀ᶠ g in atTop, ∀ {α : Type} [Fintype α] {W : Problem S F α}, (∀ a : S.ι → ℝ, (∀ k, a₀ ≤ a k) → γ.defect W a = 0) →
    ∀ μ L, Computes μ L → Tendsto (fun s => value γ g μ (GaussianVarieties.Class.lifted X γ (W.part s))) atTop (𝓝 (L (ray X γ g * γ.cl X W))) := by
  obtain ⟨G, H, l⟩ := ((eventually_has γ X (a₀ + 1)).and (eventually_gt_atTop (a₀ : ℤ))).exists
  refine (eventually_ge_atTop G).mono fun g le α _ W h => ?_
  obtain ⟨V, sub, count, eq⟩ := γ.exists_countable W
  obtain ⟨r, t⟩ := Germs.isTest_of_subset_of_dim_eq h sub eq
  obtain ⟨P, x, f, has⟩ := H ⟨count, r⟩
  have key (g) (le : G ≤ g) (μ L) (m : Computes μ L) : Tendsto (fun s => value γ g μ (GaussianVarieties.Class.lifted X γ (W.part s))) atTop (𝓝 (L (ray X γ g * x))) := by
    obtain ⟨grid, C, test, high⟩ := m.gauge.isTest g
    replace f := f.mono (j := g) (by omega)
    rw [tendsto_nhds_unique ((has.mono le).tendsto m) (by simpa using m.gauge.tendsto f.small)]
    exact t test (fun a m k => le_trans (mod_cast by omega) (high a m k)) (f.tendsto_value m.gauge)
  exact cl_eq (eventually_atTop.2 ⟨G, key⟩) ▸ key g le

theorem Follows.hasClass (f : Follows (X := X) γ g W P) (h : γ.IsCycle W) : HasClass (reps X γ P) 1 (γ.cl X W) := by
  obtain ⟨a₀, h⟩ := h.exists_nat
  rw [hasClass_iff (by simp) (Order.times_one _ ▸ eventually_atTop.2 ⟨_, f.regular⟩) (Order.times_one _ ▸ eventually_atTop.2 ⟨_, f.small⟩)]
  filter_upwards [eventually_value γ X a₀, eventually_ge_atTop g] with j H l μ L m
  simpa [tendsto_nhds_unique (H h μ L m) ((f.mono l).tendsto_value m.gauge)] using m.gauge.tendsto (f.mono l).small

end Class

namespace Germs
variable [IsHard (lin R)] [AlgClosed R]

variable (X) in
theorem RegularFrom.exists_follows (h : γ.RegularFrom a₀ W) : ∃ P, Follows (X := X) γ a₀ W P := ⟨_, (follows_of_regularFrom (regularFrom_all h)).of_all⟩

variable (X) in
theorem IsCycle.exists_follows (h : γ.IsCycle W) (c : W.Countable) : ∃ g P, Follows (X := X) γ g W P := ⟨_, RegularFrom.exists_follows X ⟨c, h.exists_nat.choose_spec⟩⟩

theorem IsCycle.subset (h : γ.IsCycle W) (sub : V ⊆ W) (eq : ∀ a : S.ι → ℝ, (∀ k, 0 < a k) → γ.dim V a = γ.dim W a) : γ.IsCycle V ∧ γ.cl X W = γ.cl X V := by
  obtain ⟨a₀, h⟩ := h.exists_nat
  obtain ⟨r, t⟩ := isTest_of_subset_of_dim_eq h sub eq
  refine ⟨eventually_atTop.2 ⟨_, r⟩, cl_eq (((eventually_value γ X (a₀ + 1)).and (eventually_gt_atTop (a₀ : ℤ))).mono fun g H μ L m => ?_)⟩
  obtain ⟨grid, C, test, high⟩ := m.gauge.isTest g
  exact t test (fun a m k => le_trans (mod_cast H.2) (high a m k)) (H.1 r μ L m)

variable (γ) in
theorem exists_test (ℓ : Λ X γ →ₗ[ℝ] ℝ) (a₀ : S.ι → ℝ) : ∃ μ grid C, γ.IsTest (S := S) μ grid C ∧ (∀ a ∈ grid, a₀ ≤ a) ∧
    ∀ (α : Type) [Fintype α] (W : Problem S F α), (∀ a ≥ a₀, γ.defect W a = 0) →
      Tendsto (fun s : Finset W => μ (α := α) (Subtype.val '' (s : Set W))) atTop (𝓝 (ℓ (γ.cl X W))) := by
  obtain ⟨n, l⟩ := (eventually_all.2 fun k => tendsto_natCast_atTop_atTop.eventually_ge_atTop (a₀ k)).exists
  obtain ⟨g, H, le⟩ := ((eventually_value γ X n).and (eventually_ge_atTop (n : ℤ))).exists
  have m := computes_coord (ℓ ∘ₗ .mulLeft ℝ (ray X γ (-g)))
  obtain ⟨grid, C, t, high⟩ := m.gauge.isTest g
  exact ⟨_, grid, C, t, fun a m k => (l k).trans (le_trans (mod_cast le) (high a m k)), fun α _ W h => by
    simpa [ray_ray] using H (fun a m => h a fun k => (l k).trans (m k)) _ _ m⟩

end Germs

end GaussianVarieties
