import Gln.GaussianModel.SteinbergForms.Legs.Congruences.FrobeniusIsogeny
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.DoublingTraces

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries Topology
open Filter hiding Germ map
open scoped NNReal

attribute [local irreducible] Germ.pull Germ.inv

variable {V W ι α : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [DecidableEq ι] {P : QPlace} {x : Problem V ι α} {y : Problem W ι α}
  {δ t u : ℝ} {q : ι → ℕ+} {Y : Abelian.Model y.A y.Λ P} {X : Abelian.Model x.A x.Λ P}

structure IsPartial (φ : Y.fibre.Hom X.fibre) (q : ι → ℕ+) (t : ℝ) : Prop where
  injective : Function.Injective φ.addr
  site (a : α) (h : y.Λ.mkQ (y.site a) ∈ tame y.Λ P.p) : φ.addr ⟨_, h⟩ = x.Λ.mkQ (x.site a)
  finite : φ.germ.IsFinite
  degree (d : Y.fibre.State) : d (φ.sys x.H) ≤ t * d (Y.fibre.Θ y.H)
  source : y.frame = 1
  target : x.frame = 1
  shape : ∃ (η η' : Germ ι ι P.ring) (ψ : Germ ι ι P.Res), IsUnit (jacobian η) ∧ IsUnit (jacobian η') ∧ φ.germ.comp (η.map P.res) = (η'.map P.res).comp ψ ∧
    (∀ i, Associated (.X i ^ (q i : ℕ)) (ψ i)) ∧ Adapted y.weight (Y.log.comp (η.map P.ring.subtype)) ∧ Adapted x.weight (X.log.comp (η'.map P.ring.subtype))

theorem exists_shape {ψ : Germ ι ι P.Res} (h : ∀ i, Associated (.X i ^ (q i : ℕ)) (ψ i)) : ∃ c χ : Germ ι ι P.ring, IsUnit (jacobian c) ∧ (c.comp χ).map P.res = ψ ∧
    (∀ w, Adapted w (c.map P.ring.subtype)) ∧ ∀ ε, Shape P.v q ε (χ.map P.ring.subtype) := by
  have H (i) : ∃ (c : P.ringˣ) (u : MvPowerSeries ι P.ring), constantCoeff u = 1 ∧ (c.1 • (.X i ^ (q i : ℕ) * u)).map P.res = ψ i := by
    obtain ⟨w, e⟩ := h i
    obtain ⟨u, k⟩ : ∃ u : MvPowerSeries ι P.ring, u.map P.res = w := IsLocalRing.residue_surjective.comp_left w.1
    obtain ⟨c, l⟩ := (IsLocalHom.map_nonunit u (k ▸ w.isUnit)).map constantCoeff
    exact ⟨c, c⁻¹.1 • u, by simp [← l], by simpa [smul_smul, k]⟩
  choose c u o e using H
  have E (i) : Germ.ofMatrix (.diagonal fun i => (c i).1) i = (c i).1 • .X i := by simp [Germ.ofMatrix_apply, Matrix.diagonal_apply]
  refine ⟨.ofMatrix (.diagonal fun i => c i), ⟨fun i => .X i ^ (q i : ℕ) * u i, by simp⟩, by simp [Pi.isUnit_iff], Germ.ext fun i => by rw [Germ.map_apply, Germ.comp_apply, E]; simpa using e i, fun w i d l => ?_,
    fun ε i => ⟨_, le_map (u i), by simp [o], by simpa using IsBoundedOnPolydisc.zero⟩⟩
  have n : d ≠ .single i 1 := fun e => by simp [e, Finsupp.weight_single] at l
  rw [Germ.map_apply, E]; simp [coeff_X, n]

theorem IsPartial.exists_isogeny {φ : Y.fibre.Hom X.fibre} [Finite α] (h : IsPartial φ q t) (r : Related P q t y x u) (un : P.Unramified) (odd : 2 < P.p) {j : ℕ} (j0 : 0 < j) :
    ∃ (Y : Chart P y) (X : Chart P x) (ψ : _), Adapted y.weight Y.log ∧ Adapted x.weight X.log ∧
      IsIsogeny Y X (.id _) (.id _) ψ q j (⌈t * j⌉₊ + 2 + 2 ^ Module.finrank ℚ W) := by
  obtain ⟨η, η', ψ, a, b, e, as, ay, ax⟩ := h.shape
  obtain ⟨c, χ, uc, rfl, ac, sh⟩ := exists_shape as
  replace ax := ax.comp (ac _)
  rw [Germ.comp_assoc, ← Germ.map_comp] at ax
  rw [← Germ.map_comp, ← Germ.comp_assoc] at e
  replace b : IsUnit (jacobian (η'.comp c)) := by simpa using b.mul uc
  generalize η'.comp c = θ at ax e b
  have E : ((θ.comp χ).comp η.inv).map P.res = φ.germ := by rw [Germ.map_comp, ← e, Germ.comp_assoc, ← Germ.map_comp, Germ.comp_inv a]; simp
  have S (a) : φ.addr ⟨_, r.source a⟩ = ⟨_, r.target a⟩ := Subtype.ext (h.site a _)
  refine ⟨⟨Y, _, isAut_map a⟩, ⟨X, _, isAut_map b⟩, (θ.comp χ).comp η.inv, by simpa [Chart.log, h.source], by simpa [Chart.log, h.target], un, fun _ => rfl, rfl, ?_,
    E ▸ pull_injective h.finite, fun a b => ?_, r.target, r.source, ?_⟩
  · convert sh _
    simp only [inCharts, Abelian.Germ.map_map, RingHom.id_comp, ← Germ.map_inv b, ← Germ.map_comp]
    rw [Germ.comp_assoc, Germ.inv_comp a, Germ.comp_id, ← Germ.comp_assoc, Germ.inv_comp b, Germ.id_comp]
  · simpa only [S, Subtype.mk.injEq] using (h.injective.eq_iff (a := ⟨_, r.source a⟩) (b := ⟨_, r.source b⟩)).symm
  have := r.pos
  obtain ⟨m, i, k⟩ := below_of_states φ (Nat.coprime_of_lt_prime two_ne_zero odd P.prime).symm y.ample (x.ample.nsmul j0) (l := ⌈t * j⌉₊) (by positivity) (fun d => by
    have := d.nonneg (Y.fibre.regular y.ample)
    refine ((d.push φ).Θ_nsmul x.ample j0).trans_le ((mul_le_mul_of_nonneg_left (h.degree d) j.cast_nonneg).trans ?_)
    grw [d.Θ_nsmul y.ample (by positivity), ← Nat.le_ceil, ← mul_assoc, mul_comm t]) (Set.finite_range fun a => (⟨_, r.source a⟩ : tame y.Λ P.p)).toFinset
  refine ⟨fun a => m ⟨_, r.source a⟩, fun a => i _ (by simp), fun f mf => ?_⟩
  obtain ⟨g, mg, e⟩ := mem_mapSys_res (k _ ⟨_, mem_mapSys _ mf, rfl⟩)
  exact ⟨g, mg, fun a => by rw [Germ.map_pull, E, ← S]; exact congrFun e _⟩

variable (V W ι α) in
theorem specialises_of_partial [Finite α] (δ0 : 0 < δ) (δ1 : δ ≤ 1) : ∃ s > 1, ∀ x : Problem V ι α, ∀ t₀ > 0, ∃ h > 0, ∃ p₀ : ℕ,
    ∀ {P : QPlace} {y : Problem W ι α} {Y : Abelian.Model y.A y.Λ P} {X : Abelian.Model x.A x.Λ P} {φ : Y.fibre.Hom X.fibre} {q t u}, p₀ < P.p → P.Unramified → t₀ ≤ t →
      IsPartial φ q t → Related P q t y x u → 1 ≤ u → u ≤ s → y.Specialises P (.id _) x h δ t := by
  obtain ⟨s, s1, H⟩ := exists_depth V ι (Option α) δ0 δ1
  refine ⟨s, s1, fun x t₀ t0 => ?_⟩
  specialize H (more x)
  obtain ⟨j, j0, big⟩ := ((eventually_gt_atTop 0).and (eventually_linear (lt_mul_of_one_lt_right t0 s1) (3 + 2 ^ Module.finrank ℚ W))).exists
  obtain ⟨C, lift⟩ := exists_lifts W (more x) j0
  obtain ⟨κ, w, N, τ, Δ, Δ0, sl, sm, hΔ⟩ := H C
  refine ⟨Δ, Δ0, C + 2, @fun P y Y X φ q t u l un le h r u1 us => of_more ?_⟩
  replace r : Related P q t (more y) (more x) u := ⟨r.pos, by simp only [r.order], r.weight, r.vol, Option.rec (by simp) r.target, Option.rec (by simp) r.source⟩
  obtain ⟨Y, X, ψ, ay, ax, iso⟩ := IsPartial.exists_isogeny (y := more y) (x := more x) (φ := φ)
    ⟨h.injective, Option.rec (fun _ => congrArg Subtype.val (map_zero φ.addr)) h.site, h.finite, h.degree, h.source, h.target, h.shape⟩ r un (by omega) j0
  have ⟨κ0, _, _, _, _, _, _, _, _, _⟩ := sl
  have := r.pos
  refine ((lift (by omega) (by positivity) iso).mono (s' := t * s) ?_).up (fun _ => rfl) r sl (fun i => rpow_gt (lt_of_le_of_lt (by grw [sl.weight]) sm))
    (ay.schwarz y.weight_pos P.v_p_pos P.v_lt.le (by positivity)) ax κ0.le le_rfl (hΔ · · |>.1) u1 (lt_of_le_of_lt ?_ sl.big)
  · rw [div_le_iff₀ (by positivity)]; push_cast
    linarith [Nat.ceil_lt_add_one (a := t * j) (by positivity), mul_le_mul_of_nonneg_right le (mul_nonneg (sub_nonneg.2 s1.le) j.cast_nonneg)]
  · grw [pow_succ', us, (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))).trans sl.poles.le]

end SteinbergForms.Legs.Congr
