import Gln.GaussianModel.Varieties.Fibre.LargePlace.Main
import Gln.GaussianModel.Varieties.Fibre.PermutationGraphs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Topology Module RamanujanBound RamanujanBound.Variety Function Finset GaussianCohomology GaussianFoundations.Laurent Contract ClassSpace Weil Generic
open Jets (rlen)
open scoped CorrespondenceSpace

variable {A F R : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Flat A Qbar] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R]
  {P : Factor} {m : ℕ} {c : Equiv.Perm (Fin m) → ℝ} {i : ℕ}

theorem isClosed {Z : Variety Qbar} [Z.Projective] [Z.IsSmooth] (V : Submodule ℝ (ClassSpace Z R)) : IsClosed (V : Set (ClassSpace Z R)) := V.closed_of_finiteDimensional

section
variable {Z : Variety Qbar} [e : Embedded Z (P.power m)] [Z.IsSmooth]

theorem exists_differences (i : ℕ) : ∃ u : ClassSpace Z R, IsNilpotent (u - 1) ∧ ∀ x : ClassSpace Z R,
    ∑ j : Fin m → Fin (i + 1), (∏ k, (-1 : ℝ) ^ (j k).1 * i.choose (j k)) • twist (e.unit (i - j ·)) x = (∏ k, logLine (e.system k).deg ^ i) * (u * x) := by
  let π := Ideal.Quotient.mkₐ ℝ (nilradical (ClassSpace Z R))
  have (g : Z.G) : ∃ u, π u = 1 ∧ -1 + twist g (1 : ClassSpace Z R) = logLine g * u := by
    have : π (logLine g) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ⟨_, by rw [← mul_one (_ ^ _), ← chern_pow_eq_mul, chern_pow _ Z.dim.lt_succ_self]; rfl⟩
    refine ⟨∑ j ∈ range (Z.dim + 1), ((j + 1).factorial : ℝ)⁻¹ • logLine g ^ j, by simp [sum_range_succ', this], ?_⟩
    rw [twist_eq_sum g (n := Z.dim + 1 + 1) (by omega), sum_range_succ' _ (_ + 1)]
    simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, chern_pow_eq_mul]; simp [mul_sum, pow_succ']
  choose u one eq using this
  let L : AddChar Z.G (ClassSpace Z R) := ⟨(twist · 1), by simp, fun _ _ => by rw [twist_mul, one_mul, ClassSpace.twist_twist]⟩
  refine ⟨∏ k, u (e.system k).deg ^ i, Ideal.Quotient.eq.1 (show π _ = π 1 by simp [one]), fun x => ?_⟩
  rw [← mul_assoc, ← prod_mul_distrib]
  simp only [← mul_pow, ← eq, add_pow, sum_range, Fintype.prod_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have : twist (e.unit (i - j ·)) (1 : ClassSpace Z R) = ∏ k, L (e.system k).deg ^ (i - j k) := by
    simp only [← L.map_nsmul_eq_pow, ← e.unit_single]
    exact (congrArg L ((congrArg e.unitHom (pi_eq_sum_univ' _)).trans (by simp only [map_sum, map_nsmul]; rfl))).trans (map_prod L.toMonoidHom (fun k => .ofAdd ((i - j k) • e.unit (Pi.single k 1))) _)
  rw [← one_mul x, ← twist_mul, this]; simp [Algebra.smul_def, prod_mul_distrib, L]; ring

theorem permute_deg (σ k) : (e.permute σ).deg (e.system k).deg = (e.system (σ k)).deg := (e.lift_degree ..).trans (by simp [Pi.single_apply])

theorem sum_graph_eq_zero {u : _ → ClassSpace Z R} (π : Equiv.Perm (Fin m) → Map Z Z) [∀ σ, (π σ).Linear] (val : ∀ σ k j, (π σ).ring ((e.system k).val j) = (e.system (σ k)).val j)
    (deg : ∀ σ k, (π σ).deg (e.system k).deg = (e.system (σ k)).deg) (nil : ∀ σ, IsNilpotent (u σ - 1))
    (h : ∑ σ, c σ • ClassSpace.push ((Map.id Z).pair (π σ⁻¹)) ((∏ k, logLine (e.system k).deg ^ i) * u σ) = 0) (y : ClassSpace (Z.prod Z) R) :
    ∑ σ, c σ • (pull (Z.fst Z) (∏ k, logLine (e.system k).deg ^ i) * pull ((π σ⁻¹).prodMap (.id Z)) y) = 0 := by
  have T {X Y : Variety Qbar} [X.Projective] [X.IsSmooth] [Y.Projective] [Y.IsSmooth] (f : Map X Y) [f.Linear] : ∃ φ : ClassSpace Y R →ₐ[ℝ] ClassSpace X R, ∀ x, φ x = pull f x :=
    ⟨.ofLinearMap (pull f).1 (pull_one _) (pull_mul _), fun _ => rfl⟩
  have ext {f g : Map Z Z} [f.Linear] [g.Linear] (r : ∀ k j, f.ring ((e.system k).val j) = g.ring ((e.system k).val j)) (d : ∀ k, f.deg (e.system k).deg = g.deg (e.system k).deg) :
    f = g := e.hom_ext (fun v => r v.1 v.2) d
  have one : π 1 = .id Z := ext (val 1) (deg 1)
  have mul (σ τ) : π (σ * τ) = (π τ).comp (π σ) := ext (fun _ _ => by simp only [Map.comp_ring, RingHom.comp_apply, val]; rfl)
    fun _ => by simp only [Map.comp_deg, AddMonoidHom.comp_apply, deg]; rfl
  have sym (σ) : pull (π σ) (∏ k, logLine (e.system k).deg ^ i : ClassSpace Z R) = ∏ k, logLine (e.system k).deg ^ i := by
    obtain ⟨φ, eq⟩ := T (π σ)
    rw [← eq, map_prod]; exact Fintype.prod_equiv σ _ _ fun k => by rw [map_pow, eq, pull_logLine, deg]
  generalize (∏ k, logLine (e.system k).deg ^ i : ClassSpace Z R) = w at h sym ⊢
  obtain ⟨ψ, first⟩ := T (Z.fst Z)
  choose φ eq using fun σ => T ((π σ).prodMap (.id Z))
  have fix (σ) : φ σ (ψ w) = ψ w := .trans (by simp [eq, first, Map.prodMap]) (congrArg ψ (sym σ))
  refine .trans (Fintype.sum_equiv (.inv _) _ _ fun σ => ?_) <|
    sum_smul_eq_zero ⟨⟨φ, AlgHom.ext (by simp [eq, one, Map.prodMap])⟩, fun σ τ => AlgHom.ext (by simp [eq, mul, Map.prodMap])⟩ (c ·⁻¹) fix (u := (ψ <| u ·⁻¹))
      (fun σ => by simpa only [map_sub, map_one] using (nil σ⁻¹).map ψ) (fun y => ?_) y
  · rw [MonoidHom.coe_mk, OneHom.coe_mk, map_mul, fix, Equiv.inv_apply, inv_inv, eq, first]
  refine .trans (Fintype.sum_equiv (.inv _) _ _ fun σ => ?_) ((map_sum ..).symm.trans (congr(y ⊚ $h).trans (map_zero _)))
  have (x : ClassSpace Z R) : ClassSpace.push ((Map.id Z).pair (π σ)) x = CorrespondenceSpace.graph (π σ) ⊚ CorrespondenceSpace.mult x := by rw [CorrespondenceSpace.comp_mult]; simp [CorrespondenceSpace.graph, mul_push]
  simp only [Equiv.inv_apply, inv_inv]
  rw [map_smul, this, ← CorrespondenceSpace.comp_assoc, CorrespondenceSpace.comp_mult, CorrespondenceSpace.comp_graph, pull_mul, MonoidHom.coe_mk, OneHom.coe_mk, eq, first, first]

end

open CategoryTheory CartesianMonoidalCategory in
theorem perms_ordinary : letI Z := (power P m).var; letI e := (power P m).e
    perms (X := P) (ordinary R) (CorrespondenceSpace.mult (logLine ((base P).e.system ()).deg ^ i)) c =
      ∑ σ, c σ • (pull (Z.fst Z) (∏ k, logLine (e.system k).deg ^ i) * pull ((e.permute σ⁻¹).prodMap (.id Z)) (CorrespondenceSpace.Δ Z)) := sum_congr rfl fun σ _ => congrArg _ <| by
  have eq : (power P m).e.permute σ⁻¹ = (perm P σ⁻¹).map := (power P m).e.hom_ext
    (Sigma.forall.2 <| σ.surjective.forall.2 fun k j => (permute_inv_system _ σ k j).trans (perm_val σ k j).symm) fun k =>
      (((power P m).e.lift_degree ..).trans (by simp [Pi.single_apply])).trans <| ((isBlock_proj P (σ⁻¹ k)).deg ()).symm.trans <|
        congr(($(perm_proj (P := P) σ⁻¹ k)).map.deg _).symm.trans (congrArg _ ((isBlock_proj P k).deg ()))
  have graph : (ordinary R).pull (lift (fst _ (power P m) ≫ perm P σ⁻¹) (snd ..)) ((ordinary R).Δ _) =
      ∏ k, (ordinary R).pull (lift (fst .. ≫ proj P k) (snd .. ≫ proj P (σ k))) ((ordinary R).Δ _) := (ordinaryCurve R).real_injective <| by
    have : (ordinaryCurve R).super.Δ _ = _ := Super.Δ_power ((normal_ordinary R).super _) (isPower_proj P (m := m)) (by simp)
    simp [this]; rw [← Equiv.prod_comp σ]; simp
  let w : (ordinary R).A (base P) := logLine ((base P).e.system ()).deg
  have mult : CorrespondenceSpace.mult (logLine ((base P).e.system ()).deg ^ i) = (ordinary R).pull (fst ..) (w ^ i) * (ordinary R).Δ (base P) := (CorrespondenceSpace.Δ_comp _).symm.trans (CorrespondenceSpace.comp_mult ..)
  have line (k) : logLine ((power P m).e.system k).deg = (ordinary R).pull (proj P k) w := ((pull_logLine ..).trans (congrArg _ ((isBlock_proj P k).deg ()))).symm
  simp only [eq, line, mult]
  change _ = (ordinary R).pull (fst ..) (∏ k, (ordinary R).pull (proj P k) w ^ i) * (ordinary R).pull (lift (fst _ (power P m) ≫ perm P σ⁻¹) (snd ..)) ((ordinary R).Δ _)
  rw [graph]; simp [prod_mul_distrib]

variable [OpField F] [Algebra Qbar F] [IsHard (lin F)] [AlgClosed F] {γ : Germs F R} [γ.HasModels] [NeZero m] {X : Variety A} [e : Embedded X (P.power m)] [Jets.Base X]

omit [NeZero m] in
theorem perms_zero {φ ψ} {c : Equiv.Perm (Fin 0) → ℝ} (h : perms (X := P) (scaled γ) φ c = 0) : perms (X := P) (ordinary R) ψ c = 0 := by
  simp only [perms, univ_eq_empty, prod_empty, ← sum_smul, smul_eq_zero] at h ⊢
  refine h.imp_right fun z => ?_
  have := subsingleton_of_zero_eq_one z.symm
  have fixed : ∀ i, (square P 0).S.moving i = false := Sum.rec nofun nofun
  refine Motive.eq_zero_of_dot (X := (square P 0).var) 1 fun y => ?_
  have l := Λ.lim_const γ fixed y
  rw [show Λ.frame _ γ 1 y = 0 from this.elim ..] at l
  simpa [Blocks.volAt_fixed fixed, dot_def] using l.chi

variable (γ) in
structure IsLargePrimePlace (v : Place A) : Prop where
  one : v.q = 1
  scale : Tendsto v.N v.filter (γ.filter.map γ.n)
  out : ∃ (V : Primes v.toLocal) (s : Residue R V), s.χ v.π = 0 ∧ (∃ c : ℕ, ∀ j, V.p j ≤ v.N j.1 ∧ v.N j.1 ≤ c * V.p j) ∧
    ∃ τ ∈ Set.Ioc (0 : ℝ) 1, Tendsto (fun j => (V.p j / v.N j.1 : ℝ)) V.filter (𝓝 τ)

set_option maxHeartbeats 600000 in
theorem perms_of_giant (C : Variety A) [Embedded C (curve.blocks false)] [Jets.Base C] (g : Good (X.prod X) γ Sum.isLeft curve) (const)
    (gen : General A ((P.power m).prod (P.power m))) (spans : Spans g const) [Transfer.Rational A] (top : ↑g.filter ≤ (atTop : Filter ℕ))
    (giant : ∀ t, IsLargePrimePlace γ (g.v t))
    (h : perms (scaled γ) (Λ.mult (Λ.ω (S := P.blocks) (base P).var γ () ^ i)) c = 0) :
    perms (X := P) (ordinary R) (CorrespondenceSpace.mult (logLine ((base P).e.system ()).deg ^ i)) c = 0 := by
  have := Fact.mk top
  rw [perms_ordinary]
  suffices ∀ (Z : Variety Qbar) [e : Embedded Z (P.power m)] [Z.IsSmooth], ∃ u : _ → ClassSpace Z R, (∀ σ, IsNilpotent (u σ - 1)) ∧
    ∑ σ, c σ • ClassSpace.push ((Map.id Z).pair (e.permute σ⁻¹)) ((∏ k, logLine (e.system k).deg ^ i) * u σ) = 0 from
    have ⟨_, nil, z⟩ := this (power P m).var; sum_graph_eq_zero _ (Embedded.permute_system _) permute_deg nil z _
  intro Z e' _
  let Φ : (_ → ClassSpace Z R) →ₗ[ℝ] ClassSpace (Z.prod Z) R := ∑ σ, c σ • (ClassSpace.push ((Map.id Z).pair (e'.permute σ⁻¹))).1 ∘ₗ .mulLeft ℝ (∏ k, logLine (e'.system k).deg ^ i) ∘ₗ .proj σ
  have val (u) : Φ u = ∑ σ, c σ • ClassSpace.push ((Map.id Z).pair (e'.permute σ⁻¹)) ((∏ k, logLine (e'.system k).deg ^ i) * u σ) := LinearMap.sum_apply ..
  clear_value Φ
  suffices Φ 1 ∈ (Submodule.pi .univ fun _ => (nilradical (ClassSpace Z R)).restrictScalars ℝ).map Φ from
    have ⟨n, nil, z⟩ := this; ⟨1 - n, fun σ => by simpa using! nil σ trivial, by rw [← val, map_sub, z, sub_self]⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).1 fun ℓ kills => ?_
  obtain ⟨x, dual⟩ := exists_dot ℓ
  obtain ⟨n, α, y, sum⟩ := Submodule.mem_span_set'.1 (mem_of_isClosed_of_measures R (Z.prod Z) (X.prod X) (V := .span ℝ {x | ∃ T : Probe R _, T.Measures (X.prod X) x})
    (isClosed _) (fun T _ m => Submodule.subset_span ⟨T, @m⟩) x)
  choose T meas using (y · |>.2)
  obtain ⟨⟨o, wide⟩, start, le⟩ := exists_wide X, Finite.exists_le fun j : _ × _ => (T j.1).start j.2
  obtain ⟨a, roomy⟩ := (((tendsto_add_atTop_nat o).comp (tendsto_add_atTop_nat i)).eventually (eventually_twistLargeForKernels (X.prod X))).exists
  obtain ⟨a', ⟨b, lb, w, small⟩, large⟩ := ((exists_small C g const c gen spans i (giant · |>.one) h).and (eventually_gt_atTop (2 * (a + i + o) + start))).exists
  obtain ⟨⟨t, small⟩, b, rfl⟩ := small.exists, Nat.exists_eq_add_of_le' (show a + i + o ≤ b by omega)
  obtain ⟨one, scale, V, s, kill, ⟨d, bound⟩, τ, hτ, ratio⟩ := giant t
  have hu : (g.L t).u = ((g.v t).N · • 1) := funext₂ fun n k => by obtain _ | _ := k <;> simp [(g.isUnitLayout_at_each_place t).u, Place.scale, one, Blocks.units]
  have scaled : Scaled V.p ((g.L t).u ·.1) := ⟨fun _ => (g.L t).pos _, fun j _ => by simpa [hu] using (bound j).1, d, fun j _ => by simpa [hu] using (bound j).2⟩
  have U (j) := ((T j).nonempty_raised (g.L t) scaled.le).some
  obtain ⟨u, unit, diff⟩ := exists_differences (Z := Z) (R := R) i
  let B := ∑ j, |α j| * ∑ d ∈ .Icc a' w, rlen s.Λ ((U j).module s.pair.left s.χ d)
  suffices ∀ ε > 0, |τ ^ (m * P.d) * ℓ (Φ 1)| ≤ ε * B by
    simpa [hτ.1.ne'] using ge_of_tendsto (x := 𝓝[>] 0) ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const B) (eventually_nhdsWithin_of_forall this) |>.trans_eq (zero_mul _) |> abs_nonpos_iff.1
  intro ε pos
  obtain ⟨D, r, hD, hr, small⟩ := small τ (Set.Ioc_subset_Icc_self hτ) ε pos
  choose Y carried gives using fun σ => s.exists_gives Z b hu (g.v t).tendsto_N ratio scaled hτ roomy wide gen scale σ (D := D)
    { hD with letters := fun w k d l => le_trans (by omega) (hD.letters w k d l), long := fun w k => le_trans (by omega) (hD.long w k) } hr
  choose z nil eq using carried
  have total : τ ^ (m * P.d) * ℓ (Φ 1) = ∑ j, α j * ((y j).1 ⬝ Φ (u * z ·)) := by
    have := (Submodule.mem_dualAnnihilator _).1 kills _ ⟨(u * z ·) - τ ^ (m * P.d) • 1, fun σ _ => Set.mem_of_eq_of_mem (by dsimp; ring)
      (add_mem ((nilradical _).mul_mem_right (z σ) unit) (nil σ)), rfl⟩
    rw [map_sub, map_sub, map_smul, map_smul, sub_eq_zero, ← dual, ← sum] at this
    simpa using this.symm
  rw [total, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  have graded := (U j).graded s.χ s.coef kill
  rw [abs_mul, mul_left_comm]; gcongr
  convert small (regular s.χ) _ ((congrArg (RingEquiv.moduleEndSelf _) kill).trans (map_zero _)) (moduleDim_self.trans_ne ENNReal.one_ne_top)
    ⟨graded, fun _ _ k a t => Fibre.mem_top _ _ (k.1 a t)⟩ fun d l => ?_
  · simp only [map_sum, map_smul, gives _ (meas j) (fun k => (le (j, k)).trans (by omega)) (U j), val, ← diff, ← eq, ← push_twist, smul_sum, mul_smul]
    congr! 9; change _ = e'.unit _ + (e'.permute _).deg (e'.unit 0); rw [e'.unit_nought, map_zero, add_zero]; rfl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show a + i + o ≤ d by omega)
    exact (s.degreeDefect_nonpos (meas j) (U j) scaled (fun k => (le (j, k)).trans (by omega)) (roomy.line <| (g.L t).pos ·)).antisymm (graded.degreeDefect_nonneg _)

end GaussianVarieties.Fibre
