import Gln.GaussianModel.SteinbergForms.Deformation.Sections.RealRayClasses

noncomputable section
namespace SteinbergForms.Deform.Sections
open Abelian Filter Topology Submodule MvPowerSeries IsLocalRing Function
open Fintype (card)
open scoped ComplexOrder

variable {V ι α O R : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [CommRing O] [CommRing R] {p : ℕ} {A : Torus V ι} {Λ Λ' : Submodule ℤ V} {π ϖ : O}

theorem pullAt_sub_mem {ψ χ : α → Abelian.Germ ι ι O} (h : ∀ a, (ψ a).map (Ideal.Quotient.mk (.span {π})) = (χ a).map (Ideal.Quotient.mk _)) (f) :
    pullAt ψ f - pullAt χ f ∈ multiples π := by
  choose g e using fun a => (map_mk_eq_iff (ϖ := π) (f := pullAt ψ f a) (g := pullAt χ f a)).1 (by simp [Germ.map_pull, h])
  exact ⟨g, funext e⟩

theorem under_pullAt {ψ χ : α → Abelian.Germ ι ι O} (h : ∀ a, (ψ a).map (Ideal.Quotient.mk (.span {π})) = (χ a).map (Ideal.Quotient.mk _)) (S : Submodule O _) :
    Under π (S.map (pullAt ψ).toLinearMap) (S.map (pullAt χ).toLinearMap) :=
  ⟨1, isUnit_one, by rintro _ ⟨f, m, rfl⟩; simpa using add_mem_sup (mem_map_of_mem (f := (pullAt χ).toLinearMap) m) (pullAt_sub_mem h f)⟩

def Near (ψ : α → Abelian.Germ ι ι O) (r : ℕ) (c : O) (m : ℝ) (U U' : Submodule O (α → MvPowerSeries ι O)) : Prop :=
  ∃ (e : Fin r → α → MvPowerSeries ι O) (s : Finset (α → MvPowerSeries ι O)), (∀ a, Bijective (combine (ψ a) (e · a))) ∧ s.card ≤ m ∧
    ∀ Z, span O s ≤ Z → multiples c ≤ Z → span O (.range e) * U.map (pullAt ψ).toLinearMap ⊔ Z = U' ⊔ Z

theorem Near.mono {ψ : α → Abelian.Germ ι ι O} {r c c' m m' U U'} (h : Near ψ r c m U U') (d : c' ∣ c) (l : m ≤ m') : Near ψ r c' m' U U' :=
  let ⟨e, s, a, b, c⟩ := h; ⟨e, s, a, b.trans l, fun Z x y => c Z x ((multiples_le d).trans y)⟩

variable [Finite α] [IsLocalRing O]

theorem under_of_fibre {X : Scheme A Λ' p O} {Y : Scheme A Λ p O} {f : (X.map (residue O)).Hom (Y.map (residue O))} (e : maximalIdeal O = .span {π})
    {K H} (b : Below (f.sys K) ((X.map (residue O)).Θ H)) {χ : Abelian.Germ ι ι O} (l : χ.map (residue O) = f.germ) (j : O →+* R) (s : α → _) :
    Under (j π) ((sec (Y.map j) (f.addr ∘ s) K).map (pullAt fun _ => χ.map j).toLinearMap) (sec (X.map j) s H) := by
  obtain ⟨v, i, b⟩ := b (Set.finite_range s).toFinset
  obtain ⟨u, rfl⟩ : ∃ u, mapJets (residue O) u = v := ((residue_surjective (R := O)).comp_left (α := ι →₀ ℕ)).comp_left v
  refine ⟨restrict s (mapJets j u), Pi.isUnit_iff.2 fun a => .map (MvPowerSeries.map j)
    (isUnit_iff_residue.2 (isUnit_iff_constantCoeff.1 (i (s a) (by simp))).ne_zero), ?_⟩
  rintro _ ⟨_, ⟨F, m, rfl⟩, rfl⟩
  refine (mapSys_le j (S' := (sec (X.map j) s H ⊔ multiples (j π)).comap
    (.mulLeft R (restrict s (mapJets j u)) ∘ₗ (pullAt fun _ => χ.map j).toLinearMap ∘ₗ (restrict (f.addr ∘ s)).toLinearMap))).2 (fun F m => ?_) m
  have {x} (m : x ∈ mapSys (residue O) (X.Θ H)) : ∃ G ∈ X.Θ H, mapJets (residue O) G = x := by
    induction m using span_induction with
    | mem _ m => exact m
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b => obtain ⟨f, a, rfl⟩ := a; obtain ⟨g, b, rfl⟩ := b; exact ⟨_, add_mem a b, map_add ..⟩
    | smul r _ _ a => obtain ⟨f, a, rfl⟩ := a; obtain ⟨c, rfl⟩ := residue_surjective r; exact ⟨_, smul_mem _ c a, mapJets_smul ..⟩
  obtain ⟨G, n, g⟩ := this (b _ ⟨_, mem_mapSys _ m, rfl⟩)
  choose y q using fun a => (map_mk_eq_iff (ϖ := π) (f := u a * χ.pull (F (f.addr a))) (g := G a)).1
    (by rw [← e]; exact .trans (show MvPowerSeries.map (residue O) _ = _ by simp [Germ.map_pull, l]) congr($g.symm a))
  refine mem_sup_multiples.2 ⟨restrict s (mapJets j y), _, mem_mapSys j n, funext fun a => ?_⟩
  rw [← map_smul, ← mapJets_smul]; simp [q, Germ.map_pull]

variable [Algebra O R] [A.HasCM] [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ]

structure Good (π : O) (X : Scheme A Λ p R) (s : α → tame Λ p) (ρ : Ray A Λ) : Prop extends Descends α O R where
  defined : ∀ᶠ t in atTop, Defined O (sec X s (ρ.cls t))
  separates : Separates s (((reg X s).restrictScalars O).comap (up R))
  etale : ∃ y : ι → α → MvPowerSeries ι O, (∀ i, up R (y i) ∈ reg X s) ∧ Unramified (algebraMap O R π) (.range fun i => up R (y i)) (reg X s)

omit [Finite α] [IsLocalRing O] in
theorem up_pullAt (ψ : α → Abelian.Germ ι ι O) (f) : up R (pullAt ψ f) = pullAt (fun a => (ψ a).map (algebraMap O R)) (up R f) :=
  funext fun _ => Germ.map_pull ..

variable [IsLocalRing R] [IsDomain R] [IsDomain O] {X : Scheme A Λ' p R} {Y : Scheme A Λ p R} {s : α → tame Λ p} {s' : α → tame Λ' p} {ρ : Ray A Λ} {ρ' : Ray A Λ'}

theorem Good.exists_lift (gy : Good π Y s ρ) (gx : Good π X s' ρ') (z : π ≠ 0) (n : ¬IsUnit π) (fs : s.FactorsThrough s') (χ : Abelian.Germ ι ι O)
    (h : ∀ K, A.Ample Λ K → ∃ H, A.Ample Λ' H ∧ Under (algebraMap O R π) ((sec Y s K).map (pullAt fun _ => χ.map (algebraMap O R)).toLinearMap) (sec X s' H)) :
    ∃ ψ : α → Abelian.Germ ι ι O, (∀ a {Q : Type} [CommRing Q] (g : O →+* Q), g π = 0 → (ψ a).map g = χ.map g) ∧
      ∃ y, Unramified (algebraMap O R π) y (reg Y s) ∧ ∀ x ∈ y, pullAt (fun a => (ψ a).map (algebraMap O R)) x ∈ reg X s' := by
  classical
  have n' : algebraMap O R π ∈ maximalIdeal R := fun u => n (isUnit_of_dvd_one (gx.dvd u.dvd))
  have loc := local_reg X s' ((map_ne_zero_iff _ gx.injective).2 z) n'
  obtain ⟨y, ym, r⟩ := gy.etale
  let Z (a) : Abelian.Germ ι ι O := ⟨fun i => y i a - C (constantCoeff (y i a)), by simp⟩
  have u (a) : IsUnit (jacobian (Z a)) := by
    refine (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_dvd_one (gx.dvd ((residue_ne_zero_iff_isUnit _).1 fun d => ?_).dvd))
    rw [RingHom.map_det, RingHom.map_det] at d
    obtain ⟨v, o, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d
    refine o (funext fun i => ?_)
    obtain ⟨x, m, -, c⟩ := gy.separates.coords a i
    have k (j : ι) (f : MvPowerSeries ι R) : coeff (.single j 1) f = constantCoeff (MvPowerSeries.pderiv j f) := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]; simp
    have := r.eq_zero (O' := ResidueField R) ⟨(residue R).comp (constantCoeff.comp (Pi.evalRingHom _ a)), by simp [MvPowerSeries.algebraMap_apply]⟩
      (∑ j, (coeff (.single j 1) ∘ₗ LinearMap.proj a).smulRight (v j))
      (fun f g => by simp [k, Finset.mul_sum, ← Finset.sum_add_distrib, Algebra.smul_def, add_mul, mul_assoc]; rfl) ((residue_eq_zero_iff _).2 n')
      (by rintro _ ⟨j, rfl⟩; simpa [Matrix.mulVec, dotProduct, jacobian, Z, coeff_C, up_apply, Algebra.smul_def, -algebraMap_smul] using congrFun e j)
      (x := up R x) m
    simpa [up_apply, c] using this
  have (i : ι) : ∃ w, up R (pullAt (fun _ => χ) (y i) - π • w) ∈ reg X s' ∧ ∀ a, constantCoeff (w a) = 0 := by
    set x := pullAt (fun _ => χ) (y i)
    obtain ⟨K, k, θ, m, j, d⟩ := ym i
    obtain ⟨H, a, l⟩ := h K k
    obtain ⟨_, m, _, e, l⟩ := l.exists_ratio loc m j
    obtain ⟨w, H, a, θ, m, j, d⟩ := mem_sup_multiples.1 (sup_le_sup_right (ratio_le_reg a m e) _ (l _ d))
    obtain ⟨t, b, df⟩ := (((Grows.const (mem_classes a)).under ρ'.grows (fun _ => a) (by simpa using ρ'.posDef) X s').and gx.defined).exists
    obtain ⟨v, j, l⟩ := gx.under (c := π) (S := (sec X s' H ⊔ multiples (algebraMap O R π)).comap (.mulLeft R θ)) (.trans ⟨θ, j, fun _ => id⟩ b.weaken) le_rfl df
    obtain ⟨w₁, m₁⟩ := mem_sup_multiples.1 (l 1 (mem_down.2 (mem_sup_left (by simpa using m))))
    obtain ⟨w₂, m₂⟩ := mem_sup_multiples.1 (l x (mem_down.2 (mem_sup_multiples.2 ⟨θ * w, by rwa [up_pullAt, ← mul_smul_comm, LinearMap.mulLeft_apply, ← mul_sub]⟩)))
    obtain ⟨v', e⟩ := (Pi.isUnit_iff (x := v * 1 - π • w₁) |>.2 fun a => isUnit_iff_residue.2 (by
      simpa [-residue_eq_zero_iff, (residue_eq_zero_iff _).2 n] using isUnit_iff_residue.1 (j.apply a))).exists_right_inv
    obtain ⟨w, m⟩ : ∃ w, up R (x - π • w) ∈ reg X s' := ⟨v' * (w₂ - w₁ * x), _, ρ'.ample t, _, mem_down.1 m₁, .map _ (.of_mul_eq_one _ e), by
      rw [← map_mul, ← mem_down]; convert m₂ using 1
      simp only [Algebra.smul_def] at e ⊢; linear_combination (algebraMap O _ π * (w₁ * x - w₂)) * e⟩
    obtain ⟨w', m', c⟩ := gx.separates.exists_jets (g := w) (fun a b e => by
      have : π • w a = π • w b := by simpa [x, gy.separates.factors _ (ym i) (fs e)] using gx.separates.factors _ m e
      ext d; exact mul_left_cancel₀ z congr(coeff d $this)) 1
    refine ⟨w - w', ?_, fun a => mem_deep_one.1 (sub_mem_comm_iff.1 (c a))⟩
    rw [smul_sub, ← sub_add, map_add]; exact add_mem m (Subalgebra.smul_mem _ m' π)
  choose w m c using this
  let T (a) : Abelian.Germ ι ι O := ⟨fun i => (Z a).comp χ i - π • w i a, by simp [c]⟩
  refine ⟨fun a => (Z a).inv.comp (T a), fun a Q _ g e => ?_, _, r, ?_⟩
  · rw [Germ.map_comp, show (T a).map g = ((Z a).comp χ).map g by ext; simp [T, e, -Germ.map_comp], ← Germ.map_comp, ← Germ.comp_assoc, Germ.inv_comp (u a),
      Germ.id_comp]
  rintro _ ⟨i, rfl⟩
  rw [← up_pullAt]
  convert m i using 2
  ext1 a
  have : (Z a).comp ((Z a).inv.comp (T a)) i = T a i := by rw [← Germ.comp_assoc, Germ.comp_inv (u a), Germ.id_comp]
  change Germ.pull _ (_ - _) = χ.pull (_ - _) - _ at this
  simpa only [map_sub, Germ.pull_C, sub_right_comm _ (C _), sub_left_inj, Pi.sub_apply, pullAt_apply, Pi.smul_apply] using this

variable [IsNoetherianRing O] [Nonempty α]

theorem Good.near (gy : Good π Y s ρ) (gx : Good π X s' ρ') (u : Uniformiser ϖ) {χ} (f : Germ.IsFinite χ) {ψ : α → Abelian.Germ ι ι O}
    (red : ∀ a, (ψ a).map (residue O) = χ) {c : ℝ → O} (d : ∀ t, ϖ ∣ c t) {κ : ℝ} (o : 0 < κ)
    (h : ∀ᶠ t in atTop, Under (algebraMap O R (c t)) ((sec Y s (ρ.cls t)).map (pullAt fun a => (ψ a).map (algebraMap O R)).toLinearMap) (sec X s' (ρ'.cls (κ * t)))) :
    χ.length * A.vol Λ ρ.pol ≤ κ ^ card ι * A.vol Λ' ρ'.pol ∧ ∀ μ ∈ Set.Ioc 0 κ, ∀ m > (2 * κ ^ card ι - μ ^ card ι) * A.vol Λ' ρ'.pol - χ.length * A.vol Λ ρ.pol,
      ∀ᶠ t in atTop, Near ψ χ.length (c t) (m * t ^ card ι) (down O (sec Y s (ρ.cls t))) (down O (sec X s' (ρ'.cls (μ * t)))) := by
  obtain ⟨e, m, b⟩ := gx.separates.exists_basis u f
  replace b := fun a => b a _ (red a)
  obtain ⟨G, g, θ, -, i, m⟩ := exists_denominator (X := X) (s := s') (fg_span (Set.finite_range fun i => up R (e i))) (span_le.2 (Set.range_subset_iff.2 m))
  have key {μ ν} (x : μ ∈ Set.Ioc 0 κ) (y : κ < ν) : ∀ᶠ t in atTop, χ.length * A.vol Λ (ρ.cls t) ≤ A.vol Λ' (ρ'.cls (ν * t)) ∧
      Near ψ χ.length (c t) (2 * A.vol Λ' (ρ'.cls (ν * t)) - χ.length * A.vol Λ (ρ.cls t) - A.vol Λ' (ρ'.cls (μ * t)))
        (down O (sec Y s (ρ.cls t))) (down O (sec X s' (ρ'.cls (μ * t)))) := by
    have n := ρ'.grows.scale (o.trans y)
    filter_upwards [h, gy.defined, (tendsto_id.const_mul_atTop x.1).eventually gx.defined, (tendsto_id.const_mul_atTop (o.trans y)).eventually gx.defined,
      (ρ'.grows.scale x.1).under n (fun _ => ρ'.ample _) (ρ'.posDef_sub (x.2.trans_lt y)) X s',
      ((Grows.const (mem_classes g)).add (ρ'.grows.scale o)).under n (fun _ => g.add (ρ'.ample _)) (by simpa using ρ'.posDef_sub y) X s'] with t h d₁ d₂ d₃ v w
    obtain ⟨l, z, r, j, k, q⟩ := ((d₁.free gx.1 (ρ.ample t)).copies b).exists_near u.span (d₂.free gx.1 (ρ'.ample _)) (d₃.free gx.1 (ρ'.ample _)) (d t)
      (gx.under ((((under_zero.2 ⟨θ, i, m⟩).weaken.mul h).trans (.of_le (sec_mul_le X s' g (ρ'.ample _)))).trans w.weaken) (mul_le.2 (by
        rintro x a _ ⟨y, b, rfl⟩
        rw [mem_down, map_mul]
        refine Submodule.mul_mem_mul (mem_down.1 (span_le.2 ?_ a)) ⟨_, b, (up_pullAt ..).symm⟩
        rintro _ ⟨i, rfl⟩; exact mem_down.2 (subset_span ⟨i, rfl⟩))) d₃)
      (gx.under v.weaken le_rfl d₃)
    rw [Fintype.card_fin] at l k
    refine ⟨l, (z * e ·), r, fun a => ?_, k, ?_⟩
    · convert (IsUnit.isUnit_iff_mulLeft_bijective.1 (j.apply a)).comp (b a); ext1; simp [Finset.mul_sum, mul_assoc]
    · rwa [← mul_assoc, span_mul_span, Set.singleton_mul, ← Set.range_comp] at q
  have vol {μ} (z : 0 < μ) := Torus.vol_smul (A := A) (Λ := Λ') (H := ρ'.pol) μ ▸ (ρ'.grows.scale z).vol
  refine ⟨ge_of_tendsto (x := 𝓝[>] κ) (f := (· ^ card ι * A.vol Λ' ρ'.pol)) (Continuous.continuousWithinAt (by fun_prop)) (eventually_nhdsWithin_of_forall
    fun ν y => le_of_tendsto_of_tendsto (ρ.grows.vol.const_mul _) (vol (o.trans y)) ?_), fun μ x m l => ?_⟩
  · filter_upwards [key ⟨o, le_rfl⟩ y, eventually_gt_atTop 0] with t l z
    grw [← l.1, mul_div_assoc]
  obtain ⟨ν, y, l⟩ := ((by fun_prop : ContinuousAt (fun κ => (2 * κ ^ card ι - μ ^ card ι) * A.vol Λ' ρ'.pol - χ.length * A.vol Λ ρ.pol) κ).eventually_lt_const l).exists_gt
  filter_upwards [key x y, eventually_gt_atTop 0,
    ((((vol (o.trans y)).const_mul 2).sub (ρ.grows.vol.const_mul (χ.length : ℝ))).sub (vol x.1)).eventually_lt_const (u := m) (by linarith)] with t a z l
  exact a.2.mono dvd_rfl ((div_le_iff₀ (by positivity)).1 (le_trans (le_of_eq (by ring)) l.le))

end SteinbergForms.Deform.Sections
