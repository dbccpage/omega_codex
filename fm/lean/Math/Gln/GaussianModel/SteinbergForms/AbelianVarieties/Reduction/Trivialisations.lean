import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Inertia

noncomputable section

namespace SteinbergForms.Abelian.Reduction
open MvPowerSeries Module Torus
open scoped Classical Pointwise

variable {P : QPlace} {V W ι κ σ : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [AddCommGroup W] [Module ℚ W] [Fintype κ] {A : Torus V ι} {B : Torus W κ}
  {H H' : Matrix ι ι ℂ} {Λ : Submodule ℤ V} {L : Submodule ℤ W} {F G : V → MvPowerSeries ι Qbar} {f g : tame Λ P.p → MvPowerSeries ι P.ring}

theorem up_injective : Function.Injective (MvPowerSeries.map (σ := σ) P.ring.subtype) := fun _ _ e => by ext d; exact congr(coeff d $e)

omit [Module ℚ V] in
theorem exists_rep {p} (x : tame Λ p) : ∃ a h, x = ⟨Λ.mkQ a, h⟩ := by obtain ⟨⟨a⟩, h⟩ := x; exact ⟨a, h, rfl⟩

def logOf (log : Germ ι ι Qbar) (x : Germ σ ι P.ring) : ι → MvPowerSeries σ Qbar := log.comp (x.map P.ring.subtype)

section
variable {log : Germ ι ι Qbar}

theorem logOf_injective (u : IsUnit (jacobian log)) : Function.Injective (logOf (σ := σ) (P := P) log) := fun _ _ e =>
  Germ.map_injective Subtype.val_injective (Germ.comp_cancel u (DFunLike.coe_injective e))

@[simp] theorem logOf_zero : logOf log (0 : Germ σ ι P.ring) = 0 := by ext1; simp [logOf]

theorem logOf_comp (x : Germ κ ι P.ring) (z : Germ σ κ P.ring) : logOf log (x.comp z) = (z.map P.ring.subtype).pull.compLeft ι (logOf log x) := by
  ext1; simp [logOf, Germ.comp_pull]

theorem logOf_sum {G : Law ι P.ring} (h : logOf log G.add = logOf (P := P) log (.proj .inl) + logOf (P := P) log (.proj .inr)) (x y : Germ σ ι P.ring) :
    logOf log (G.sum x y) = logOf log x + logOf log y := by rw [Law.sum, logOf_comp, h, map_add, ← logOf_comp, ← logOf_comp]; simp

end

variable (P A Λ) in
structure Triv where
  log : Germ ι ι Qbar
  isUnit : IsUnit (jacobian log)
  log_field (i : ι) : OverNumberField (log i)
  triv : Matrix ι ι ℂ → V → MvPowerSeries ι Qbar
  triv_add {H H' : Matrix ι ι ℂ} : A.Ample Λ H → A.Ample Λ H' → triv (H + H') = triv H * triv H'
  triv_field (H : Matrix ι ι ℂ) (a : V) : OverNumberField (triv H a)
  triv_unit (H : Matrix ι ι ℂ) (a : V) : ∃ u : P.ringˣ, constantCoeff (triv H a) = u.1.1
  unram : Unram P A Λ
  exists_rel {H : Matrix ι ι ℂ} : A.Ample Λ H → ∀ F ∈ rat P A H Λ, ∃ f : tame Λ P.p → MvPowerSeries ι P.ring,
    ∀ a (h : Λ.mkQ a ∈ tame Λ P.p), (f ⟨_, h⟩).map P.ring.subtype = triv H a * log.pull (F a)

namespace Triv
variable (X : Triv P A Λ)

variable (H f F) in
def Rel : Prop := ∀ a (h : Λ.mkQ a ∈ tame Λ P.p), (f ⟨_, h⟩).map P.ring.subtype = X.triv H a * X.log.pull (F a)

variable (H) in
def img (S : Submodule P.ring (V → MvPowerSeries ι Qbar)) : Submodule P.ring (tame Λ P.p → MvPowerSeries ι P.ring) where
  carrier := {f | ∃ F ∈ S, X.Rel H F f}
  zero_mem' := ⟨0, by simp [Rel]⟩
  add_mem' := fun ⟨_, i, x⟩ ⟨_, j, y⟩ => ⟨_, add_mem i j, fun a h => by rw [Pi.add_apply, map_add, x a h, y a h, Pi.add_apply, map_add]; ring⟩
  smul_mem' := fun c f ⟨F, i, x⟩ => ⟨c.1 • F, S.smul_mem c i, fun a h => by rw [Pi.smul_apply, series_map_smul, x a h, Pi.smul_apply, map_smul, mul_smul_comm]; rfl⟩

variable (H) in
abbrev sys : Submodule P.ring (tame Λ P.p → MvPowerSeries ι P.ring) := X.img H (rat P A H Λ)

@[simp] theorem v_triv (H a) : P.v (constantCoeff (X.triv H a)) = 1 := let ⟨u, e⟩ := X.triv_unit H a; e ▸ P.isUnit_iff.1 u.isUnit

theorem triv_ne (H a) : X.triv H a ≠ 0 := fun z => by simpa [z] using X.v_triv H a

structure Smooth : Prop where
  coords {H : Matrix ι ι ℂ} : A.Ample Λ H → ∀ a i, ∃ f ∈ X.sys H, constantCoeff (f a) = 0 ∧ ∀ j, coeff (.single j 1) (f a) = if i = j then 1 else 0
  zero {H : Matrix ι ι ℂ} : A.Ample Λ H → ∃ c : ℕ, ∀ k > 0, ∀ a, ∀ f ∈ X.sys (k • H), (f a).map P.res ∈ deep ι _ (c * k) → ∀ b, ¬IsUnit (f b)

variable {X}

theorem Rel.unique (x : X.Rel H F f) (y : X.Rel H F g) : f = g := funext fun t => by
  obtain ⟨a, h, rfl⟩ := exists_rep t
  exact up_injective ((x a h).trans (y a h).symm)

theorem Rel.mul (x : X.Rel H F f) (y : X.Rel H' G g) (am : A.Ample Λ H) (am' : A.Ample Λ H') : X.Rel (H + H') (F * G) (f * g) := fun a h => by
  rw [Pi.mul_apply, map_mul, x a h, y a h, X.triv_add am am', Pi.mul_apply, Pi.mul_apply, map_mul]; ring

theorem Rel.const (x : X.Rel H F f) (a h) : (constantCoeff (f ⟨Λ.mkQ a, h⟩)).1 = constantCoeff (X.triv H a) * constantCoeff (F a) := by
  simpa using congr(constantCoeff $(x a h))

theorem Rel.isUnit (x : X.Rel H F f) {a h} : IsUnit (f ⟨Λ.mkQ a, h⟩) ↔ P.v (constantCoeff (F a)) = 1 := by
  rw [isUnit_iff_constantCoeff, P.isUnit_iff, x.const]; simp

theorem img_mul (am : A.Ample Λ H) (am' : A.Ample Λ H') {S S'} (l : S ≤ rat P A H Λ) (l' : S' ≤ rat P A H' Λ) : X.img (H + H') (S * S') ≤ X.img H S * X.img H' S' := by
  rintro f ⟨F, m, x⟩
  obtain ⟨g, i, y⟩ : ∃ g ∈ X.img H S * X.img H' S', X.Rel (H + H') F g := Submodule.mul_induction_on m (fun F i G j =>
    let ⟨f, x⟩ := X.exists_rel am F (l i); let ⟨g, y⟩ := X.exists_rel am' G (l' j); ⟨_, Submodule.mul_mem_mul ⟨F, i, x⟩ ⟨G, j, y⟩, Rel.mul x y am am'⟩)
    fun _ _ ⟨f, i, x⟩ ⟨g, j, y⟩ => ⟨_, add_mem i j, fun a h => by rw [Pi.add_apply, map_add, x a h, y a h, Pi.add_apply, map_add]; ring⟩
  exact y.unique x ▸ i

theorem mul_le (am : A.Ample Λ H) (am' : A.Ample Λ H') : X.sys H * X.sys H' ≤ X.sys (H + H') :=
  Submodule.mul_le.2 fun _ ⟨_, i, x⟩ _ ⟨_, j, y⟩ => ⟨_, mul_mem_rat i j, x.mul y am am'⟩

theorem le_mul (am : A.Ample Λ H) (am' : A.Ample Λ H') (l : rat P A (H + H') Λ ≤ rat P A H Λ * rat P A H' Λ) : X.sys (H + H') ≤ X.sys H * X.sys H' :=
  fun _ ⟨F, m, x⟩ => img_mul am am' le_rfl le_rfl ⟨F, l m, x⟩

variable [A.Algebraic] [B.Algebraic] [Λ.IsLattice ℚ] [L.IsLattice ℚ] (X)

theorem exists_unit (am : A.Ample Λ H) (s : Finset (tame Λ P.p)) : ∃ f ∈ X.sys H, ∀ a ∈ s, IsUnit (f a) := by
  choose a t e using exists_rep (Λ := Λ) (p := P.p)
  obtain ⟨F, m, u⟩ := X.unram.exists_unit am (s.image a) (Finset.forall_mem_image.2 fun x _ => t x)
  obtain ⟨f, x⟩ := X.exists_rel am F m
  exact ⟨f, ⟨F, m, x⟩, fun y i => by rw [e y, Rel.isUnit x]; exact u _ (Finset.mem_image_of_mem a i)⟩

theorem exists_one (am : A.Ample Λ H) (a) : ∃ f F, F ∈ rat P A H Λ ∧ X.Rel H F f ∧ IsUnit (f a) :=
  let ⟨f, ⟨F, m, x⟩, u⟩ := X.exists_unit am {a}; ⟨f, F, m, x, u a (by simp)⟩

theorem exists_basis (am : A.Ample Λ H) : ∃ (r : ℕ) (b : Basis (Fin r) P.ring (X.sys H)) (a : Fin r → tame Λ P.p),
    r = A.vol Λ H ∧ ∀ i j, constantCoeff ((b i).1 (a j)) = if i = j then 1 else 0 := by
  obtain ⟨E⟩ := X.unram.frame am
  let φ : X.sys H →ₗ[P.ring] Fin E.r → P.ring := .pi fun j => coeff 0 ∘ₗ .proj ⟨_, E.tame j⟩ ∘ₗ (X.sys H).subtype
  have val {f : X.sys H} {F} (x : X.Rel H F f) (j) : (φ f j).1 = _ := x.const _ (E.tame j)
  choose u hu using fun j => X.triv_unit H (E.a j)
  let e := LinearEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero _).2 fun f z => by
    obtain ⟨F, m, x⟩ := f.2
    have k (j) : constantCoeff (F (E.a j)) = 0 := by simpa [z, hu] using val x j
    exact Subtype.ext (x.unique (by rw [E.eq_sum m.1]; simp [k, Rel])), fun c => by
    have m := Submodule.sum_smul_mem (t := .univ) _ (fun j => (u j)⁻¹.1 * c j) fun i _ => E.mem i
    obtain ⟨f, x⟩ := X.exists_rel am _ m
    refine ⟨⟨f, _, m, x⟩, funext fun j => Subtype.ext ((val (f := ⟨f, _, m, x⟩) x j).trans (.trans ?_ (congrArg Subtype.val ((u j).mul_inv_cancel_left (c j)))))⟩
    simp [Subring.smul_def, E.dual, hu, -Units.mul_inv_cancel_left]⟩
  refine ⟨E.r, .ofEquivFun e, fun j => ⟨_, E.tame j⟩, by simp [← finrank_Θ am.1 am.even, finrank_eq_card_basis E.F], fun i j => ?_⟩
  rw [Basis.coe_ofEquivFun]
  exact (congrFun (e.apply_symm_apply _) j).trans (by simp [Pi.single_apply, eq_comm])

variable {X}

theorem Smooth.exists_retraction (S : X.Smooth) (am : A.Ample Λ H) : ∃ c : ℕ, ∀ k > 0, ∀ a,
    ∃ ρ : ({d : ι →₀ ℕ // d.degree < c * k} → P.ring) →ₗ[P.ring] X.sys (k • H), ∀ f : X.sys (k • H), ρ (fun d => coeff d.1 (f.1 a)) = f := by
  refine (S.zero am).imp fun c h k p a => ?_
  obtain ⟨r, b, x, -, dual⟩ := X.exists_basis (am.nsmul p)
  let v (d : {d : ι →₀ ℕ // d.degree < c * k}) (i) := coeff d.1 ((b i).1 a)
  have top : Submodule.span P.ring (Set.range v) = ⊤ := by
    refine top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (IsLocalRing.maximalIdeal_le_jacobson _) fun y _ => ?_)
    have mem : P.res ∘ y ∈ Submodule.span P.Res (Set.range fun d => P.res ∘ v d) := not_not.1 fun n => by
      obtain ⟨φ, n, z⟩ := Submodule.exists_le_ker_of_notMem n
      obtain ⟨γ, rfl⟩ := ((dotProductEquiv P.Res (Fin r)).surjective.comp IsLocalRing.residue_surjective.comp_left) φ
      have := h k p a _ (∑ i, γ i • b i).2 (mem_deep.2 fun d l => by simpa [dotProduct, v, -nsmul_eq_mul] using z (Submodule.subset_span ⟨⟨d, l⟩, rfl⟩))
      refine n (Finset.sum_eq_zero (s := .univ) fun i _ => mul_eq_zero_of_left ((IsLocalRing.residue_eq_zero_iff (γ i)).2 ?_) (P.res (y i)))
      simpa [isUnit_iff_constantCoeff, dual, -nsmul_eq_mul] using this (x i)
    obtain ⟨γ, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 mem
    choose δ hδ using fun d => IsLocalRing.residue_surjective (γ d)
    rw [← add_sub_cancel (∑ d ∈ γ.support, δ d • v d) y, pi_eq_sum_univ' (y - _)]
    refine Submodule.add_mem_sup (Submodule.sum_smul_mem _ _ fun d _ => Submodule.subset_span ⟨d, rfl⟩)
      (sum_mem fun i _ => Submodule.smul_mem_smul ((IsLocalRing.residue_eq_zero_iff _).1 ?_) trivial)
    simpa [Finsupp.sum, hδ, sub_eq_zero] using (congrFun e i).symm
  choose γ e using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1 (top.ge (Submodule.mem_top (x := Pi.single i 1)))
  refine ⟨b.equivFun.symm ∘ₗ .pi fun i => ∑ d ∈ (γ i).support, γ i d • .proj d, b.equivFun.symm.surjective.forall.2 fun y => congrArg b.equivFun.symm (funext fun i => ?_)⟩
  have := congrArg (y ⬝ᵥ ·) (e i)
  simp only [Finsupp.sum, dotProduct_sum, dotProduct_smul, dotProduct_single, mul_one] at this
  simpa [dotProduct, v, -nsmul_eq_mul] using this

theorem Smooth.lift (S : X.Smooth) (am : A.Ample Λ H) {a} (t : Λ.mkQ a ∈ tame Λ P.p) (y : Germ σ ι Qbar) {U} (u : P.v (constantCoeff U) = 1)
    (h : ∀ F ∈ rat P A H Λ, ∃ w : MvPowerSeries σ P.ring, w.map P.ring.subtype = U * y.pull (F a)) : ∃ ψ : Germ σ ι P.ring, X.log.comp (ψ.map P.ring.subtype) = y := by
  obtain ⟨g, G, m, x, unit⟩ := X.exists_one am ⟨_, t⟩
  choose f mf zero lin using S.coords am ⟨_, t⟩
  choose F mF rel using mf
  choose w hw using fun i => h _ (mF i)
  obtain ⟨z, hz⟩ := h G m
  obtain ⟨z', ez⟩ := (isUnit_iff_constantCoeff.2 (P.isUnit_iff.2 (by simpa [u, x.isUnit.1 unit] using congr(P.v (constantCoeff $hz)))) : IsUnit z).exists_right_inv
  obtain ⟨g', eg⟩ := unit.exists_right_inv
  let η : Germ ι ι P.ring := ⟨fun i => g' * f i ⟨_, t⟩, fun i => by rw [map_mul, zero, mul_zero]⟩
  have jac : IsUnit (jacobian η) := by
    convert ((IsUnit.of_mul_eq_one_right _ eg).map constantCoeff).map (Matrix.scalar ι)
    ext i j
    refine (congr(coeff _ $(map_mul (MvPowerSeries.map P.ring.subtype) ..)).trans (coeff_single_mul ..)).trans ?_
    simp only [constantCoeff_map, coeff_map, zero, lin]; by_cases e : i = j <;> simp [e]
  obtain ⟨χ, rfl⟩ : ∃ χ, X.log.comp χ = y := ⟨X.log.inv.comp y, by rw [← Germ.comp_assoc, Germ.comp_inv X.isUnit, Germ.id_comp]⟩
  have eq (i) : (z' * w i).map P.ring.subtype = (η.map P.ring.subtype).comp χ i := by
    have e₁ := congr(χ.pull (MvPowerSeries.map P.ring.subtype $eg))
    have e₂ := congr(MvPowerSeries.map P.ring.subtype $ez)
    simp only [η, Germ.comp_apply, Germ.map_apply, Germ.coe_mk, map_mul, map_one, x a t, rel i a t, hw, hz, Germ.comp_pull] at e₁ e₂ ⊢
    linear_combination χ.pull (X.log.pull (F i a)) * (χ.pull (g'.map P.ring.subtype) * χ.pull (X.triv H a) * e₂ - z'.map P.ring.subtype * U * e₁)
  let ξ : Germ σ ι P.ring := ⟨fun i => z' * w i, fun i => Subtype.ext (congr(constantCoeff $(eq i)).trans (Germ.const ..))⟩
  refine ⟨η.inv.comp ξ, congrArg _ ?_⟩
  rw [Germ.map_comp, show ξ.map P.ring.subtype = (η.map P.ring.subtype).comp χ from Germ.ext eq, ← Germ.comp_assoc, ← Germ.map_comp, Germ.inv_comp jac]; simp

theorem Smooth.exists_hom {Y : Triv P B L} (S : Y.Smooth) (X : Triv P A Λ) (φ : A.Hom B) (l : ∀ a ∈ Λ, φ.map a ∈ L) {ρ : tame Λ P.p → tame L P.p}
    (hρ : ∀ a h, ρ ⟨Λ.mkQ a, h⟩ = ⟨_, tame_map _ l h⟩) : ∃ ψ : Germ ι κ P.ring, Y.log.comp (ψ.map P.ring.subtype) = (Germ.ofMatrix φ.mat).comp X.log ∧
    ∀ K, B.Ample L K → ∃ u : tame Λ P.p → MvPowerSeries ι P.ring, IsUnit u ∧ (A.Ample Λ (φ.cls K) → u • pullSys ρ ψ (Y.sys K) ≤ X.sys (φ.cls K)) ∧
      ∃ G, A.Ample Λ G ∧ A.Ample Λ (φ.cls K + G) ∧ u • pullSys ρ ψ (Y.sys K) * X.sys G = X.sys (φ.cls K + G) := by
  obtain ⟨H₀, a₀⟩ := A.exists_ample Λ
  obtain ⟨ψ, log⟩ : ∃ ψ : Germ ι κ P.ring, Y.log.comp (ψ.map P.ring.subtype) = (Germ.ofMatrix φ.mat).comp X.log := by
    obtain ⟨K, ak⟩ := B.exists_ample L
    obtain ⟨H, am, big, -⟩ := X.unram.le_pull a₀ Y.unram φ l ak
    obtain ⟨G, m, u⟩ := X.unram.exists_unit am {0} (by simp)
    refine S.lift ak (a := φ.map 0) (by simp) _ (U := X.triv (φ.cls K + H) 0 * X.log.pull (G 0)) (by simp [u]) fun F i => ?_
    obtain ⟨w, e⟩ := X.exists_rel big _ (mul_mem_rat (pull_mem_rat φ l i) m)
    exact ⟨_, (e 0 (by simp)).trans (by rw [Pi.mul_apply, Hom.pull_apply, Germ.comp_pull, map_mul]; ring)⟩
  refine ⟨ψ, log, fun K ak => ?_⟩
  obtain ⟨H, am, big, le⟩ := X.unram.le_pull a₀ Y.unram φ l ak
  have pull {F f} (x : Y.Rel K F f) (a h) : (pullJets ρ ψ f ⟨Λ.mkQ a, h⟩).map P.ring.subtype =
      (ψ.map P.ring.subtype).pull (Y.triv K (φ.map a)) * X.log.pull (φ.pull F a) := by
    rw [pullJets_apply, hρ, Germ.map_pull, x, map_mul, ← Germ.comp_pull, log, Germ.comp_pull, Hom.pull_apply]
  choose f F mF rF uf using fun x => Y.exists_one ak (ρ x)
  choose g G mG rG ug using X.exists_one am
  choose w rW using fun x => X.exists_rel big _ (mul_mem_rat (pull_mem_rat φ l (mF x)) (mG x))
  choose u hu using fun x => (((uf x).map ψ.pull).mul (ug x)).dvd (a := w x x)
  have key {F' f' G' g'} (x : Y.Rel K F' f') (y : X.Rel H G' g') : X.Rel (φ.cls K + H) (φ.pull F' * G') (u * pullJets ρ ψ f' * g') := fun a h => by
    have e := congr(MvPowerSeries.map P.ring.subtype $(hu ⟨_, h⟩))
    refine mul_left_cancel₀ ((((uf ⟨_, h⟩).map ψ.pull).mul (ug ⟨_, h⟩)).map (MvPowerSeries.map P.ring.subtype)).ne_zero ?_
    rw [← pullJets_apply ρ] at e ⊢
    simp only [Pi.mul_apply, map_mul, pull x, pull (rF _), rG _ a h, y a h, rW _ a h] at e ⊢
    linear_combination -((ψ.map P.ring.subtype).pull (Y.triv K (φ.map a)) * X.log.pull (φ.pull F' a) * X.triv H a * X.log.pull (G' a)) * e
  refine ⟨u, Pi.isUnit_iff.2 fun x => isUnit_of_dvd_unit (Dvd.intro_left _ (hu x).symm) ?_, ?_, H, am, big, (Submodule.mul_le.2 ?_).antisymm ?_⟩
  · obtain ⟨a, h, rfl⟩ := exists_rep x
    rw [Rel.isUnit (rW _), Pi.mul_apply, map_mul, map_mul, (rG _).isUnit.1 (ug _), Hom.pull_apply, Germ.constantCoeff_pull, (rF _).isUnit.1 (hρ a h ▸ uf ⟨_, h⟩), mul_one]
  · rintro ac _ ⟨_, ⟨f', ⟨F', m, x⟩, rfl⟩, rfl⟩
    obtain ⟨k, y⟩ := X.exists_rel ac _ (pull_mem_rat φ l m)
    obtain rfl : u * pullJets ρ ψ f' = k := funext fun t => (ug t).mul_right_cancel (congrFun ((key x (rG t)).unique (Rel.mul y (rG t) ac am)) t)
    exact ⟨_, pull_mem_rat φ l m, y⟩
  · rintro _ ⟨_, ⟨f', ⟨F', i, x⟩, rfl⟩, rfl⟩ g' ⟨G', j, y⟩
    exact ⟨_, mul_mem_rat (pull_mem_rat φ l i) j, key x y⟩
  rintro k ⟨E, m, x⟩
  obtain ⟨g, i, y⟩ : ∃ g ∈ u • pullSys ρ ψ (Y.sys K) * X.sys H, X.Rel (φ.cls K + H) E g := by
    refine Submodule.mul_induction_on (le m) ?_ fun _ _ ⟨f, i, x⟩ ⟨g, j, y⟩ =>
      ⟨_, add_mem i j, fun a h => by rw [Pi.add_apply, map_add, x a h, y a h, Pi.add_apply, map_add]; ring⟩
    rintro _ ⟨F, i, rfl⟩ G j
    obtain ⟨f, x⟩ := Y.exists_rel ak F i
    obtain ⟨g, y⟩ := X.exists_rel am G j
    exact ⟨_, Submodule.mul_mem_mul ⟨_, ⟨f, ⟨F, i, x⟩, rfl⟩, rfl⟩ ⟨G, j, y⟩, pullLin_apply (P := P) φ F ▸ key x y⟩
  exact y.unique x ▸ i

theorem exists_addition (X : Triv P A Λ) : ∃ α β : Germ (ι ⊕ ι) ι Qbar,
    ⇑α = logOf (P := P) X.log (.proj Sum.inl) + logOf (P := P) X.log (.proj Sum.inr) ∧ ⇑β = logOf (P := P) X.log (.proj Sum.inl) - logOf (P := P) X.log (.proj Sum.inr) ∧
    ∀ H, A.Ample Λ H → ∀ F ∈ rat P A H Λ, ∀ G ∈ rat P A H Λ,
      ∃ w ∈ pullSys Prod.fst (.proj .inl) (X.sys (2 • H)) * pullSys Prod.snd (.proj .inr) (X.sys (2 • H)), ∀ a s b t,
        (w (⟨Λ.mkQ a, s⟩, ⟨Λ.mkQ b, t⟩)).map P.ring.subtype =
          (Germ.proj .inl).pull (X.triv (2 • H) a) * (Germ.proj .inr).pull (X.triv (2 • H) b) * (α.pull (F (a + b)) * β.pull (G (a - b))) := by
  let z : Germ (ι ⊕ ι) _ Qbar := .pair (X.log.comp (.proj .inl)) (X.log.comp (.proj .inr))
  refine ⟨(Germ.ofMatrix (.fromCols 1 1)).comp z, (Germ.ofMatrix (.fromCols 1 (-1))).comp z,
    funext fun i => by rw [Germ.ofMatrix_comp_apply]; simp [z, logOf, Matrix.one_apply],
    funext fun i => by rw [Germ.ofMatrix_comp_apply]; simp [z, logOf, Matrix.one_apply, sub_eq_add_neg], fun H am F i G j => ?_⟩
  obtain ⟨r, u, v, e⟩ := exists_addition_Θ am.1 am.even i.1 j.1
  have two := am.nsmul two_pos
  obtain ⟨E⟩ := X.unram.frame two
  obtain ⟨D, mem, eq⟩ : ∃ D : Fin E.r → V → MvPowerSeries ι Qbar, (∀ k, D k ∈ A.Θ Λ (2 • H)) ∧ ∀ a b,
      ∑ i, (Germ.proj (σ := ι ⊕ ι) .inl).pull ((u i).1 a) * (Germ.proj .inr).pull ((v i).1 b) = ∑ k, (Germ.proj .inl).pull ((E.F k).1 a) * (Germ.proj .inr).pull (D k b) := by
    refine ⟨fun k => ∑ i, constantCoeff ((u i).1 (E.a k)) • (v i).1, fun k => Submodule.sum_smul_mem _ _ fun i _ => (v i).2, fun a b => ?_⟩
    simp only [Finset.sum_apply, map_sum, Finset.mul_sum]
    refine .trans (Finset.sum_congr rfl fun i _ => ?_) Finset.sum_comm
    nth_rw 1 [E.eq_sum (u i).2]
    simp only [Finset.sum_apply, map_sum, Finset.sum_mul, Pi.smul_apply, map_smul, smul_mul_assoc, mul_smul_comm]
  simp only [eq] at e
  have int (k) : D k ∈ rat P A (2 • H) Λ := ⟨mem k, fun b t => by
    convert mul_mem (i.2 (E.a k + b) (add_mem (E.tame k) t)) (j.2 (E.a k - b) (sub_mem (E.tame k) t))
    simpa [E.dual, -nsmul_eq_mul] using congr(constantCoeff $(e (E.a k) b)).symm⟩
  choose f x using fun k => X.exists_rel two _ (E.mem k)
  choose g y using fun k => X.exists_rel two _ (int k)
  refine ⟨∑ k, pullJets Prod.fst (.proj Sum.inl) (f k) * pullJets Prod.snd (.proj Sum.inr) (g k),
    sum_mem fun k _ => Submodule.mul_mem_mul ⟨_, ⟨_, E.mem k, x k⟩, rfl⟩ ⟨_, ⟨_, int k, y k⟩, rfl⟩, fun a s b t => ?_⟩
  rw [Germ.comp_pull, Germ.comp_pull, ← map_mul z.pull, e, Finset.sum_apply, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul z.pull, ← Germ.comp_pull, ← Germ.comp_pull]
  simp only [z, Germ.inl_comp, Germ.inr_comp, Germ.comp_pull, Pi.mul_apply, pullJets_apply, map_mul, Germ.map_pull, x k a s, y k b t, Germ.map_proj]; ring

theorem Smooth.exists_law (S : X.Smooth) : ∃ G : Law ι P.ring, logOf X.log G.add = logOf (P := P) X.log (.proj Sum.inl) + logOf (P := P) X.log (.proj Sum.inr) ∧
    logOf X.log G.sub = logOf (P := P) X.log (.proj Sum.inl) - logOf (P := P) X.log (.proj Sum.inr) := by
  obtain ⟨α, β, hα, hβ, h⟩ := X.exists_addition
  obtain ⟨H, am⟩ := A.exists_ample Λ
  have t : Λ.mkQ 0 ∈ tame Λ P.p := by simp
  obtain ⟨G, m, u⟩ := X.unram.exists_unit am {0} (by simp)
  let U (γ : Germ (ι ⊕ ι) ι Qbar) := (Germ.proj .inl).pull (X.triv (2 • H) 0) * (Germ.proj .inr).pull (X.triv (2 • H) 0) * γ.pull (G 0)
  obtain ⟨add, rfl⟩ := S.lift am t α (U := U β) (by simp [U, u]) fun F i =>
    let ⟨w, _, e⟩ := h H am F i G m; ⟨_, (e 0 t 0 t).trans (by simp only [U, add_zero, sub_zero]; ring)⟩
  obtain ⟨sub, rfl⟩ := S.lift am t β (U := U (X.log.comp (add.map P.ring.subtype))) (by simp [U, u]) fun F i =>
    let ⟨w, _, e⟩ := h H am G m F i; ⟨_, (e 0 t 0 t).trans (by simp only [U, add_zero, sub_zero]; ring)⟩
  have a {σ} (x y : Germ σ ι P.ring) : logOf X.log (add.comp (.pair x y)) = logOf X.log x + logOf X.log y := by
    rw [logOf_comp, show logOf X.log add = _ from hα, map_add, ← logOf_comp, ← logOf_comp]; simp
  have s {σ} (x y : Germ σ ι P.ring) : logOf X.log (sub.comp (.pair x y)) = logOf X.log x - logOf X.log y := by
    rw [logOf_comp, show logOf X.log sub = _ from hβ, map_sub, ← logOf_comp, ← logOf_comp]; simp
  have e : (.proj .inl : Germ ((ι ⊕ ι) ⊕ ι) _ P.ring) = .pair ((Germ.proj .inl).comp (.proj .inl)) ((Germ.proj .inr).comp (.proj .inl)) := by
    ext1 i; cases i <;> simp
  exact ⟨⟨add, sub.comp (.pair 0 .id), logOf_injective X.isUnit (by rw [a, a, a, ← add_assoc]; nth_rw 1 [e]; rw [a]),
    logOf_injective X.isUnit (by rw [a, add_comm]; exact hα.symm), logOf_injective X.isUnit (by simp [a]), logOf_injective X.isUnit (by simp [a, s])⟩,
    hα, by simp [Law.sub, Law.sum, Germ.comp_assoc, a, s, sub_eq_add_neg]⟩

theorem Smooth.exists_model (S : X.Smooth) (Θ : Matrix ι ι ℂ → _) (h : ∀ {H}, A.Ample Λ H → Θ H = X.sys H) : ∃ Y : Model A Λ P, Y.log = X.log ∧ Y.Θ = Θ ∧ Y.triv = X.triv := by
  obtain ⟨law, add, sub⟩ := S.exists_law
  refine ⟨⟨⟨Θ, law, fun a b => ?_, fun H am => ?_, fun am => h am ▸ X.exists_basis am, fun am => h am ▸ X.exists_unit am, fun am x y n => ?_,
    fun am => h am ▸ S.coords am, fun am => (S.exists_retraction am).imp fun c e k p => h (am.nsmul p) ▸ e k p, fun {H} am => ?_, fun {H} am k p => ?_⟩,
    X.log, X.isUnit, fun i => by simpa [logOf] using congrFun add i, X.log_field, X.triv, X.triv_add, X.triv_field, X.triv_unit,
    fun am f m => ((h am).le m).imp fun _ => .imp_left And.left⟩, rfl, rfl, rfl⟩
  · rw [h a, h b, h (a.add b)]; exact mul_le a b
  · obtain ⟨c, le⟩ := X.unram.le_mul am
    refine ⟨c + 1, fun k j l => ?_⟩
    have a := ample_sum am (k := k) (j := j) (by omega)
    rw [h a, h (am j), h (a.add (am j))]; exact le_mul a (am j) (le k j l)
  · obtain ⟨a, s, rfl⟩ := exists_rep x
    obtain ⟨b, t, rfl⟩ := exists_rep y
    obtain ⟨F, m, zero, one⟩ := X.unram.separates am s t fun i => n (Subtype.ext ((Submodule.Quotient.eq Λ).2 i).symm)
    obtain ⟨f, x⟩ := X.exists_rel am F m
    exact ⟨f, (h am).ge ⟨F, m, x⟩, Subtype.ext (by rw [Rel.const x, zero]; simp), (Rel.isUnit x).2 (by simp [one])⟩
  · rw [h am, h (am.nsmul two_pos)]
    obtain ⟨α, β, hα, hβ, form⟩ := X.exists_addition
    obtain rfl := DFunLike.coe_injective (add.trans hα.symm)
    obtain rfl := DFunLike.coe_injective (sub.trans hβ.symm)
    choose g G mG rG ug using X.exists_one am
    choose w _ hw using fun x : tame Λ P.p × tame Λ P.p => form H am _ (mG (x.1 + x.2)) _ (mG (x.1 - x.2))
    have unit (x : tame Λ P.p × tame Λ P.p) := ((ug (x.1 + x.2)).map law.add.pull).mul ((ug (x.1 - x.2)).map law.sub.pull)
    choose u hu using fun x => (unit x).dvd (a := w x x)
    have plus {F f} (x : X.Rel H F f) (a s b t) : (f (⟨Λ.mkQ a, s⟩ + ⟨Λ.mkQ b, t⟩)).map P.ring.subtype = _ := x (a + b) (add_mem s t)
    have minus {F f} (x : X.Rel H F f) (a s b t) : (f (⟨Λ.mkQ a, s⟩ - ⟨Λ.mkQ b, t⟩)).map P.ring.subtype = _ := x (a - b) (sub_mem s t)
    refine ⟨u, Pi.isUnit_iff.2 fun (x, y) => isUnit_of_dvd_unit (Dvd.intro_left _ (hu (x, y)).symm) ?_, Submodule.map_le_iff_le_comap.2 (Submodule.mul_le.2 ?_)⟩
    · obtain ⟨a, s, rfl⟩ := exists_rep x
      obtain ⟨b, t, rfl⟩ := exists_rep y
      refine isUnit_iff_constantCoeff.2 (P.isUnit_iff.2 (congr(P.v (constantCoeff $(hw _ a s b t))).trans ?_))
      simp only [map_mul, Germ.constantCoeff_pull, v_triv, one_mul]
      exact (congrArg₂ (· * ·) (((rG _).isUnit (a := a + b) (h := add_mem s t)).1 (ug _)) (((rG _).isUnit (a := a - b) (h := sub_mem s t)).1 (ug _))).trans (one_mul 1)
    rintro _ ⟨f, ⟨F, i, rf⟩, rfl⟩ _ ⟨k, ⟨K, j, rk⟩, rfl⟩
    obtain ⟨z, m, hz⟩ := form H am F i K j
    refine Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (funext fun (x, y) => ?_) m)
    refine (unit (x, y)).mul_left_cancel ((mul_assoc _ (u _) (law.add.pull (f (x + y)) * law.sub.pull (k (x - y)))).symm.trans (up_injective ?_))
    obtain ⟨a, s, rfl⟩ := exists_rep x
    obtain ⟨b, t, rfl⟩ := exists_rep y
    rw [← hu]
    simp only [map_mul, hw, hz, Germ.map_pull, plus rf, minus rk, plus (rG _), minus (rG _), Germ.comp_pull]; ring
  obtain ⟨ψ, log, pull⟩ := S.exists_hom X (.scalar A k) (fun a m => scalar_map (A := A) k a ▸ nsmul_mem m k) (ρ := (k • ·))
    fun a h => Subtype.ext (by simp only [scalar_map]; rfl)
  obtain rfl : law.mul k = ψ := logOf_injective X.isUnit <| by
    refine ((AddMonoidHom.mk' (fun x : law.Pt ι => logOf X.log x.germ) fun _ _ => logOf_sum add ..).map_zsmul ..).trans (funext fun i => ?_)
    rw [logOf, log, Germ.ofMatrix_comp_apply]; simp [logOf, Matrix.one_apply, Nat.cast_smul_eq_nsmul, -nsmul_eq_mul, -zsmul_eq_mul]
  obtain ⟨u, unit, le, G, a, b, e⟩ := pull H am
  rw [scalar_cls] at le b e
  exact ⟨u, unit, by rw [h am, h (am.nsmul (pow_pos p 2))]; exact le (am.nsmul (pow_pos p 2)), G, a, by rw [h am, h a, h b, e]⟩

end Triv
end SteinbergForms.Abelian.Reduction
