import Gln.GaussianModel.Ramanujan.Averaging.Edge.Defs
import Gln.GaussianModel.Ramanujan.Descent.FibreMultiple
import Gln.GaussianModel.Ramanujan.Descent.Main
import Gln.GaussianModel.Ramanujan.Pairing.FlatModules.FlatExtension
import Gln.GaussianModel.Ramanujan.Variety.Dimension.GeneralPosition

noncomputable section

namespace RamanujanBound.Variety.Covering.Operators

open CategoryTheory Limits Axes Average Descent Descent.Cube Pairing
open scoped RamanujanBound.Pairing.Corner

variable {k : Type} [Field k] {P X : Variety k} [P.Projective] [X.Projective] {Γ Ω : Type} [Group Γ] {π : P.Covering Γ} [π.Smooth] [MeasurableSpace Ω]
  {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] (𝒪 : π.Operators 𝒞) {f : Map X P} {K : Type} [Field K] {C : LenCat K} {s : ℕ}

variable {𝒪} in
theorem HasClass.of_iso {N N' : X.Sheaf C} {α : 𝒪.toAlg.Action f N} {α' : 𝒪.toAlg.Action f N'} {l} (h : 𝒪.HasClass α' l) (u : N ⟶ N') [IsIso u]
    (comm : ∀ x m, u.el (α.ρ x m) = α'.ρ x (u.el m)) : 𝒪.HasClass α l := fun flat inj c e => by
  let v := Alg.Action.hom _ _ u (Alg.Action.comap_comm α α' _ comm)
  have : IsIso v := (GrMod.isIso_iff _).2 ((GrMod.isIso_iff u).1 ‹_›)
  have t := (IsExt.id_zero _ ((isFin _).ι.map_isZero (isZero_zero _))).iso₂ ((GrMod.mapCoefficientsFunctor _ e.F ⋙ (c.axes _).of e.R).mapIso (asIso v)).symm
  exact ((𝒪.colouredBaseOfFlat flat inj c).cls_ext t (h flat inj c e).1 ((𝒪.colouredBaseOfFlat flat inj c).near _)).imp_right fun k =>
    k.trans (congr($((h flat inj c e).2) + $((𝒪.colouredBaseOfFlat flat inj c).cls_additive.zero (isZero_zero _))).trans (add_zero l))

structure _root_.RamanujanBound.Average.IsRoofCube (L : Fin s → X.System (Fin 2)) (S : Finset X.G) (M : ℝ) (η : ℕ → ℝ) (ρ : ℕ → ℕ) (T : Fin s → Bool → Finset K)
    (N : Cube s ⥤ X.Sheaf C) : Prop where
  saturated (v) : X.SaturatedOn .univ (N.obj v).el
  size : ∀ d ∈ S, len ((N.obj corner).obj d) ≤ M
  disjoint (i) : Disjoint (T i true) (T i false)
  card (j : Fin s) (i : ℕ) : j < i → (T j true).card + (T j false).card ≤ ρ i
  onRoots (v i σ) : v.side i = some σ → OnRoots (L i) (∏ t ∈ T i σ, (.X - .C t)) (N.obj v)
  near (i : Fin s) (u v) (f : u ⟶ v) : Step i u v → ∀ d ∈ S, isoError ((N.map f).app d) ≤ η (ρ i)
  generic (q : (spaces k (Prod.fst : Fin s × Fin 2 → _)).Form) : q.val ≠ 0 → ∀ a b,
    MvPolynomial.aeval (fun p : Fin s × Fin 2 => (L p.1).val p.2) q.val ∈ X.deg (b - a) →
    IsIso ((N.obj corner).act a b (MvPolynomial.aeval (fun p : Fin s × Fin 2 => (L p.1).val p.2) q.val))

def _root_.RamanujanBound.Variety.Covering.NearFibre (π : P.Covering Γ) (g : Fin s → P.G) (b : P.Point → P.Mod → ℝ) (δ W : ℝ) (l : P.Point → P.Mod → 𝒞 → ℝ) : Prop :=
  ∀ (ℓ : (P.Point → P.Mod → 𝒞 → ℝ) →ₗ[ℝ] ℝ) (a a' : ℝ), (∀ S, π.IsClass S → (∀ x V c, |S x V c| ≤ b x V) →
    |ℓ S| ≤ a ∧ |∑ I : Finset (Fin s), (-1 : ℤ) ^ I.card • ℓ fun x V => S x (V.twist (∑ v ∈ I, g v))| ≤ a') → |ℓ l| ≤ δ * a + W * a'

theorem aeval_lines_mem (L : Fin s → X.System (Fin 2)) (q : (spaces k (Prod.fst : Fin s × Fin 2 → _)).Form) (n : q.val ≠ 0) :
    ∃ g ∈ AddSubmonoid.closure (.range fun i => (L i).deg), MvPolynomial.aeval (fun p : Fin s × Fin 2 => (L p.1).val p.2) q.val ∈ X.deg g := by
  obtain ⟨d : Fin s → ℤ, q : MvPolynomial _ k, h⟩ := q
  have e m (hm : m ∈ q.support) : ∑ p, m p • (L p.1).deg = ∑ i, d i • (L i).deg := by
    obtain rfl : Finsupp.weight (fun p : Fin s × Fin 2 => (Pi.single p.1 1 : Fin s → ℤ)) m = d := h (MvPolynomial.mem_support_iff.1 hm)
    simp only [Finsupp.weight_eq_sum, Finset.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]; simp [Pi.single_apply]
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 n
  refine ⟨∑ i, d i • (L i).deg, e m hm ▸ sum_mem fun p _ => nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self p.1)) _, ?_⟩
  change q.aeval _ ∈ _
  rw [q.as_sum, map_sum]
  refine sum_mem fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def, Finsupp.prod_pow, ← e m hm]
  exact Submodule.smul_mem _ _ (SetLike.prod_pow_mem_graded X.deg _ _ m fun p _ => (L p.1).mem p.2)

theorem exists_descend (p : ℕ) [Fact p.Prime] [CharP k p] [Infinite k] (flat : f.FlatOn .univ) (inj : Function.Injective f.deg)
    (L : Fin s → X.System (Fin 2)) {H : X.G} (hH : X.Polarises H) {g : Fin s → P.G} {J : Fin s → Finset (Fin s)} (hJ : ∀ v, v ∈ J v)
    (hg : ∀ v, f.deg (g v) = ∑ i ∈ J v, (L i).deg) {Z : Set X.Point} (hZ : ∀ w, f.pt w ∈ π.Z → Generic L w → w ∈ Z) :
    ∃ n ≠ (0 : ℕ), ∃ ε > 0, ∃ b, ∀ B : X.PoleBound Z (n • H), ∃ S, ∀ M, ∀ δ > 0, ∃ η W : ℕ → ℝ, (∀ i, 0 < η i) ∧
      ∀ {K : Type} [Field K] [Algebra k K] {C : LenCat K} (N : Cube s ⥤ X.Sheaf C) (α : ∀ v, 𝒪.toAlg.Action f (N.obj v)),
        (∀ {u v} (φ : u ⟶ v) x m, (N.map φ).el ((α u).ρ x m) = (α v).ρ x ((N.map φ).el m)) → ∀ ρ T, IsRoofCube L S M η ρ T N →
        (∀ {R : Type} [Ring R] (U : C ⥤ ModuleCat.{0} R) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U],
          B.Holds ε ((N.obj corner).mod U)) → ∀ l, 𝒪.HasClass (α corner) l → π.NearFibre g b δ (W (ρ s)) l := by
  obtain ⟨n, gen, n0⟩ := ((hH.ample.eventually_generated 0).and (Filter.eventually_ne_atTop 0)).exists
  obtain ⟨S, hS⟩ := gen.exists_system (d := X.dim + 1 + 1) (by omega)
  rw [zero_add] at hS
  obtain ⟨c, _, hc⟩ : ∃ c : Pairing.Coords X, NeZero c.r ∧ c.S.deg = n • H := ⟨⟨_, S, hS ▸ hH.nsmul n0⟩, inferInstanceAs (NeZero (_ + 1)), hS⟩
  let 𝒜 := 𝒪.toAlg.comap f
  let φ : Axes.Hom (c.S.axes c.polarises) (c.axes 𝒜) := ⟨.id _, algebraMap _ _, fun _ _ => 𝒜.algebraMap_mem, rfl, fun _ => rfl⟩
  let z (a : X.A) : Subring.center 𝒜.B := ⟨algebraMap _ _ a, Set.algebraMap_mem_center a⟩
  let L' i : (c.axes 𝒜).Line := ⟨(L i).deg, z ((L i).val 0), z ((L i).val 1), 𝒜.algebraMap_mem ((L i).mem 0), 𝒜.algebraMap_mem ((L i).mem 1), fun j =>
    (Ideal.radical_le_radical_iff.2 (L i).irr_le (c.polarises.mem_radical (c.S.mem j))).imp fun m h => by
      rw [← map_pow, ← Ideal.mem_comap]
      refine Ideal.span_le.2 (Set.range_subset_iff.2 (Fin.forall_fin_two.2 ?_)) h
      exact ⟨Ideal.subset_span (.inl rfl), Ideal.subset_span (.inr rfl)⟩⟩
  obtain ⟨ε, hε, D⟩ := exists_descent φ p (c.S.fits c.polarises)
    (Axes.Over.regular_of_resolved (S := c.S) (M := 𝒜.mod) ⟨.refl _, fun _ _ => .rfl, fun _ _ => (Algebra.smul_def ..).symm⟩ c.polarises (𝒪.comap f flat).resolvable)
    (Axes.Over.regular (S := c.S) (M := X.O) ⟨.refl _, fun _ _ => .rfl, fun _ _ => rfl⟩ c.polarises
      ((c.polarises.eventually_good X.O 0).mono fun n h => zero_add (n • c.S.deg) ▸ h.higher)) L'
  let t := 𝒪.colouredBaseOfFlat flat inj c
  obtain ⟨b, bound⟩ := t.exists_cls_le
  refine ⟨n, n0, ε, hε, fun x V => |b x V|, hc ▸ fun B => ?_⟩
  obtain ⟨d, D⟩ := D B.m B.pos B.C
  refine ⟨(Finset.Iic d).image (· • c.S.deg), fun M δ hδ => ?_⟩
  obtain ⟨η, W, pos, D⟩ := D M δ hδ
  refine ⟨η, W, pos, fun {K} _ _ C N α comm ρ T roofs poles l cls ℓ a a' test => ?_⟩
  let e := C.enlarge
  let N' : Cube s ⥤ GrMod 𝒜.deg C := ⟨fun v => (α v).comap.module, fun u => Alg.Action.hom _ _ (N.map u) (Alg.Action.comap_comm _ _ _ (comm u)),
    fun v => GrMod.hom_ext (GrMod.congr_app (N.map_id v) :), fun u v => GrMod.hom_ext (GrMod.congr_app (N.map_comp u v) :)⟩
  have res v : (N'.obj v).restrict φ.deg φ.ring φ.mem = N.obj v := (α v).comap.module_restrict
  have act v a b x : (N'.obj v).act a b (z x) = (N.obj v).act a b x := (α v).comap.act_algebraMap x
  obtain ⟨A, Q, ext, descends, off, inv⟩ := D e N' ρ T ⟨fun v => res v ▸ roofs.saturated v,
    fun i h => roofs.size _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 h)), roofs.disjoint, roofs.card,
    fun v i σ h a => by simp only [L', act]; exact ⟨(roofs.onRoots v i σ h a).1, (roofs.onRoots v i σ h a).2⟩,
    fun i u v f st j h => roofs.near i u v f st _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 h))⟩
  obtain ⟨near, zero⟩ := 𝒪.cls_of_off flat inj c (Q := Q) fun w hw => by
    by_cases h : Generic L w
    · obtain ⟨i, ne⟩ := B.avoids w (hZ w hw h)
      exact ⟨⟨_, _, B.mem i⟩, z _, rfl, .inl ⟨ne, off _ (B.mem i) B.D (res corner ▸ poles e.F i) _ rfl⟩⟩
    · simp only [Generic, not_forall] at h
      obtain ⟨q, mem, ne⟩ := h
      obtain ⟨g, cl, deg⟩ := aeval_lines_mem L q ne
      exact ⟨⟨g, _, deg⟩, z _, rfl, .inr ⟨mem, inv g cl _ fun a b h => act corner a b _ ▸ roofs.generic q ne a b (by rwa [← h, add_sub_cancel_right])⟩⟩
  obtain rfl : t.cls A.obj = l := by rw [← (cls flat inj c e).2, (t.cls_ext ext (t.near A) near).2, zero, add_zero]
  have add : TriAdditive fun E : (c.axes 𝒜).Mod e.R => ℓ (t.cls E.obj) := t.cls_additive.map ℓ.toAddMonoidHom
  have scaled (E : (c.axes 𝒜).Mod e.R) : ∃ S, t.cls E.obj = ‖E‖ • S ∧ π.IsClass S ∧ ∀ x V c, |S x V c| ≤ |b x V| := by
    refine ⟨‖E‖⁻¹ • t.cls E.obj, ?_, (t.isClass (t.near E)).smul _, fun x V c => ?_⟩
    · obtain h | h := eq_or_ne ‖E‖ 0
      · ext x V c; simpa [h] using bound _ E x V c
      · rw [smul_inv_smul₀ h]
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_nonneg (FinPart.norm_nonneg E)]
      exact inv_mul_le_of_le_mul₀ (FinPart.norm_nonneg E) (abs_nonneg _)
        ((bound _ E x V c).trans (mul_comm _ ‖E‖ ▸ mul_le_mul_of_nonneg_right (le_abs_self _) (FinPart.norm_nonneg E)))
  choose S eq hS using scaled
  replace test E := test _ (hS E).1 (hS E).2
  refine descends add ((abs_nonneg _).trans (test A).1) ((abs_nonneg _).trans (test A).2) (fun E => ?_) fun E => (abs_fibre_le L' hJ add E).trans ?_
  · rw [eq, map_smul, norm_smul_of_nonneg (FinPart.norm_nonneg E), mul_comm]; exact mul_le_mul_of_nonneg_right (test E).1 (FinPart.norm_nonneg E)
  · have tw d : t.cls ((FinPart.map ((c.axes 𝒜).twist e.R (f.deg d))).obj E).obj = ‖E‖ • fun x (V : P.Mod) => S E x (V.twist d) :=
      funext₂ fun x V => (t.cls_twist E d x V).trans (congrFun₂ (eq E) ..)
    simp only [L', ← hg, ← map_sum f.deg, tw, map_smul, smul_comm _ ‖E‖, ← Finset.smul_sum]
    rw [smul_eq_mul, abs_mul, abs_of_nonneg (FinPart.norm_nonneg E), mul_comm]; exact mul_le_mul_of_nonneg_right (test E).2 (FinPart.norm_nonneg E)

end RamanujanBound.Variety.Covering.Operators
