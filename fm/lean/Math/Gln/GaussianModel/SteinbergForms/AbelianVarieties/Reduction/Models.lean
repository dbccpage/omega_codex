import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.CoordinateExistence

noncomputable section

namespace SteinbergForms.Abelian
open MvPowerSeries Module Torus Filter Reduction
open scoped Classical

variable {P : QPlace} {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {H : Matrix ι ι ℂ} {Λ : Submodule ℤ V} [Λ.IsLattice ℚ]
  {F : V → MvPowerSeries ι Qbar}

open NumberField in
theorem Reduction.exists_free {M : Type} [Field M] [NumberField M] [Module M V] [Module (𝓞 M) V] [IsScalarTower (𝓞 M) M V] {p : ℕ}
    (pr : p.Prime) (h : ∀ x : 𝓞 M, ∀ a ∈ Λ, Λ.mkQ (x • a) ∈ tame Λ p) :
    ∃ (n : ℕ) (b : Basis (Fin n) M V), LeAt p Λ ((Submodule.span (𝓞 M) (Set.range b)).restrictScalars ℤ) ∧
      LeAt p ((Submodule.span (𝓞 M) (Set.range b)).restrictScalars ℤ) Λ := by
  let I := Ideal.span {(p : ℤ)}
  have : I.IsPrime := (Ideal.span_singleton_prime (by simp [pr.ne_zero])).2 (Nat.prime_iff_prime_int.1 pr)
  let S := Algebra.algebraMapSubmonoid (𝓞 M) I.primeCompl
  have le : S ≤ nonZeroDivisors _ := algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul _ I.primeCompl_le_nonZeroDivisors
  let R := Localization.subalgebra M S le
  have : IsDedekindDomain R := IsLocalization.isDedekindDomain _ le R
  have : IsPrincipalIdealRing R := IsDedekindDomain.isPrincipalIdealRing_localization_over_prime (𝓞 M) I (by simp [I, pr.ne_zero])
  have mem {s : Set V} {a} (m : a ∈ Submodule.span R s) : ∃ k : ℕ, k.Coprime p ∧ k • a ∈ Submodule.span (𝓞 M) s := by
    obtain ⟨⟨_, k, n, rfl⟩, i⟩ := multiple_mem_span_of_mem_localization_span S R s a m
    refine ⟨k.natAbs, (pr.coprime_iff_not_dvd.2 fun d => n (Ideal.mem_span_singleton.2 (Int.natCast_dvd.2 d))).symm, ?_⟩
    rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul, ← algebraMap_smul (𝓞 M) k]; exact zsmul_mem i _
  let N := Submodule.span R (Λ : Set V)
  have : N.IsLattice M := ⟨let ⟨s, e⟩ := ‹Λ.IsLattice ℚ›.fg; ⟨s, by simp [N, ← e]⟩, Submodule.eq_top_iff'.2 fun a => let ⟨k, z, m⟩ := exists_nsmul Λ a
    (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 z.ne' : (k : M) ≠ 0)).1 (Submodule.subset_span (Submodule.subset_span (by rwa [Nat.cast_smul_eq_nsmul])))⟩
  let b := finBasis R N
  refine ⟨_, b.extendOfIsLattice M, fun a m => tame_iff.2 (mem ?_), fun a m => ?_⟩
  · rw [show a = _ from congrArg Subtype.val (b.sum_repr ⟨a, Submodule.subset_span m⟩).symm, Submodule.coe_sum]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp⟩)
  obtain ⟨k, c, i⟩ := mem (Submodule.span_le (p := N.restrictScalars (𝓞 M)).2 (Set.range_subset_iff.2 fun i => by simp) m)
  obtain ⟨n, x, y, e⟩ := Submodule.mem_span_set'.1 i
  obtain ⟨l, d, j⟩ := tame_iff.1 (show Λ.mkQ (k • a) ∈ tame Λ p by rw [← e, map_sum]; exact sum_mem fun i _ => h _ _ (y i).2)
  exact tame_iff.2 ⟨_, d.mul_left c, by rwa [mul_smul]⟩

theorem Reduction.Triv.basis_of (X : Triv P A Λ) (am : A.Ample Λ H) {ρ : Type} [Fintype ρ] (b : Basis ρ Qbar (A.Θ Λ H)) (mem : ∀ i, (b i).1 ∈ rat P A H Λ)
    (int : ∀ F : A.Θ Λ H, F.1 ∈ rat P A H Λ → ∀ i, b.repr F i ∈ P.ring) : ∃ f : Basis ρ P.ring (X.sys H), ∀ i, X.Rel H (b i) (f i) := by
  choose f r using fun i => X.exists_rel am _ (mem i)
  have sum (c : ρ → P.ring) : X.Rel H (∑ i, (c i).1 • b i).1 (∑ i, c i • f i) := fun a t => by
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, map_sum, series_map_smul, r _ a t, map_smul, Finset.mul_sum, mul_smul_comm]; rfl
  refine ⟨.mk (v := fun i => ⟨f i, _, mem i, r i⟩) (Fintype.linearIndependent_iff.2 fun c e i => Subtype.ext ?_) fun ⟨g, F, m, x⟩ _ => ?_, by simpa using! r⟩
  · refine Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => (c i).1) (Subtype.ext (eq_of_tame P (Subtype.prop _) (zero_mem _) fun a t => ?_)) i
    have := (sum c).const a t
    rw [show ∑ i, c i • f i = 0 by simpa using congrArg Subtype.val e] at this
    exact (mul_eq_zero.1 this.symm).resolve_left fun z => by simpa [z] using X.v_triv H a
  have := sum fun i => ⟨_, int ⟨F, m.1⟩ m i⟩
  rw [b.sum_repr] at this
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => ⟨_, int ⟨F, m.1⟩ m i⟩, Subtype.ext (by simpa using this.unique x)⟩

omit [Λ.IsLattice ℚ] in
theorem Reduction.Triv.jacobian_rel (X : Triv P A Λ) {a} (t : Λ.mkQ a ∈ tame Λ P.p) {F f : ι → _} (r : ∀ i, X.Rel H (F i) (f i)) (z : ∀ i, constantCoeff (F i a) = 0) :
    ∃ u : P.ringˣ, (jacobian (f · ⟨_, t⟩)).map P.ring.subtype = jacobian (F · a) * u.1.1 • jacobian X.log := (X.triv_unit H a).imp fun u e => by
  rw [Matrix.mul_smul, show jacobian (F · a) = jacobian (⟨(F · a), z⟩ : Germ ι ι Qbar) from rfl, ← Germ.jacobian_comp]
  ext i j
  exact congr(coeff _ $(r i a t)).trans (by simp [coeff_single_mul, z, e, Germ.jacobian_apply, -Germ.jacobian_comp])

omit [Λ.IsLattice ℚ] in
theorem Reduction.Triv.Smooth.exists_jacobian {X : Triv P A Λ} (S : X.Smooth) (am : A.Ample Λ H) {a} (t : Λ.mkQ a ∈ tame Λ P.p) : ∃ F : ι → _,
    (∀ i, F i ∈ rat P A H Λ) ∧ (∀ i, constantCoeff (F i a) = 0) ∧ ∃ u : P.ringˣ, jacobian (F · a) * u.1.1 • jacobian X.log = 1 := by
  choose f m zero lin using S.coords am ⟨_, t⟩
  choose F m r using m
  have z (i) : constantCoeff (F i a) = 0 := (mul_eq_zero.1 (((r i).const a t).symm.trans (congrArg _ (zero i)))).resolve_left fun z => by simpa [z] using X.v_triv H a
  exact ⟨F, m, z, (X.jacobian_rel t r z).imp fun u e => by rw [← e, show jacobian (f · ⟨_, t⟩) = 1 from funext₂ lin]; simp⟩

omit [Λ.IsLattice ℚ] in
theorem Model.logOf_add (X : Model A Λ P) : logOf X.log X.law.add = logOf (P := P) X.log (.proj Sum.inl) + logOf (P := P) X.log (.proj Sum.inr) :=
  funext fun i => by simpa [logOf] using X.log_add i

variable [A.Algebraic]

namespace Model
variable (X : Model A Λ P)

omit [Λ.IsLattice ℚ] [A.Algebraic] in
theorem mem_rat {f} (m : F ∈ A.Θ Λ H) (r : X.Rel H f F) : F ∈ rat P A H Λ := ⟨m, fun a t => by
  obtain ⟨u, e⟩ := X.triv_unit H a
  have k : (constantCoeff (f ⟨_, t⟩)).1 = u.1.1 * constantCoeff (F a) := by simpa [e] using congr(constantCoeff $(r a t))
  have := (u⁻¹.1 * constantCoeff (f ⟨_, t⟩)).2
  rwa [Subring.coe_mul, k, ← mul_assoc, ← Subring.coe_mul, u.inv_mul, Subring.coe_one, one_mul] at this⟩

theorem exists_dual_bases (am : A.Ample Λ H) : ∃ (r : ℕ) (f : Basis (Fin r) P.ring (X.Θ H)) (b : Basis (Fin r) Qbar (A.Θ Λ H)), (∀ i, X.Rel H (f i) (b i)) ∧
    ∀ i, ∃ a, Λ.mkQ a ∈ tame Λ P.p ∧ ∃ u : P.ringˣ, ∀ F, b.repr F i = u.1.1 * constantCoeff (F.1 a) := by
  obtain ⟨r, f, x, vol, dual⟩ := X.exists_basis am
  choose a t e using fun i => exists_rep (x i)
  choose F m rel using fun i => X.exists_generic am _ (f i).2
  choose u hu using fun i => X.triv_unit H (a i)
  have := finite_Θ am.1 am.even
  obtain ⟨b, eq, repr⟩ := basis_of_dual (.pi fun j => (u j).1.1 • coeff 0 ∘ₗ .proj (a j) ∘ₗ (A.Θ Λ H).subtype) (b := fun i => ⟨F i, m i⟩) (fun i => funext fun j => by
    have := congr(constantCoeff $(rel i _ (t j)))
    rw [← e, constantCoeff_map, dual] at this
    simpa [hu, Pi.single_apply, eq_comm] using this) (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_fin_fun, ← Nat.cast_inj (R := ℝ), finrank_Θ am.1 am.even, vol])).2
  exact ⟨r, f, b, eq ▸ rel, fun i => ⟨_, t i, u i, fun F => repr F i⟩⟩

theorem rel_of_rat (am : A.Ample Λ H) (m : F ∈ rat P A H Λ) : ∃ f ∈ X.Θ H, X.Rel H f F := by
  obtain ⟨r, f, b, rel, repr⟩ := X.exists_dual_bases am
  have int (i) : b.repr ⟨F, m.1⟩ i ∈ P.ring := let ⟨a, t, u, e⟩ := repr i; e _ ▸ mul_mem u.1.2 (m.2 a t)
  refine ⟨_, Submodule.sum_smul_mem (t := .univ) _ (fun i => ⟨_, int i⟩) fun i _ => (f i).2, fun a t => ?_⟩
  conv_rhs => rw [show F = _ from congrArg Subtype.val (b.sum_repr ⟨F, m.1⟩).symm]
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, map_sum, series_map_smul, rel _ a t, map_smul, Finset.mul_sum, mul_smul_comm]; rfl

def toTriv : Triv P A Λ where
  __ := X
  isUnit := X.isUnit_jacobian
  exists_rel am F m := (X.rel_of_rat am m).imp fun _ => And.right
  unram σ s H am F m := by
    obtain ⟨r, f, b, rel, -⟩ := X.exists_dual_bases am
    obtain ⟨γ, rfl⟩ : ∃ γ : _ → Qbar, F = ∑ l, γ l • (b l).1 := ⟨b.repr ⟨F, m⟩, by simpa [-Basis.sum_repr] using (congrArg Subtype.val (b.sum_repr ⟨F, m⟩)).symm⟩
    exact ⟨_, Submodule.sum_smul_mem (t := .univ) _ (σ ∘ γ) fun i _ => (b i).2, fun a t => by
      simp [fun i => (P.mem_ring.1 ((X.mem_rat (b i).2 (rel i)).2 a t)).2 σ s]⟩

theorem Θ_eq_sys (am : A.Ample Λ H) : X.Θ H = X.toTriv.sys H := le_antisymm (fun f m => let ⟨F, i, r⟩ := X.exists_generic am f m; ⟨F, X.mem_rat i r, r⟩)
  fun _ ⟨_, m, r⟩ => let ⟨_, i, s⟩ := X.rel_of_rat am m; r.unique s ▸ i

theorem smooth_toTriv : X.toTriv.Smooth := by
  refine ⟨fun am => X.Θ_eq_sys am ▸ X.exists_coords am, fun {H} am => (X.exists_retraction am).imp fun c h k p a f m dp b => ?_⟩
  obtain ⟨ρ, e⟩ := h k p a
  have : Fintype {d : ι →₀ ℕ // d.degree < c * k} := (Finsupp.finite_of_degree_lt _).fintype
  rw [← show _ = f from congrArg Subtype.val (e ⟨f, (X.Θ_eq_sys (am.nsmul p)).ge m⟩), ρ.pi_apply_eq_sum_univ, isUnit_iff_constantCoeff,
    Submodule.coe_sum, Finset.sum_apply, map_sum]
  exact (IsLocalRing.maximalIdeal _).sum_mem fun d _ => Ideal.mul_mem_right _ _ ((IsLocalRing.residue_eq_zero_iff _).1 (mem_deep.1 dp d d.2))

end Model

namespace Reduction

theorem isIntegral_values (am : A.Ample Λ H) (m : F ∈ A.Θ Λ H) : ∃ N : ℕ, 0 < N ∧ ∀ a, IsIntegral ℤ (N * constantCoeff (F a)) := by
  have := finite_Θ am.1 am.even
  refine ((exists_bounds am (finBasis Qbar _)).1 m).imp fun N => .imp_right fun h a => (isIntegral_algHom_iff toC.toIntAlgHom toC.injective).1 (not_not.1 fun n => ?_)
  have : IsIntegrallyClosedIn (integralClosure ℤ ℂ).toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn (integralClosure ℤ ℂ) ℂ)
  obtain ⟨O, -, k⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure ℤ ℂ).toSubring) n
  exact k (O.mem_of_valuation_le_one _ (by simpa using h O a))

theorem eventually_tame (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] (a) : ∀ᶠ P : QPlace in comap QPlace.p atTop, Λ.mkQ a ∈ tame Λ P.p :=
  let ⟨n, z, m⟩ := exists_nsmul Λ a
  (tendsto_comap.eventually_gt_atTop n).mono fun P l => tame_iff.2 ⟨n, (Nat.coprime_of_lt_prime z.ne' l P.prime).symm, m⟩

theorem eventually_rat (am : A.Ample Λ H) (m : F ∈ A.Θ Λ H) : ∀ᶠ P in comap QPlace.p atTop, Unram P A Λ → F ∈ rat P A H Λ := by
  obtain ⟨r, b, -, a, -, dual⟩ := exists_basis_Θ am.1 am.even
  obtain ⟨N, z, int⟩ := isIntegral_values am m
  have repr (G j) : b.repr G j = constantCoeff (G.1 (a j)) := by simpa [dual, -Basis.sum_repr] using congrArg (fun G => constantCoeff (G.1 (a j))) (b.sum_repr G)
  filter_upwards [QPlace.eventually_eq (x := N) (by simp [z.ne']), eventually_all.2 fun i => eventually_tame Λ (a i),
    eventually_all.2 fun i => QPlace.eventually_mem (constantCoeff (F (a i)))] with P one tm mem U
  refine ⟨m, fun x t => P.mem_ring.2 ⟨by simpa [one] using P.v_le_of_isIntegral (int x), fun σ s => ?_⟩⟩
  obtain ⟨G, i, e⟩ := U σ s H am F m
  rw [← e x t, show G = F from congrArg Subtype.val (b.ext_elem (x := ⟨G, i⟩) (y := ⟨F, m⟩) fun j => by rw [repr, repr, e _ (tm j), (P.mem_ring.1 (mem j)).2 σ s])]

theorem eventually_dual (am : A.Ample Λ H) (φ : Dual Qbar (A.Θ Λ H)) : ∀ᶠ P in comap QPlace.p atTop, ∀ F : A.Θ Λ H, F.1 ∈ rat P A H Λ → φ F ∈ P.ring := by
  obtain ⟨r, b, -, a, -, dual⟩ := exists_basis_Θ am.1 am.even
  have repr (G j) : b.repr G j = constantCoeff (G.1 (a j)) := by simpa [dual, -Basis.sum_repr] using congrArg (fun G => constantCoeff (G.1 (a j))) (b.sum_repr G)
  filter_upwards [eventually_all.2 fun i => eventually_tame Λ (a i), eventually_all.2 fun i => QPlace.eventually_mem (φ (b i))] with P tm mem F m
  rw [← b.sum_repr F, map_sum]
  exact sum_mem fun i _ => by rw [map_smul, repr]; exact mul_mem (m.2 _ (tm i)) (mem i)

variable (A Λ) in
theorem eventually_triv : ∀ᶠ P in comap QPlace.p atTop, ∃ X : Triv P A Λ, X.Smooth :=
  let ⟨K, h⟩ := exists_fixed A Λ
  (K.eventually_all.2 fun x _ => QPlace.eventually_mem x).mono fun P m => (h P fun σ s x i => (P.mem_ring.1 (m x i)).2 σ s).exists_triv

instance : (comap QPlace.p atTop).NeBot := (atTop_basis.comap _).neBot_iff.2 fun {n} _ => by
  obtain ⟨p, l, pr⟩ := n.exists_infinite_primes
  have := Fact.mk pr
  exact ⟨.ofEmb (IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := PadicAlgCl p)).toRingHom p
    (by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one) ∅, l⟩

end Reduction
end SteinbergForms.Abelian
