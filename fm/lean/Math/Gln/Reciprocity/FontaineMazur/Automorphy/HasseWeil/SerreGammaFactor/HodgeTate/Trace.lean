import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.SerreTate

open Filter Topology Matrix

namespace FontaineMazurTheory.Automorphy.Serre.Tate

variable {G C : Type} [Group G] [TopologicalSpace G] [Field C] [MulSemiringAction G C] (χ : G →* C) {r : ℕ}

structure HasNoPeriod : Prop where
  fixed : ∀ g g' : G, g • χ g' = χ g'
  tate : ∀ (c : C) (n : ℤ), c ≠ 0 → (∀ᶠ g in 𝓝 1, χ g ^ n * g • c = c) → n = 0

def IsEigenvector (R : G → Matrix (Fin r) (Fin r) C) (n : ℤ) (x : Fin r → C) : Prop :=
  ∀ᶠ g in 𝓝 1, ∀ i, ∑ l, R g i l * g • x l = χ g ^ n * x i

def Splits (R : G → Matrix (Fin r) (Fin r) C) (a : Fin r → ℤ) : Prop :=
  ∃ X : Matrix (Fin r) (Fin r) C, X.det ≠ 0 ∧ ∀ j, IsEigenvector χ R (a j) (X j)

def HasTraceWeights (τ : G → C) (h : Multiset ℤ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℤ) (b c : ι → C), (∀ᶠ g in 𝓝 1, ∑ i, b i * (χ g ^ n i * g • c i) = τ g) ∧
    ∀ f : ℤ → C, ∑ i, b i * c i * f (n i) = (h.map f).sum

variable {χ} {τ τ' : G → C} {h h' : Multiset ℤ} {R : G → Matrix (Fin r) (Fin r) C} {a : Fin r → ℤ}

theorem HasTraceWeights.congr (w : HasTraceWeights χ τ h) (eq : ∀ᶠ g in 𝓝 1, τ g = τ' g) : HasTraceWeights χ τ' h :=
  have ⟨ι, _, n, b, c, near, one⟩ := w
  ⟨ι, _, n, b, c, EventuallyEq.trans near eq, one⟩

theorem HasTraceWeights.sum {κ : Type} [Fintype κ] {τ : κ → G → C} {h : κ → Multiset ℤ} (w : ∀ x, HasTraceWeights χ (τ x) (h x)) :
    HasTraceWeights χ (fun g => ∑ x, τ x g) (∑ x, h x) := by
  choose ι _ n b c near one using w
  refine ⟨Σ x, ι x, inferInstance, fun i => n i.1 i.2, fun i => b i.1 i.2, fun i => c i.1 i.2,
    (eventually_all.2 near).mono fun g eq => by simp only [Fintype.sum_sigma, eq], fun f => ?_⟩
  simp only [Fintype.sum_sigma, one]
  exact (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom f)) h _).symm

theorem Splits.hasTraceWeights (s : Splits χ R a) : HasTraceWeights χ (fun g => (R g).trace) (Finset.univ.val.map a) := by
  obtain ⟨X, ne, eigen⟩ := s
  refine ⟨Fin r × Fin r, inferInstance, (a ·.2), fun p => X p.2 p.1, fun p => X⁻¹ p.1 p.2, (eventually_all.2 eigen).mono fun g eq => ?_, fun f => ?_⟩
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ j, X j i * (χ g ^ a j * g • X⁻¹ i j) = ∑ j, g • X⁻¹ i j * ∑ l, R g i l * g • X j l := Finset.sum_congr rfl fun j _ => by rw [eq]; ring
      _ = ∑ l, R g i l * g • (X⁻¹ * X) i l := by
        simp only [mul_apply, Finset.smul_sum, smul_mul', Finset.mul_sum]
        exact Finset.sum_comm.trans (by simp only [mul_left_comm])
      _ = R g i i := by simp [nonsing_inv_mul X ne.isUnit, one_apply]
  · simp only [Fintype.sum_prod_type_right, ← Finset.sum_mul, ← mul_apply, mul_nonsing_inv X ne.isUnit, one_apply_eq, one_mul, Multiset.map_map]
    rfl

theorem Splits.exists_basis (s : Splits χ R a) {C' : Type} [Field C'] (f : C →+* C') (φ : G → C' → C') (act : ∀ (g : G) c, f (g • c) = φ g (f c)) :
    ∃ x : Module.Basis (Fin r) C' (Fin r → C'), ∀ᶠ g in 𝓝 1, ∀ j, (R g).map f *ᵥ (fun i => φ g (x j i)) = f (χ g) ^ a j • x j := by
  classical
  obtain ⟨X, ne, eigen⟩ := s
  refine ⟨basisOfPiSpaceOfLinearIndependent (linearIndependent_rows_of_det_ne_zero (f.map_det X ▸ (map_ne_zero f).2 ne)),
    (eventually_all.2 eigen).mono fun g eq j => funext fun i => ?_⟩
  simpa [act, mulVec, dotProduct] using congrArg f (eq j i)

theorem eq_of_sum_map [CharZero C] (eq : ∀ f : ℤ → C, (h.map f).sum = (h'.map f).sum) : h = h' := Multiset.ext' fun m => by
  have count (h : Multiset ℤ) : (h.map (Pi.single m 1 : ℤ → C)).sum = h.count m := by
    rw [Multiset.sum_map_eq_nsmul_single m fun _ ne _ => Pi.single_eq_of_ne ne _]; simp
  simpa only [count, Nat.cast_inj] using eq (Pi.single m 1)

namespace HasNoPeriod

theorem of_forall [NonarchimedeanGroup G] [CompactSpace G] (fixed : ∀ g g' : G, g • χ g' = χ g')
    (tate : ∀ (c : C) (n : ℤ), c ≠ 0 → (∀ g, χ g ^ n * g • c = c) → n = 0) : HasNoPeriod χ := ⟨fixed, fun c n ne near => by
  obtain ⟨U, sub⟩ := NonarchimedeanGroup.is_nonarchimedean _ near
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have mul (g g' : G) : χ (g * g') ^ n * (g * g') • c = χ g ^ n * g • (χ g' ^ n * g' • c) := by
    rw [map_mul, mul_zpow, smul_mul', smul_zpow₀', fixed, mul_smul, mul_assoc]
  obtain ⟨u, eq⟩ : ∃ u : G ⧸ U.toSubgroup → C, ∀ g : G, u g = χ g ^ n * g • c := ⟨fun x => χ x.out ^ n * x.out • c, fun g => by
    obtain ⟨h, eq⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
    simp only [eq, mul, show χ h ^ n * h.1 • c = c from sub h.2]⟩
  have act (g : G) (x) : u (g • x) = χ g ^ n * g • u x := QuotientGroup.induction_on x fun g' => by rw [eq, ← mul, ← eq]; rfl
  have := tate (∏ x, u x) (n * Fintype.card (G ⧸ U.toSubgroup)) (Finset.prod_ne_zero_iff.2 fun x _ => QuotientGroup.induction_on x fun g =>
    eq g ▸ mul_ne_zero (zpow_ne_zero _ (χ.toHomUnits g).ne_zero) ((smul_ne_zero_iff_ne g).2 ne)) fun g =>
    .trans (by simp [act, Finset.prod_mul_distrib, Finset.smul_prod', _root_.zpow_mul]) (Equiv.prod_comp (MulAction.toPerm g) u)
  simpa using this⟩

variable (T : HasNoPeriod χ) {ι : Type}
include T

theorem exists_relation (W : Submodule C (ι → C)) (n : ι → ℤ) (stable : ∀ᶠ g in 𝓝 1, ∀ c ∈ W, (fun i => χ g ^ n i * g • c i) ∈ W)
    {s : Finset ι} {c : ι → C} (mem : c ∈ W) (ne : c ≠ 0) (zero : ∀ i ∉ s, c i = 0) :
    ∃ c ∈ W, (∀ i ∉ s, c i = 0) ∧ ∃ j, c j = 1 ∧ (∀ i, c i ≠ 0 → n i = n j) ∧ ∀ i, ∀ᶠ g : G in 𝓝 1, g • c i = c i := by
  obtain ⟨U, near, stable⟩ := stable.exists_mem
  obtain ⟨c, mem, zero, j, one, eq⟩ := DeRham.Kummer.exists_eigen_relation W (fun g : U => MulSemiringAction.toRingHom G C g)
    (fun g i => χ g ^ n i) (fun g => stable g g.2) s c mem ne zero
  have nz g : χ g ≠ 0 := (χ.toHomUnits g).ne_zero
  replace eq i : ∀ᶠ g in 𝓝 1, χ g ^ (n i - n j) * g • c i = c i := eventually_of_mem near fun g m => by
    rw [zpow_sub₀ (nz g), div_mul_eq_mul_div, div_eq_iff (zpow_ne_zero _ (nz g)), mul_comm (c i)]
    exact eq ⟨g, m⟩ i
  have same i ne := sub_eq_zero.1 (T.tate (c i) _ ne (eq i))
  refine ⟨c, mem, zero, j, one, same, fun i => ?_⟩
  by_cases ne : c i = 0
  · simp [ne]
  · simpa [same i ne] using eq i

theorem exists_relation_of_det {X : Matrix (Fin r) (Fin r) C} (zero : X.det = 0) (eigen : ∀ j, IsEigenvector χ R (a j) (X j)) :
    ∃ c, c ᵥ* X = 0 ∧ ∃ j, c j = 1 ∧ (∀ i, c i ≠ 0 → a i = a j) ∧ ∀ i, ∀ᶠ g : G in 𝓝 1, g • c i = c i := by
  obtain ⟨c, ne, mem⟩ := exists_vecMul_eq_zero_iff.2 zero
  refine (T.exists_relation (LinearMap.ker X.vecMulLinear) a ?_ (s := .univ) mem ne (by simp)).imp fun _ h => ⟨h.1, h.2.2⟩
  refine (eventually_all.2 eigen).mono fun g eq c (mem : c ᵥ* X = 0) => LinearMap.mem_ker.2 (funext fun i => ?_)
  calc ∑ j, χ g ^ a j * g • c j * X j i = ∑ j, g • c j * ∑ l, R g i l * g • X j l := Finset.sum_congr rfl fun j _ => by rw [eq]; ring
    _ = ∑ l, R g i l * g • (c ᵥ* X) l := by
      simp only [vecMul, dotProduct, Finset.smul_sum, smul_mul', Finset.mul_sum]
      exact Finset.sum_comm.trans (by simp only [mul_left_comm])
    _ = 0 := by simp [mem]

variable [NonarchimedeanGroup G]

theorem sum_eq_zero [Fintype ι] (n : ι → ℤ) (b c : ι → C) (near : ∀ᶠ g in 𝓝 1, ∑ i, b i * (χ g ^ n i * g • c i) = 0) (f : ℤ → C) :
    ∑ i, b i * c i * f (n i) = 0 := by
  classical
  obtain ⟨U, sub⟩ := NonarchimedeanGroup.is_nonarchimedean _ near
  obtain ⟨W, iff⟩ : ∃ W : Submodule C (ι → C), ∀ b, b ∈ W ↔ ∀ g ∈ U, ∑ i, b i * (χ g ^ n i * g • c i) = 0 :=
    ⟨⨅ g ∈ U, LinearMap.ker (Fintype.linearCombination C fun i => χ g ^ n i * g • c i), by simp [Fintype.linearCombination_apply]⟩
  have stable : ∀ᶠ γ in 𝓝 1, ∀ b ∈ W, (fun i => χ γ ^ (-n i) * γ • b i) ∈ W := eventually_of_mem U.mem_nhds_one fun γ m b mem =>
    (iff _).2 fun g hg => by
      rw [← smul_zero γ, ← (iff b).1 mem _ (mul_mem (inv_mem m) hg), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul', smul_mul', smul_zpow₀', T.fixed, mul_smul, smul_inv_smul, map_mul, mul_zpow, map_inv, _root_.inv_zpow']
      ring
  suffices ∀ s : Finset ι, ∀ b ∈ W, (∀ i ∉ s, b i = 0) → ∑ i, b i * c i * f (n i) = 0 from this .univ b ((iff b).2 sub) (by simp)
  refine fun s => Finset.strongInductionOn s fun s ih b mem zero => ?_
  rcases eq_or_ne b 0 with rfl | ne
  · simp
  obtain ⟨d, mem', zero', j, one, same, -⟩ := T.exists_relation W (-n ·) stable mem ne zero
  have rest := ih (s.erase j) (Finset.erase_ssubset (by_contra fun no => one_ne_zero (one.symm.trans (zero' j no)))) (b - b j • d)
    (W.sub_mem mem (W.smul_mem _ mem')) fun i no => by
      rcases eq_or_ne i j with rfl | ne
      · simp [one]
      · replace no : i ∉ s := by simpa [ne] using no
        simp [zero i no, zero' i no]
  have first : ∑ i, d i * c i = 0 := by simpa using (iff d).1 mem' 1 (one_mem U)
  have each i : b i * c i * f (n i) = (b - b j • d) i * c i * f (n i) + b j * f (n j) * (d i * c i) := by
    by_cases ne : d i = 0
    · simp [ne]
    · simp only [neg_inj.1 (same i ne), Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [Fintype.sum_congr _ _ each, Finset.sum_add_distrib, rest, ← Finset.mul_sum, first, mul_zero, add_zero]

theorem unique [CharZero C] (w : HasTraceWeights χ τ h) (w' : HasTraceWeights χ τ h') : h = h' := by
  obtain ⟨ι, _, n, b, c, near, one⟩ := w
  obtain ⟨ι', _, n', b', c', near', one'⟩ := w'
  refine eq_of_sum_map (C := C) fun f => ?_
  simpa [one, one', add_neg_eq_zero] using
    T.sum_eq_zero (Sum.elim n n') (Sum.elim b (-b')) (Sum.elim c c') (by filter_upwards [near, near'] with g a b; simp [a, b]) f

end HasNoPeriod

end FontaineMazurTheory.Automorphy.Serre.Tate
