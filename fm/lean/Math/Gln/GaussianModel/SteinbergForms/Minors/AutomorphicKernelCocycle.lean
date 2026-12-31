import Gln.GaussianModel.SteinbergForms.Minors.Currents.UnitMultiples

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half Finset Filter Topology Function
open SteinbergForms.Lam (smul_G finite_toGc)
open scoped NNReal MatrixGroups

variable [Datum] {ι : Type} (a b : ι) {M : Mesh (ι × Fin 2) (Fin (m + 1))} {ψ : LeafGroup → ℝ}

def halves (i : Fin 2) (s : Bool) : ι × Fin 2 := (bif s then a else b, i)

def chambers (γ : Γ) (i : Fin 2) (s : Bool) : SL(m + 1, ℚ_[ℓ]) := bif s then Γ.toSL γ i else 1

def graphClass (γ : Γ) (p : Spot ι) := cup (diagonal (halves a b 0) (chambers γ 0) p) (diagonal (halves a b 1) (chambers γ 1) p)

theorem diagonal_conj (δ : ι → Γ) (γ i) :
    diagonal (halves a b i) (chambers (δ b * γ * (δ a)⁻¹) i) = diagonal (halves a b i) fun s => chambers γ i s * (mats δ (halves a b i s))⁻¹ := by
  rw [← diagonal_smul (Γ.toSL (δ b) i)⁻¹]; congr 1; funext s; cases s <;> simp [chambers, halves, mats_apply, mul_assoc]

theorem graphClass_eq_zero {γ i p} (h : ℓ ^ 16 < ratioAt (halves a b i) (chambers γ i) p) : graphClass a b γ = 0 :=
  funext₂ fun q l => by
    have e := diagonal_eq_zero h
    rw [graphClass]
    refine (Submodule.mem_bot ℝ).1 (cup_mem fun _ _ _ _ => ?_)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp [e]

abbrev Coset := Γ ⧸ deep.1.comap Γ.toSL

theorem graphClass_out (γ : Γ) : graphClass a b (γ : Coset).out = graphClass a b γ := by
  obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul (deep.1.comap Γ.toSL) γ
  have k (i) : diagonal (halves a b i) (chambers (γ * δ) i) = diagonal (halves a b i) (chambers γ i) := diagonal_congr fun p s => by
    cases s <;> simp [ends, chambers, mul_smul]; exact δ.2 i trivial _ (SteinbergForms.Hs.over_pt _).mem_region
  ext1; simp only [graphClass, e, k]

theorem exists_cosets : ∃ (t : Finset Coset) (K : Set LocalSL), IsCompact K ∧ ∀ {ι : Type} {a b : ι} {γ}, graphClass a b γ ≠ 0 → ↑γ ∈ t ∧ Γ.toSL γ ∈ K := by
  obtain ⟨K, c, h⟩ := exists_ratio_le m (ℓ ^ 16)
  replace c := isCompact_univ_pi fun _ : Fin 2 => c
  have k {ι : Type} {a b : ι} {γ} (n : graphClass a b γ ≠ 0) : Γ.toSL γ ∈ Set.univ.pi fun _ => K := fun i _ =>
    h _ _ (SteinbergForms.Hs.over_pt _).mem_region _ (SteinbergForms.Hs.over_pt _).mem_region (by
      simpa [ratioAt, ends, chambers] using mt (graphClass_eq_zero a b (i := i) (p := fun _ => .vertex 0)) n)
  have f := (finite_cosets deep.isOpen c).preimage (f := fun q : Coset => ↑(Γ.toSL q.out)) fun p _ q _ e =>
    p.out_eq' ▸ q.out_eq' ▸ QuotientGroup.eq.2 (by simpa using QuotientGroup.eq.1 e)
  exact ⟨f.toFinset, _, c, fun n => ⟨f.mem_toFinset.2 ⟨_, k ((graphClass_out ..).trans_ne n), rfl⟩, k n⟩⟩

def cosets : Finset Coset := exists_cosets.choose

def series (K : LeafGroup → LeafGroup → ℝ) (g : ι → LeafGroup) := ∑ q ∈ cosets, K (g a) (q.out⁻¹ • g b) • graphClass a b q.out

theorem series_kernel (c : HasCompactSupport ψ) (g) :
    ∀ᶠ s : Finset Γ in atTop, series a b (kernel ψ) g = ∑ γ ∈ s, ψ (shift (g a) (g b) γ) • graphClass a b γ := by
  classical
  obtain ⟨K, k, h⟩ := exists_cosets.choose_spec
  filter_upwards [eventually_ge_atTop (finite_toGc (c.image (f := (g b * · * (g a)⁻¹)) (by fun_prop)) k).toFinset] with s le
  rw [← sum_filter_of_ne (s := s) (p := (↑· ∈ cosets)) fun _ _ n => (h (right_ne_zero_of_smul n)).1, ← sum_fiberwise_eq_sum_filter]
  refine sum_congr rfl fun q _ => ?_
  have e {γ : Γ} (e : γ = q) : graphClass a b γ = graphClass a b q.out := by rw [← e, graphClass_out]
  rw [sum_congr rfl fun γ m => by rw [e (mem_filter.1 m).2], ← sum_smul]
  by_cases n : graphClass a b q.out = 0
  · simp [n]
  have f : kernel ψ (g a) (q.out⁻¹ • g b) = ∑ᶠ γ ∈ {γ : Γ | γ = q}, ψ (shift (g a) (g b) γ) := by
    refine (finsum_set_coe_eq_finsum_mem (f := fun γ => ψ (_ * γ * g a)) lattice).trans (finsum_mem_eq_of_bijOn (fun γ => Γ.toGc (q.out⁻¹ * γ))
      ⟨fun γ e => Subgroup.mem_map_of_mem Γ.toGc (QuotientGroup.eq.1 (q.out_eq'.trans e.symm)), (Γ.toGc_injective.comp (mul_right_injective _)).injOn, ?_⟩
      (by simp [shift, smul_G, mul_assoc])).symm
    rintro _ ⟨γ, m, rfl⟩; exact ⟨q.out * γ, (QuotientGroup.mk_mul_of_mem _ m).trans q.out_eq', by simp⟩
  rw [f, finsum_mem_eq_sum_of_subset]
  · exact fun γ ⟨u, v⟩ => mem_filter.2 ⟨le ((Set.Finite.mem_toFinset _).2 ⟨⟨_, subset_tsupport _ v, by simp [shift, mul_assoc]⟩, (h ((e u).trans_ne n)).2⟩), u⟩
  · exact fun _ m => (mem_filter.1 m).2

variable {a b} (ne : a ≠ b) (fits : ∀ e, M.Fits e)
include ne fits

theorem isClass_graph (γ) : IsClass M mats (2 * m) fun δ => graphClass a b (δ b * γ * (δ a)⁻¹) := by
  have k (i) := isClass_diagonal (e := halves a b i) (by simpa [halves]) (fits _) (chambers γ i)
  have h := (k 0).cup (k 1)
  unfold graphClass; simp only [diagonal_conj, two_mul]
  exact ⟨fun _ => h.poly _, fun _ => h.closed _, fun p l => glued_comp (h.glued p l) mats⟩

theorem isClass_series {f : ℕ → LeafGroup → ℝ} {K} (c : ∀ i, HasCompactSupport (f i)) (t : ∀ g g', Tendsto (fun i => kernel (f i) g g') atTop (𝓝 (K g g'))) (g) :
    IsClass M mats (2 * m) fun δ => series a b K (δ • g) := by
  have h := isClass_graph ne fits
  refine ⟨fun δ l => ?_, fun δ p => ?_, fun p l s => ?_⟩
  · simp only [series, Finset.sum_apply, ← sum_fn]; exact sum_mem fun q _ => Submodule.smul_mem _ _ (by simpa using (h q.out).poly 1 l)
  · simp only [series, Finset.sum_apply]; exact sum_mem fun q _ => Submodule.smul_mem _ _ (by simpa using (h q.out).closed 1 p)
  let L : (s → cosets → ℝ) →ₗ[ℝ] s → Forms m (ι × Fin 2) := (Fintype.linearCombination ℝ fun q : cosets => graphClass a b q.1.out p l).compLeft s
  have e (K : LeafGroup → LeafGroup → ℝ) : L (fun δ q => K ((δ.1 • g) a) (q.1.out⁻¹ • (δ.1 • g) b)) = fun δ => series a b K (δ.1 • g) p l := by
    ext; simp [L, series, Fintype.linearCombination_apply, ← sum_attach cosets]
  have cl {α β : Type} [Fintype α] [Fintype β] (V : Submodule ℝ (α → β → ℝ)) := V.closed_of_finiteDimensional
  have k := (cl ((glued (fun δ : s => mats δ.1) (p.face ∪ hull l)).toSubmodule.comap L)).mem_of_tendsto
    (tendsto_pi_nhds.2 fun δ => tendsto_pi_nhds.2 fun q => t ((δ.1 • g) a) (q.1.out⁻¹ • (δ.1 • g) b)) <| .of_forall fun i => by
      classical
      obtain ⟨u, eq⟩ := (eventually_all.2 fun δ : s => (tendsto_finset_image_atTop_atTop (j := (δ.1 b * · * (δ.1 a)⁻¹)) (i := ((δ.1 b)⁻¹ * · * δ.1 a))
        fun _ => by simp [mul_assoc]).eventually (series_kernel a b (c i) (δ.1 • g))).exists
      rw [SetLike.mem_coe, Submodule.mem_comap, e, Subalgebra.mem_toSubmodule]
      convert! sum_mem (t := u) fun γ _ => Subalgebra.smul_mem _ (glued_comp ((h γ).glued p l) (fun δ : s => δ.1)) (f i (shift (g a) (g b) γ)) using 2 with δ
      rw [eq, sum_image (by simp +contextual [Set.InjOn])]; simp [shift_smul]
  rw [SetLike.mem_coe, Submodule.mem_comap, e] at k
  exact (k univ).imp fun _ => .imp_right fun e δ m => e ⟨δ, m⟩ (mem_univ _)

end SteinbergForms.Minors
