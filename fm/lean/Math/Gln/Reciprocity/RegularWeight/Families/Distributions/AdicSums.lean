import Gln.Reciprocity.RegularWeight.Families.DistributionModules.KernelDefs
section

namespace PhiModuleTheory.D.NullFamilyProducts
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries

section
variable {B : Type} [CommRing B] (I : Ideal B)

theorem null_mul_right {L : Type} {f : L → B} (hf : IsNull I f) (c : L → B) :
    IsNull I (fun l => f l * c l) :=
  hf.mono fun _ _ h => Ideal.mul_mem_right _ _ h

theorem IsLimSum.null {L : Type} {g : L → B} {s : B} (h : IsLimSum I g s) : IsNull I g := fun k => by
  obtain ⟨S, hS, -⟩ := h k
  exact S.finite_toSet.subset fun j hj => by
    by_contra hn
    exact hj (hS j hn)

theorem prod_null {L K : Type} {f : L → B} {g : L → K → B} (hf : IsNull I f) (hg : ∀ l, IsNull I (g l)) :
    IsNull I (fun p : L × K => f p.1 * g p.1 p.2) := by
  intro k
  refine ((hf k).prod ((hf k).biUnion fun l _ => hg l k)).subset ?_
  rintro ⟨l, m⟩ h
  simp only [Set.mem_ofPred_eq] at h
  have h1 : f l ∉ I ^ k := fun h1 => h (Ideal.mul_mem_right _ _ h1)
  have h2 : g l m ∉ I ^ k := fun h2 => h (Ideal.mul_mem_left _ _ h2)
  exact ⟨h1, Set.mem_biUnion h1 h2⟩

theorem row_null {L K : Type} {a : L × K → B} (ha : IsNull I a) (l : L) : IsNull I (fun m => a (l, m)) :=
  fun k => ((ha k).preimage (fun x _ y _ h => by simpa using h)).subset fun _ hm => hm

theorem isLimSum_rows [IsAdicComplete I B] {L K : Type} {a : L × K → B} (ha : IsNull I a) :
    IsLimSum I (fun l => adicSum₂ I (fun m => a (l, m))) (adicSum₂ I a) := by
  classical
  intro k
  obtain ⟨S, hS, -⟩ := (isLimSum_nsum ha) k
  have hout : ∀ p ∉ S.image Prod.fst ×ˢ S.image Prod.snd, a p ∈ I ^ k := fun p hp =>
    hS p fun h => hp (Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ h, Finset.mem_image_of_mem _ h⟩)
  refine ⟨S.image Prod.fst, fun l hl => nsum_mem_pow (row_null I ha l) fun m =>
    hS _ fun h => hl (Finset.mem_image_of_mem Prod.fst h), ?_⟩
  have h1 : ∀ l ∈ S.image Prod.fst,
      adicSum₂ I (fun m => a (l, m)) - ∑ m ∈ S.image Prod.snd, a (l, m) ∈ I ^ k := fun l hl => by
    have := (isLimSum_nsum (row_null I ha l)).sub_mem (k := k) (S := S.image Prod.snd)
      (fun m hm => hout _ fun h => hm (Finset.mem_product.1 h).2)
    rw [← neg_sub]
    exact (I ^ k).neg_mem this
  have h2 := (isLimSum_nsum ha).sub_mem hout
  rw [Finset.sum_product] at h2
  have h3 := (I ^ k).add_mem (Submodule.sum_mem _ h1) h2
  convert h3 using 1
  rw [Finset.sum_sub_distrib]
  ring

theorem isLimSum_equiv {L K : Type} (e : L ≃ K) {g : K → B} {s : B} (h : IsLimSum I g s) :
    IsLimSum I (fun l => g (e l)) s := by
  classical
  intro k
  obtain ⟨S, hS, hSL⟩ := h k
  refine ⟨S.map e.symm.toEmbedding, fun l hl => hS _ fun h' => hl ?_, ?_⟩
  · exact Finset.mem_map.2 ⟨e l, h', by simp⟩
  · rw [Finset.sum_map]
    simpa using hSL

theorem nsum_nsum_rows_eq [IsAdicComplete I B] {L K : Type} {a : L × K → B} (ha : IsNull I a) :
    adicSum₂ I (fun l => adicSum₂ I (fun m => a (l, m))) = adicSum₂ I a :=
  nsum_eq_of_isNull_of_isLimSum (IsLimSum.null I (isLimSum_rows I ha)) (isLimSum_rows I ha)

theorem nsum_nsum_cols_eq [IsAdicComplete I B] {L K : Type} {a : L × K → B} (ha : IsNull I a) :
    adicSum₂ I (fun m => adicSum₂ I (fun l => a (l, m))) = adicSum₂ I a := by
  have hs : IsLimSum I (fun q : K × L => a (q.2, q.1)) (adicSum₂ I a) :=
    isLimSum_equiv I (Equiv.prodComm K L) (isLimSum_nsum ha)
  have hn := IsLimSum.null I hs
  rw [nsum_nsum_rows_eq I hn]
  exact nsum_eq_of_isNull_of_isLimSum hn hs

theorem nullSum_mem_of_pow_le [IsAdicComplete I B] {L : Type} {g : L → B} (hg : IsNull I g) {Q : Ideal B} {i : ℕ}
    (hQ : I ^ i ≤ Q) (h : ∀ l, g l ∈ Q) : adicSum₂ I g ∈ Q := by
  obtain ⟨S, -, hSL⟩ := (isLimSum_nsum hg) i
  have := Q.sub_mem (Submodule.sum_mem Q (t := S) fun l _ => h l) (hQ hSL)
  simpa using this

end

section
variable {B B' : Type} [CommRing B] [CommRing B'] (φ : B →+* B') (c : B)

theorem map_pow_mem {x : B} {k : ℕ} (h : x ∈ Ideal.span {c} ^ k) : φ x ∈ Ideal.span {φ c} ^ k := by
  have := Ideal.mem_map_of_mem φ h
  rwa [Ideal.map_pow, Ideal.map_span, Set.image_singleton] at this

theorem IsLimSum.map {L : Type} {g : L → B} {s : B} (h : IsLimSum (Ideal.span {c}) g s) :
    IsLimSum (Ideal.span {φ c}) (fun l => φ (g l)) (φ s) := fun k => by
  obtain ⟨S, hS, hSL⟩ := h k
  refine ⟨S, fun l hl => map_pow_mem φ c (hS l hl), ?_⟩
  have := map_pow_mem φ c hSL
  rwa [map_sub, map_sum] at this

theorem IsNull.map {L : Type} {g : L → B} (h : IsNull (Ideal.span {c}) g) :
    IsNull (Ideal.span {φ c}) (fun l => φ (g l)) := fun k =>
  (h k).subset fun _ hl h' => hl (map_pow_mem φ c h')

end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] {J : Type} {deg : J → ℕ} {K : Δ → J → J → B}

theorem pow_mem_of_span {b : B} {n : ℕ} (h : b ∈ Ideal.span {algebraMap A B ϖ ^ n}) :
    b ∈ Ideal.span {algebraMap A B ϖ} ^ n := by
  rwa [Ideal.span_singleton_pow]

theorem ker_row_null (hK : Ker A Δ ϖ 𝔪 B J deg K) (δ : Δ) (j : J) :
    IsNull (Ideal.span {algebraMap A B ϖ}) (K δ j) := fun k =>
  (hK.lev (k + deg j)).subset fun l hl => by
    simp only [Set.mem_ofPred_eq] at hl ⊢
    by_contra hn
    exact hl (Ideal.pow_le_pow_right (by omega) (pow_mem_of_span (hK.wt δ j l)))

end

end PhiModuleTheory.D.NullFamilyProducts
end
section

noncomputable section
namespace PhiModuleTheory.D.AdicSumStrictExactness
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.NullFamilyProducts

section
variable {A : Type} [CommRing A] {B B' : Type} [CommRing B] [Algebra A B] [CommRing B'] [Algebra A B']
  (φ : B →ₐ[A] B')

theorem map_fil (ϖ : A) (𝔪 : Ideal A) (n i : ℕ) :
    Ideal.map (φ : B →+* B') (Ideal.span {algebraMap A B ϖ ^ n} ⊔ (𝔪 ^ i).map (algebraMap A B)) =
      Ideal.span {algebraMap A B' ϖ ^ n} ⊔ (𝔪 ^ i).map (algebraMap A B') := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.map_map, AlgHom.comp_algebraMap]
  simp

theorem map_nsum_span (ϖ : A) [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]
    [IsAdicComplete (Ideal.span {algebraMap A B' ϖ}) B'] {L : Type} {g : L → B}
    (hg : IsNull (Ideal.span {algebraMap A B ϖ}) g) :
    φ (adicSum₂ (Ideal.span {algebraMap A B ϖ}) g) = adicSum₂ (Ideal.span {algebraMap A B' ϖ}) (fun l => φ (g l)) := by
  have h1 := IsLimSum.map (φ : B →+* B') _ (isLimSum_nsum hg)
  have h2 := IsNull.map (φ : B →+* B') _ hg
  simp only [AlgHom.coe_toRingHom, AlgHom.commutes] at h1 h2
  exact (nsum_eq_of_isNull_of_isLimSum h2 h1).symm

theorem fil_le_pow (ϖ : A) (𝔪 : Ideal A) (hϖ : ϖ ∈ 𝔪) {n m r : ℕ} (hn : r ≤ n) (hm : r ≤ m) :
    Ideal.span {algebraMap A B ϖ ^ n} ⊔ (𝔪 ^ m).map (algebraMap A B) ≤ (𝔪.map (algebraMap A B)) ^ r := by
  refine sup_le ?_ ?_
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hϖ) n)
  · rw [Ideal.map_pow]
    exact Ideal.pow_le_pow_right hm

theorem fil_top (ϖ : A) (𝔪 : Ideal A) {i d : ℕ} (h : i ≤ d) (b : B) :
    b ∈ Ideal.span {algebraMap A B ϖ ^ (i - d)} ⊔ (𝔪 ^ i).map (algebraMap A B) := by
  rw [Nat.sub_eq_zero_of_le h, pow_zero, Ideal.span_singleton_one]
  exact Submodule.mem_sup_left Submodule.mem_top

end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {B B' : Type} [CommRing B] [Algebra A B]
  [CommRing B'] [Algebra A B'] (φ : B →ₐ[A] B') {J : Type} {M M' : ProfiniteCoefficientModule A Δ}

def gL (ε : M.X ≃ₗ[A] (J → B)) (ε' : M'.X ≃ₗ[A] (J → B')) : M.X →ₗ[A] M'.X :=
  ε'.symm.toLinearMap ∘ₗ LinearMap.compLeft φ.toLinearMap J ∘ₗ ε.toLinearMap

theorem gL_apply (ε : M.X ≃ₗ[A] (J → B)) (ε' : M'.X ≃ₗ[A] (J → B')) (v : M.X) (j : J) :
    ε' (gL φ ε ε' v) j = φ (ε v j) := by
  simp [gL, LinearMap.compLeft]

end


section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B B' : Type} [CommRing B]
  [Algebra A B] [CommRing B'] [Algebra A B'] (φ : B →ₐ[A] B') (x : A) {J : Type} {deg : J → ℕ}
  {K : Δ → J → J → B} {M M' : ProfiniteCoefficientModule A Δ} {ε : M.X ≃ₗ[A] (J → B)} {ε' : M'.X ≃ₗ[A] (J → B')}

theorem smul_coord (v : M.X) (j : J) : ε (x • v) j = algebraMap A B x * ε v j := by
  rw [map_smul, Pi.smul_apply, Algebra.smul_def]

theorem gL_act_equivariant (hK : Ker A Δ ϖ 𝔪 B J deg K)
    (hc : IsAdicComplete (Ideal.span {algebraMap A B' ϖ}) B')
    (hM : IsDistributionModule ϖ 𝔪 deg K M ε) (hM' : IsDistributionModule ϖ 𝔪 deg (fun δ j l => φ (K δ j l)) M' ε') (δ : Δ) (v : M.X) :
    gL φ ε ε' (M.act δ v) = M'.act δ (gL φ ε ε' v) := by
  have := hK.cpl
  apply ε'.injective
  funext j
  rw [gL_apply, hM.act, hM'.act]
  have e : ε' (gL φ ε ε' v) = fun l => φ (ε v l) := funext fun l => gL_apply φ ε ε' v l
  rw [e, pair, pair, map_nsum_span φ ϖ (null_mul_right _ (ker_row_null hK δ j) _)]
  simp only [map_mul]

theorem gL_mem_filtration (hM : IsDistributionModule ϖ 𝔪 deg K M ε) (hM' : IsDistributionModule ϖ 𝔪 deg (fun δ j l => φ (K δ j l)) M' ε') (i : ℕ) :
    ∀ v ∈ M.F i, gL φ ε ε' v ∈ M'.F i := fun v hv =>
  (hM'.fil i _).2 fun j => by
    rw [gL_apply, ← map_fil φ]
    exact Ideal.mem_map_of_mem _ ((hM.fil i v).1 hv j)

theorem exists_mem_filtration_of_smul_mem (hK : Ker A Δ ϖ 𝔪 B J deg K) (hN : IsNoetherianRing B)
    (hreg : ∀ b : B, algebraMap A B x * b = 0 → b = 0) (hM : IsDistributionModule ϖ 𝔪 deg K M ε) (i : ℕ) :
    ∃ k, ∀ v, x • v ∈ M.F k → v ∈ M.F i := by
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul (𝔪.map (algebraMap A B))
    (Ideal.span {algebraMap A B x} : Submodule B B)
  refine ⟨2 * i + c, fun v hv => (hM.fil i v).2 fun j => ?_⟩
  by_cases hd : i ≤ deg j
  · exact fil_top (B := B) ϖ 𝔪 hd _
  have h1 := (hM.fil _ _).1 hv j
  rw [smul_coord] at h1
  have h2 := fil_le_pow (B := B) ϖ 𝔪 hK.mem (r := i + c) (by omega) (by omega) h1
  have h3 : algebraMap A B x * ε v j ∈ (𝔪.map (algebraMap A B)) ^ (i + c) • (⊤ : Submodule B B) ⊓
      (Ideal.span {algebraMap A B x} : Submodule B B) :=
    ⟨by rw [smul_top_pow]; exact h2, Ideal.mem_span_singleton.2 (dvd_mul_right _ _)⟩
  rw [hc (i + c) (by omega), Nat.add_sub_cancel] at h3
  have h4 := Submodule.smul_mono (le_refl (𝔪.map (algebraMap A B) ^ i)) inf_le_right h3
  rw [Ideal.smul_eq_mul, Ideal.mem_mul_span_singleton] at h4
  obtain ⟨z, hz, hzx⟩ := h4
  have e : ε v j = z := by
    have := hreg (ε v j - z) (by rw [mul_sub, ← hzx, mul_comm, sub_self])
    exact sub_eq_zero.1 this
  rw [e]
  refine Submodule.mem_sup_right ?_
  rw [Ideal.map_pow]
  exact hz


theorem sesMul (hK : Ker A Δ ϖ 𝔪 B J deg K) (hN : IsNoetherianRing B) (hs : Function.Surjective φ)
    (hx : ∀ b, φ b = 0 ↔ algebraMap A B x ∣ b) (hreg : ∀ b : B, algebraMap A B x * b = 0 → b = 0)
    (hc : IsAdicComplete (Ideal.span {algebraMap A B' ϖ}) B')
    (hM : IsDistributionModule ϖ 𝔪 deg K M ε) (hM' : IsDistributionModule ϖ 𝔪 deg (fun δ j l => φ (K δ j l)) M' ε') :
    ProfiniteCoefficientModule.IsCokernelOfSmul x M M' := by
  refine ⟨⟨gL φ ε ε', gL_act_equivariant φ hK hc hM hM', fun i => ⟨i, gL_mem_filtration φ hM hM' i⟩⟩, ?_, ?_, ?_,
    exists_mem_filtration_of_smul_mem x hK hN hreg hM, ?_⟩
  · intro v w h
    have h1 : x • v = x • w := h
    apply ε.injective
    funext j
    have h2 := congrArg (fun z => ε z j) h1
    simp only [smul_coord] at h2
    exact sub_eq_zero.1 (hreg _ (by rw [mul_sub, h2, sub_self]))
  · intro w
    choose b hb using fun j => hs (ε' w j)
    refine ⟨ε.symm b, ε'.injective (funext fun j => ?_)⟩
    show ε' (gL φ ε ε' (ε.symm b)) j = ε' w j
    rw [gL_apply, LinearEquiv.apply_symm_apply, hb]
  · ext v
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨u, rfl⟩
      apply ε'.injective
      funext j
      show ε' (gL φ ε ε' (x • u)) j = ε' 0 j
      rw [gL_apply, smul_coord, map_zero, Pi.zero_apply]
      exact (hx _).2 (dvd_mul_right _ _)
    · intro h
      have h2 : gL φ ε ε' v = 0 := h
      have h1 : ∀ j, algebraMap A B x ∣ ε v j := fun j => (hx _).1 (by
        have h3 := congrArg (fun z => ε' z j) h2
        simp only [gL_apply, map_zero, Pi.zero_apply] at h3
        exact h3)
      choose c hc using h1
      refine ⟨ε.symm c, ε.injective (funext fun j => ?_)⟩
      show ε (x • ε.symm c) j = ε v j
      rw [smul_coord, LinearEquiv.apply_symm_apply, hc j]
  · intro i
    refine ⟨i, fun w hw => ?_⟩
    have h1 : ∀ j, ∃ b, b ∈ Ideal.span {algebraMap A B ϖ ^ (i - deg j)} ⊔ (𝔪 ^ i).map (algebraMap A B) ∧
        φ b = ε' w j := fun j => by
      have h2 := (hM'.fil i w).1 hw j
      rw [← map_fil φ] at h2
      exact (Ideal.mem_map_iff_of_surjective (φ : B →+* B') hs).1 h2
    choose b hb hφ using h1
    refine ⟨ε.symm b, (hM.fil i _).2 fun j => by simpa using hb j, ε'.injective (funext fun j => ?_)⟩
    show ε' (gL φ ε ε' (ε.symm b)) j = ε' w j
    rw [gL_apply, LinearEquiv.apply_symm_apply, hφ]

end

end PhiModuleTheory.D.AdicSumStrictExactness
end
end
section

noncomputable section
namespace PhiModuleTheory.D.AdicSumContinuousHom
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.NullFamilyProducts PhiModuleTheory.D.AdicSumStrictExactness

section
variable {B : Type} [CommRing B] (I : Ideal B) [IsAdicComplete I B]

theorem assoc_sum {L K : Type} {f : L → B} {g : L → K → B} (μ : K → B) (hf : IsNull I f)
    (hg : ∀ l, IsNull I (g l)) :
    adicSum₂ I (fun l => f l * adicSum₂ I (fun k => g l k * μ k)) =
      adicSum₂ I (fun k => adicSum₂ I (fun l => f l * g l k) * μ k) := by
  have hg' : ∀ l, IsNull I (fun k => g l k * μ k) := fun l => null_mul_right I (hg l) μ
  have hd := prod_null I hf hg'
  have e1 : (fun l => f l * adicSum₂ I (fun k => g l k * μ k)) =
      fun l => adicSum₂ I (fun k => f l * (g l k * μ k)) :=
    funext fun l => (nsum_mul_left_of_isNull (hg' l) (f l)).symm
  have e2 : (fun k => adicSum₂ I (fun l => f l * g l k) * μ k) =
      fun k => adicSum₂ I (fun l => f l * (g l k * μ k)) := funext fun k => by
    rw [mul_comm, ← nsum_mul_left_of_isNull (null_mul_right I hf _) (μ k)]
    congr 1
    funext l
    ring
  rw [e1, e2]
  exact (nsum_nsum_rows_eq I hd).trans (nsum_nsum_cols_eq I hd).symm

end

section
variable {A : Type} [CommRing A] (ϖ : A) (𝔪 : Ideal A) {B : Type} [CommRing B] [Algebra A B]

theorem fil_le_map (hϖ : ϖ ∈ 𝔪) {n m i : ℕ} (hn : i ≤ n) (hm : i ≤ m) :
    Ideal.span {algebraMap A B ϖ ^ n} ⊔ (𝔪 ^ m).map (algebraMap A B) ≤ (𝔪 ^ i).map (algebraMap A B) := by
  refine sup_le ?_ (Ideal.map_mono (Ideal.pow_le_pow_right hm))
  rw [Ideal.span_le, Set.singleton_subset_iff, ← map_pow]
  exact Ideal.mem_map_of_mem _ (Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow hϖ n))

theorem pow_le_map (hϖ : ϖ ∈ 𝔪) (i : ℕ) :
    Ideal.span {algebraMap A B ϖ} ^ i ≤ (𝔪 ^ i).map (algebraMap A B) := by
  rw [Ideal.span_singleton_pow]
  exact le_trans le_sup_left (fil_le_map ϖ 𝔪 hϖ (le_refl i) (le_refl i))

end

section
variable {A : Type} [CommRing A] (ϖ : A) {B : Type} [CommRing B] [Algebra A B] {J J' : Type}
  (T : J' → J → B)

def hL (hc : IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B)
    (hT : ∀ j', IsNull (Ideal.span {algebraMap A B ϖ}) (T j')) : (J → B) →ₗ[A] (J' → B) where
  toFun μ j' := pair ϖ (T j') μ
  map_add' μ ν := funext fun j' => by
    show adicSum₂ _ (fun l => T j' l * (μ l + ν l)) = adicSum₂ _ (fun l => T j' l * μ l) + adicSum₂ _ (fun l => T j' l * ν l)
    rw [← nsum_add_of_isNull (null_mul_right _ (hT j') μ) (null_mul_right _ (hT j') ν)]
    congr 1
    funext l
    simp [mul_add]
  map_smul' a μ := funext fun j' => by
    show adicSum₂ _ (fun l => T j' l * (a • μ l)) = a • adicSum₂ _ (fun l => T j' l * μ l)
    rw [Algebra.smul_def, ← nsum_mul_left_of_isNull (null_mul_right _ (hT j') μ)]
    congr 1
    funext l
    rw [Algebra.smul_def]
    ring

end


section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] {J J' : Type} {deg : J → ℕ} {deg' : J' → ℕ} {K : Δ → J → J → B} {K' : Δ → J' → J' → B}
  {M M' : ProfiniteCoefficientModule A Δ} {ε : M.X ≃ₗ[A] (J → B)} {ε' : M'.X ≃ₗ[A] (J' → B)} {T : J' → J → B}

theorem hom_cont (hK : Ker A Δ ϖ 𝔪 B J deg K) (hK' : Ker A Δ ϖ 𝔪 B J' deg' K')
    (hM : IsDistributionModule ϖ 𝔪 deg K M ε) (hT : ∀ j', IsNull (Ideal.span {algebraMap A B ϖ}) (T j')) (i : ℕ) :
    ∃ k, ∀ x ∈ M.F k, ∀ j', pair ϖ (T j') (ε x) ∈
      Ideal.span {algebraMap A B ϖ ^ (i - deg' j')} ⊔ (𝔪 ^ i).map (algebraMap A B) := by
  have := hK.cpl
  classical
  refine ⟨i + (hK'.lev i).toFinset.sup (fun j' => (hT j' i).toFinset.sup deg), fun x hx j' => ?_⟩
  by_cases hd : i ≤ deg' j'
  · exact fil_top ϖ 𝔪 hd _
  refine nullSum_mem_of_pow_le _ (null_mul_right _ (hT j') _)
    (le_trans (pow_le_map ϖ 𝔪 hK.mem i) le_sup_right) fun l => ?_
  by_cases hl : T j' l ∈ Ideal.span {algebraMap A B ϖ} ^ i
  · exact Submodule.mem_sup_right (pow_le_map ϖ 𝔪 hK.mem i (Ideal.mul_mem_right _ _ hl))
  have h1 : deg l ≤ (hK'.lev i).toFinset.sup (fun j' => (hT j' i).toFinset.sup deg) :=
    le_trans (Finset.le_sup (f := deg) (by simpa using hl))
      (Finset.le_sup (f := fun j' => (hT j' i).toFinset.sup deg) (by simp; omega))
  have h2 := fil_le_map (B := B) ϖ 𝔪 hK.mem (i := i) (by omega) (by omega) ((hM.fil _ x).1 hx l)
  exact Submodule.mem_sup_right (Ideal.mul_mem_left _ _ h2)

theorem hom_main (hK : Ker A Δ ϖ 𝔪 B J deg K) (hK' : Ker A Δ ϖ 𝔪 B J' deg' K')
    (hM : IsDistributionModule ϖ 𝔪 deg K M ε) (hM' : IsDistributionModule ϖ 𝔪 deg' K' M' ε')
    (hT : ∀ j', IsNull (Ideal.span {algebraMap A B ϖ}) (T j'))
    (hE : ∀ δ j' l, pair ϖ (K' δ j') (fun k => T k l) = pair ϖ (T j') fun k => K δ k l) :
    ∃ g : ProfiniteCoefficientModule.Hom M M', ∀ x j', ε' (g.1 x) j' = pair ϖ (T j') (ε x) := by
  have := hK.cpl
  let f : M.X →ₗ[A] M'.X := ε'.symm.toLinearMap ∘ₗ hL ϖ T hK.cpl hT ∘ₗ ε.toLinearMap
  have hf : ∀ x j', ε' (f x) j' = pair ϖ (T j') (ε x) := fun x j' => by simp [f, hL]
  refine ⟨⟨f, fun δ x => ?_, fun i => ?_⟩, hf⟩
  · apply ε'.injective
    funext j'
    rw [hf, hM'.act]
    have e1 : ε (M.act δ x) = fun l => pair ϖ (K δ l) (ε x) := funext (hM.act δ x)
    have e2 : ε' (f x) = fun m => pair ϖ (T m) (ε x) := funext (hf x)
    rw [e1, e2]
    unfold pair
    rw [assoc_sum (f := T j') (g := K δ) _ (ε x) (hT j') (ker_row_null hK δ),
      assoc_sum (f := K' δ j') (g := T) _ (ε x) (ker_row_null hK' δ j') hT]
    congr 1
    funext k
    congr 1
    exact (hE δ j' k).symm
  · obtain ⟨k, hk⟩ := hom_cont hK hK' hM hT i
    exact ⟨k, fun x hx => (hM'.fil i _).2 fun j' => by rw [hf]; exact hk x hx j'⟩

end

end PhiModuleTheory.D.AdicSumContinuousHom
end
end
section

namespace PhiModuleTheory.D

theorem mulK : KernelFibres := by
  intro A _ Δ _ ϖ 𝔪 B B' _ _ _ _ φ x J deg K M M' ε ε' hK hN hs hx hreg hc hM hM'
  exact AdicSumStrictExactness.sesMul φ x hK hN hs hx hreg hc hM hM'

theorem homK : KernelEquivariantMap := by
  intro A _ Δ _ ϖ 𝔪 B _ _ J J' deg deg' K K' M M' ε ε' T hK hK' hM hM' hT hE
  exact AdicSumContinuousHom.hom_main hK hK' hM hM' hT hE

end PhiModuleTheory.D
end
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight

namespace UniformizerPowerDivision

section
variable {A : Type} [CommRing A] {X : Type} [AddCommGroup X] [Module A X] (ϖ : A) (a : ℕ)

open Classical in
def divByPow (x : X) : X := if h : ∃ z : X, ϖ ^ a • z = x then h.choose else 0

theorem pow_smul_divByPow {x : X} (h : ∃ z : X, ϖ ^ a • z = x) : ϖ ^ a • divByPow ϖ a x = x := by
  rw [divByPow, dif_pos h]
  exact h.choose_spec

theorem eq_zero_of_pow_smul_eq_zero_of_torsionFree (htf : ∀ z : X, ϖ • z = 0 → z = 0) (n : ℕ) (z : X) (hz : ϖ ^ n • z = 0) : z = 0 := by
  induction n generalizing z with
  | zero => simpa using hz
  | succ n ih => exact ih z (htf _ (by rw [← mul_smul, ← pow_succ']; exact hz))

theorem divByPow_eq_of_pow_smul_eq (htf : ∀ z : X, ϖ • z = 0 → z = 0) {x z : X} (hz : ϖ ^ a • z = x) : divByPow ϖ a x = z := by
  have h1 := pow_smul_divByPow ϖ a ⟨z, hz⟩
  have h2 : ϖ ^ a • (divByPow ϖ a x - z) = 0 := by rw [smul_sub, h1, hz, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_pow_smul_eq_zero_of_torsionFree ϖ htf a _ h2)

theorem sat_pow (S : Submodule A X) (hsat : ∀ x, ϖ • x ∈ S → x ∈ S) (n : ℕ) (x : X)
    (hx : ϖ ^ n • x ∈ S) : x ∈ S := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih => exact hsat x (ih _ (by rw [← mul_smul, ← pow_succ]; exact hx))

def divByPowLinearMap (S : Submodule A X) (f : X →ₗ[A] X) (hsat : ∀ x, ϖ • x ∈ S → x ∈ S)
    (htf : ∀ z : X, ϖ • z = 0 → z = 0) (hdiv : ∀ x ∈ S, ∃ z, ϖ ^ a • z = f x)
    (hf : ∀ x ∈ S, f x ∈ S) : S →ₗ[A] S where
  toFun x := ⟨divByPow ϖ a (f x), sat_pow ϖ S hsat a _ (by rw [pow_smul_divByPow ϖ a (hdiv x x.2)]; exact hf x x.2)⟩
  map_add' x y := Subtype.ext (divByPow_eq_of_pow_smul_eq ϖ a htf (by
    simp only [Submodule.coe_add, map_add, smul_add]
    rw [pow_smul_divByPow ϖ a (hdiv x x.2), pow_smul_divByPow ϖ a (hdiv y y.2)]))
  map_smul' r x := Subtype.ext (divByPow_eq_of_pow_smul_eq ϖ a htf (by
    simp only [SetLike.val_smul, map_smul, RingHom.id_apply]
    rw [smul_comm, pow_smul_divByPow ϖ a (hdiv x x.2)]))

theorem pow_smul_divByPowLinearMap (S : Submodule A X) (f : X →ₗ[A] X) (hsat : ∀ x, ϖ • x ∈ S → x ∈ S)
    (htf : ∀ z : X, ϖ • z = 0 → z = 0) (hdiv : ∀ x ∈ S, ∃ z, ϖ ^ a • z = f x)
    (hf : ∀ x ∈ S, f x ∈ S) (x : S) : ϖ ^ a • (divByPowLinearMap ϖ a S f hsat htf hdiv hf x : X) = f x :=
  pow_smul_divByPow ϖ a (hdiv x x.2)

theorem coe_divByPowLinearMap (S : Submodule A X) (f : X →ₗ[A] X) (hsat : ∀ x, ϖ • x ∈ S → x ∈ S)
    (htf : ∀ z : X, ϖ • z = 0 → z = 0) (hdiv : ∀ x ∈ S, ∃ z, ϖ ^ a • z = f x)
    (hf : ∀ x ∈ S, f x ∈ S) (x : S) : (divByPowLinearMap ϖ a S f hsat htf hdiv hf x : X) = divByPow ϖ a (f x) := rfl
end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U)

theorem class_mul_eq_one (hinj : Function.Injective 𝔇.emb) {k k' : Δ} (hk : 𝔇.cls k = 1) (hk' : 𝔇.cls k' = 1) :
    𝔇.cls (k * k') = 1 := by
  obtain ⟨k₂, h2, he⟩ := 𝔇.iwahori_surjective (𝔇.emb (k * k'))
    (by rw [map_mul]; exact mul_mem (𝔇.iwahori_emb_mem k hk) (𝔇.iwahori_emb_mem k' hk'))
  rw [← hinj he]
  exact h2

theorem class_one_eq_one (hinj : Function.Injective 𝔇.emb) : 𝔇.cls 1 = 1 := by
  obtain ⟨k₂, h2, he⟩ := 𝔇.iwahori_surjective 1 (one_mem _)
  rw [← hinj (he.trans (map_one _).symm)]
  exact h2

theorem exists_class_eq_one_emb_eq_inv₂ {k : Δ} (hk : 𝔇.cls k = 1) : ∃ k₁, 𝔇.cls k₁ = 1 ∧ 𝔇.emb k₁ = (𝔇.emb k)⁻¹ :=
  𝔇.iwahori_surjective _ (inv_mem (𝔇.iwahori_emb_mem k hk))

variable {t : Tp} {t₀ : Δ}

theorem class_mul_mul_eq (hD : DcH 𝔇 t t₀) {k δ k' : Δ} (hk : 𝔇.cls k = 1) (hk' : 𝔇.cls k' = 1)
    (hδ : 𝔇.cls δ = t) : 𝔇.cls (k * δ * k') = t := by
  obtain ⟨k₁, k₁', h1, h1', rfl⟩ := (hD.2.1 δ).1 hδ
  exact (hD.2.1 _).2 ⟨k * k₁, k₁' * k', class_mul_eq_one 𝔇 hD.1 hk h1, class_mul_eq_one 𝔇 hD.1 h1' hk', by
    simp only [mul_assoc]⟩

theorem t0_cls (hD : DcH 𝔇 t t₀) : 𝔇.cls t₀ = t :=
  (hD.2.1 t₀).2 ⟨1, 1, class_one_eq_one 𝔇 hD.1, class_one_eq_one 𝔇 hD.1, by simp⟩

theorem exists_class_eq_of_mul_mul (hD : DcH 𝔇 t t₀) {k k' : Δ} (hk : 𝔇.cls k = 1) (hk' : 𝔇.cls k' = 1) (g : 𝔇.Gp)
    (h : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = 𝔇.emb k * g * 𝔇.emb k') : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g := by
  obtain ⟨δ, hδ, he⟩ := h
  obtain ⟨k₁, h1, e1⟩ := exists_class_eq_one_emb_eq_inv₂ 𝔇 hk
  obtain ⟨k₁', h1', e1'⟩ := exists_class_eq_one_emb_eq_inv₂ 𝔇 hk'
  refine ⟨k₁ * δ * k₁', class_mul_mul_eq 𝔇 hD h1 h1' hδ, ?_⟩
  rw [map_mul, map_mul, e1, e1', he]
  group
end

end UniformizerPowerDivision
end PhiModuleTheory.D
end
end
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries

namespace CoordinateTorsionFree
variable {A : Type} [CommRing A] {B : Type} [CommRing B] [Algebra A B]

theorem term_mem (β : B) (P : Ideal B) (i a dl dj : ℕ) (c s : B) (hal : a ≤ dl) (hlj : dl ≤ dj)
    (hs : s ∈ Ideal.span {β ^ (i - dl)} ⊔ P) :
    β ^ (dl - a) * c * s ∈ Ideal.span {β ^ (i - dj)} ⊔ P := by
  obtain ⟨s₁, hs₁, q, hq, rfl⟩ := Submodule.mem_sup.1 hs
  rw [mul_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ hq))
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 hs₁
  refine Ideal.mem_span_singleton.2 ?_
  have h1 : β ^ (i - dj) ∣ β ^ (dl - a) * β ^ (i - dl) := by
    rw [← pow_add]
    exact pow_dvd_pow β (by omega)
  exact Dvd.dvd.trans h1 ⟨c * d, by ring⟩

variable {Δ : Type} [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) {J : Type} (deg : J → ℕ) (K : Δ → J → J → B)

theorem coord_mem (M : ProfiniteCoefficientModule A Δ) (ε : M.X ≃ₗ[A] (J → B)) (hK : Ker A Δ ϖ 𝔪 B J deg K)
    (hM : IsDistributionModule ϖ 𝔪 deg K M ε) (t₀ : Δ) (a : ℕ)
    (ht₀ : ∀ j l, K t₀ j l ∈ Ideal.span {algebraMap A B ϖ ^ deg l} ∧ (deg j < deg l → K t₀ j l = 0))
    (y : M.X) (hy : ∀ j, deg j < a → ε y j = 0) (i : ℕ) (hyi : y ∈ M.F i) (j : J) :
    ε (M.act t₀ y) j ∈ Ideal.span {algebraMap A B ϖ ^ a} *
      (Ideal.span {algebraMap A B ϖ ^ (i - deg j)} ⊔ (𝔪 ^ i).map (algebraMap A B)) := by
  classical
  have := hK.cpl
  set S := (hK.lev (deg j)).toFinset with hSdef
  have hS : ∀ l ∉ S, K t₀ j l * ε y l = 0 := by
    intro l hl
    rw [hSdef, Set.Finite.mem_toFinset] at hl
    rw [(ht₀ j l).2 (by simp only [Set.mem_ofPred_eq] at hl; omega), zero_mul]
  rw [hM.act, pair, nsum_eq_sum_of_support_subset S hS]
  refine Ideal.sum_mem _ fun l hl => ?_
  rw [hSdef, Set.Finite.mem_toFinset] at hl
  simp only [Set.mem_ofPred_eq] at hl
  by_cases hla : deg l < a
  · rw [hy l hla, mul_zero]
    exact zero_mem _
  · replace hla := not_lt.1 hla
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (ht₀ j l).1
    refine Ideal.mem_span_singleton_mul.2 ⟨_, term_mem _ _ i a (deg l) (deg j) c (ε y l) hla hl
      ((hM.fil i y).1 hyi l), ?_⟩
    rw [hc, ← Nat.add_sub_cancel' hla, pow_add, Nat.add_sub_cancel_left]
    ring

theorem key_div (M : ProfiniteCoefficientModule A Δ) (ε : M.X ≃ₗ[A] (J → B)) (hK : Ker A Δ ϖ 𝔪 B J deg K)
    (hM : IsDistributionModule ϖ 𝔪 deg K M ε) (t₀ : Δ) (a : ℕ)
    (ht₀ : ∀ j l, K t₀ j l ∈ Ideal.span {algebraMap A B ϖ ^ deg l} ∧ (deg j < deg l → K t₀ j l = 0))
    (y : M.X) (hy : ∀ j, deg j < a → ε y j = 0) (i : ℕ) (hyi : y ∈ M.F i) :
    ∃ z ∈ M.F i, ϖ ^ a • z = M.act t₀ y := by
  have h := fun j => Ideal.mem_span_singleton_mul.1 (coord_mem ϖ 𝔪 deg K M ε hK hM t₀ a ht₀ y hy i hyi j)
  choose w hw hwe using h
  refine ⟨ε.symm w, (hM.fil i _).2 fun j => by rw [ε.apply_symm_apply]; exact hw j, ?_⟩
  apply ε.injective
  rw [map_smul, ε.apply_symm_apply]
  funext j
  rw [Pi.smul_apply, Algebra.smul_def, map_pow]
  exact hwe j

theorem prime_pow_smul_mem_filtration (M : ProfiniteCoefficientModule A Δ) (ε : M.X ≃ₗ[A] (J → B)) (hM : IsDistributionModule ϖ 𝔪 deg K M ε) (p e : ℕ) (he : 0 < e)
    (hp : ∃ w : Aˣ, ((p : ℕ) : A) = ϖ ^ e * w) (i : ℕ) (x : M.X) : ((p : ℕ) : A) ^ i • x ∈ M.F i := by
  obtain ⟨w, hw⟩ := hp
  refine (hM.fil i _).2 fun j => Submodule.mem_sup_left ?_
  rw [map_smul, Pi.smul_apply, Algebra.smul_def, hw, mul_pow, ← pow_mul]
  simp only [map_mul, map_pow]
  refine Ideal.mem_span_singleton.2 (Dvd.dvd.mul_right (Dvd.dvd.mul_right (pow_dvd_pow _ ?_) _) _)
  exact (Nat.sub_le i _).trans (Nat.le_mul_of_pos_left i he)

theorem eq_zero_of_uniformizer_smul_eq_zero (M : ProfiniteCoefficientModule A Δ) (ε : M.X ≃ₗ[A] (J → B)) (htf : ∀ b : B, algebraMap A B ϖ * b = 0 → b = 0)
    (z : M.X) (hz : ϖ • z = 0) : z = 0 := by
  apply ε.injective
  rw [map_zero]
  funext j
  apply htf
  have := congrFun (congrArg ε hz) j
  rw [map_smul, map_zero, Pi.smul_apply, Algebra.smul_def] at this
  exact this

end CoordinateTorsionFree
end PhiModuleTheory.D
end
end
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight

theorem smK : SmK := by
  intro A _ Δ _ ϖ 𝔪 B _ _ J deg K M ε N hN Tp _ U 𝔇 t t₀ u p a h e hK hM hD htf hha hu he hp ht₀ hsat
    hlow
  classical
  have hinj := hD.1
  have htfM : ∀ z : M.X, ϖ • z = 0 → z = 0 := CoordinateTorsionFree.eq_zero_of_uniformizer_smul_eq_zero ϖ M ε htf
  have huq : ∀ v w : M.X, ϖ ^ a • v = ϖ ^ a • w → v = w := fun v w hvw =>
    sub_eq_zero.1 (UniformizerPowerDivision.eq_zero_of_pow_smul_eq_zero_of_torsionFree ϖ htfM a _ (by rw [smul_sub, hvw, sub_self]))
  have hF0 : ∀ x : M.X, x ∈ M.F 0 := fun x => by
    have := CoordinateTorsionFree.prime_pow_smul_mem_filtration ϖ 𝔪 deg K M ε hM p e he hp 0 x
    rwa [pow_zero, one_smul] at this
  have hdc : ∀ δ, 𝔇.cls δ = t → ∀ i, ∀ x ∈ N, x ∈ M.F i → ∃ z ∈ M.F i, ϖ ^ a • z = M.act δ x := by
    intro δ hδ i x hx hxi
    obtain ⟨k, k', hk, hk', rfl⟩ := (hD.2.1 δ).1 hδ
    obtain ⟨z, hz, hze⟩ := CoordinateTorsionFree.key_div ϖ 𝔪 deg K M ε hK hM t₀ a ht₀ (M.act k' x) (hlow _ (hN k' x hx)) i
      (M.stab i k' x hxi)
    refine ⟨M.act k z, M.stab i k z hz, ?_⟩
    rw [← LinearMap.map_smul, hze, map_mul, map_mul]
    rfl
  obtain ⟨ψN, hψN⟩ : ∃ ψN : ∀ δ, 𝔇.cls δ = t → Module.End A (stableSubmoduleFiltered M N hN).X,
      ∀ δ hδ x, ϖ ^ a • (ψN δ hδ x).1 = M.act δ x.1 :=
    ⟨fun δ hδ => UniformizerPowerDivision.divByPowLinearMap ϖ a N (M.act δ) hsat htfM
      (fun x hx => (hdc δ hδ 0 x hx (hF0 x)).imp fun _ hz => hz.2) (fun x hx => hN δ x hx),
      fun δ hδ x => UniformizerPowerDivision.pow_smul_divByPowLinearMap ϖ a N (M.act δ) hsat htfM _ _ x⟩
  have hψeq : ∀ δ₁ δ₂ (h₁ : 𝔇.cls δ₁ = t) (h₂ : 𝔇.cls δ₂ = t), δ₁ = δ₂ → ψN δ₁ h₁ = ψN δ₂ h₂ := by
    rintro _ _ _ _ rfl
    rfl
  obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝔇.Gp → Module.End A (stableSubmoduleFiltered M N hN).X, ∀ g, ψ g =
      if hg : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g then ψN hg.choose hg.choose_spec.1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hψe : ∀ δ (hδ : 𝔇.cls δ = t), ψ (𝔇.emb δ) = ψN δ hδ := by
    intro δ hδ
    have hg : ∃ δ', 𝔇.cls δ' = t ∧ 𝔇.emb δ' = 𝔇.emb δ := ⟨δ, hδ, rfl⟩
    rw [hψ, dif_pos hg]
    exact hψeq _ _ _ _ (hinj hg.choose_spec.2)
  have hψ0 : ∀ g, ¬ (∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g) → ψ g = 0 := by
    intro g hg
    rw [hψ, dif_neg hg]
  refine Or.inl ⟨ϖ, a, h, e, ψ, hha, ?_, ?_, ?_, ?_, ?_, hu, hp, ?_⟩
  · intro k g k' hk hk'
    by_cases hg : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g
    · obtain ⟨δ, hδ, rfl⟩ := hg
      have h2 := UniformizerPowerDivision.class_mul_mul_eq 𝔇 hD hk hk' hδ
      rw [← map_mul, ← map_mul, hψe _ h2, hψe _ hδ]
      refine LinearMap.ext fun x => Subtype.ext (huq _ _ ?_)
      rw [hψN]
      show M.act (k * δ * k') x.1 = ϖ ^ a • M.act k (ψN δ hδ ((stableSubmoduleFiltered M N hN).act k' x)).1
      rw [← LinearMap.map_smul, hψN, map_mul, map_mul]
      rfl
    · have hg' : ¬ ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = 𝔇.emb k * g * 𝔇.emb k' := fun hc =>
        hg (UniformizerPowerDivision.exists_class_eq_of_mul_mul 𝔇 hD hk hk' g hc)
      rw [hψ0 _ hg', hψ0 _ hg, mul_zero, zero_mul]
  · intro g hg
    by_contra hc
    exact hg (hψ0 g hc)
  · obtain ⟨s, hs⟩ := hD.2.2
    refine (s.finite_toSet.image fun d => (QuotientGroup.mk (𝔇.emb d) : 𝔇.Gp ⧸ 𝔇.IwG)).subset ?_
    intro x hx
    have hx' : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = x.out := by
      by_contra hc
      exact hx (hψ0 _ hc)
    obtain ⟨δ, hδ, he'⟩ := hx'
    obtain ⟨d, hd, k, hk, rfl⟩ := hs δ hδ
    refine ⟨d, hd, ?_⟩
    calc (QuotientGroup.mk (𝔇.emb d) : 𝔇.Gp ⧸ 𝔇.IwG) = QuotientGroup.mk (𝔇.emb (d * k)) := by
          rw [QuotientGroup.eq, map_mul, inv_mul_cancel_left]
          exact 𝔇.iwahori_emb_mem k hk
      _ = QuotientGroup.mk x.out := by rw [he']
      _ = x := QuotientGroup.out_eq' x
  · intro δ hδ x
    rw [hψe δ hδ]
    refine Subtype.ext ?_
    show M.act δ x.1 = ϖ ^ a • (ψN δ hδ x).1
    exact (hψN δ hδ x).symm
  · intro i g x hx
    by_cases hg : ∃ δ, 𝔇.cls δ = t ∧ 𝔇.emb δ = g
    · obtain ⟨δ, hδ, rfl⟩ := hg
      rw [hψe δ hδ]
      obtain ⟨z, hz, hze⟩ := hdc δ hδ i x.1 x.2 hx
      have hzz : (ψN δ hδ x).1 = z := huq _ _ ((hψN δ hδ x).trans hze.symm)
      show (ψN δ hδ x).1 ∈ M.F i
      rw [hzz]
      exact hz
    · rw [hψ0 g hg, LinearMap.zero_apply]
      exact zero_mem _
  · exact fun i => ⟨i, fun x => CoordinateTorsionFree.prime_pow_smul_mem_filtration ϖ 𝔪 deg K M ε hM p e he hp i x.1⟩

end PhiModuleTheory.D
end
end
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight

namespace SmallSlopeQuotientStep
variable {A Δ : Type} [CommRing A] [Monoid Δ]

def relativeSubmodule (M : ProfiniteCoefficientModule A Δ) (S S' : Submodule A M.X) : Submodule A S := S'.comap S.subtype

theorem relS_stable_in_subM (M : ProfiniteCoefficientModule A Δ) (S S' : Submodule A M.X) (h : IsStableSubmodule₅ M S) (h' : IsStableSubmodule₅ M S') :
    IsStableSubmodule₅ (stableSubmoduleFiltered M S h) (relativeSubmodule M S S') := fun δ v hv => h' δ v.1 hv

def stableSubmoduleInclusion₂ (M : ProfiniteCoefficientModule A Δ) (S S' : Submodule A M.X) (h : IsStableSubmodule₅ M S) (h' : IsStableSubmodule₅ M S') (hle : S' ≤ S) :
    ProfiniteCoefficientModule.Hom (stableSubmoduleFiltered M S' h') (stableSubmoduleFiltered M S h) :=
  ⟨Submodule.inclusion hle, fun _ _ => rfl, fun i => ⟨i, fun _ hv => hv⟩⟩

def prH (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X) (h' : IsStableSubmodule₅ M S) :
    ProfiniteCoefficientModule.Hom M (stableQuotientFiltered M S h') :=
  ⟨S.mkQ, fun _ _ => rfl, fun i => ⟨i, fun v hv => ⟨v, hv, rfl⟩⟩⟩

theorem shortExact_stableSubmodule_quotient (M : ProfiniteCoefficientModule A Δ) (S S' : Submodule A M.X) (h : IsStableSubmodule₅ M S) (h' : IsStableSubmodule₅ M S') (hle : S' ≤ S) :
    ProfiniteCoefficientModule.ShortExactExists (stableSubmoduleFiltered M S' h') (stableSubmoduleFiltered M S h)
      (stableQuotientFiltered (stableSubmoduleFiltered M S h) (relativeSubmodule M S S') (relS_stable_in_subM M S S' h h')) := by
  refine ⟨stableSubmoduleInclusion₂ M S S' h h' hle, prH _ _ (relS_stable_in_subM M S S' h h'), ?_, ?_, ?_, ?_, ?_⟩
  · exact Submodule.inclusion_injective hle
  · exact Submodule.mkQ_surjective _
  · ext v
    show v ∈ LinearMap.range (Submodule.inclusion hle) ↔ v ∈ LinearMap.ker (relativeSubmodule M S S').mkQ
    rw [Submodule.ker_mkQ]
    constructor
    · rintro ⟨w, rfl⟩
      exact w.2
    · intro hv
      exact ⟨⟨v.1, hv⟩, rfl⟩
  · exact fun i => ⟨i, fun _ hv => hv⟩
  · intro i
    refine ⟨i, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩

theorem quo_small {Tp : Type} [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u ϖ : A)
    (p h e : ℕ) (M : ProfiniteCoefficientModule A Δ) (S S' : Submodule A M.X) (hS : IsStableSubmodule₅ M S) (hS' : IsStableSubmodule₅ M S')
    (hu : ∃ v : Aˣ, u = ϖ ^ h * v) (he : 0 < e) (hp : ∃ w : Aˣ, ((p : ℕ) : A) = ϖ ^ e * w)
    (hmv : ∀ δ, 𝔇.cls δ = t → ∀ x ∈ S, M.act δ x ∈ S') :
    SmallSl 𝔇 t u p (stableQuotientFiltered (stableSubmoduleFiltered M S hS) (relativeSubmodule M S S') (relS_stable_in_subM M S S' hS hS')) := by
  refine Or.inr ⟨ϖ, 0, h, e, Or.inr he, hu, hp, fun δ x hδ => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [pow_zero, one_smul]
  change Submodule.Quotient.mk ((stableSubmoduleFiltered M S hS).act δ y) = 0
  exact (Submodule.Quotient.mk_eq_zero _).2 (hmv δ hδ y.1 y.2)

end SmallSlopeQuotientStep

theorem chainK : ChainK := by
  intro A Δ _ _ Tp _ U 𝔇 t u ϖ p h e s M N hN S hu he hp hle hmv hS hs
  have key : ∀ d, d ≤ s → Gen S (stableSubmoduleFiltered M (N (s - d)) (hN (s - d))) := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.sub_zero]; exact hs
    | succ d ih =>
      intro hd
      have hr : s - (d + 1) < s := by omega
      have h1 : s - (d + 1) + 1 = s - d := by omega
      have hG := ih (by omega)
      rw [← h1] at hG
      exact Gen.mid (SmallSlopeQuotientStep.shortExact_stableSubmodule_quotient M _ _ _ _ (hle _ hr)) hG
        (Gen.base (hS _ (SmallSlopeQuotientStep.quo_small 𝔇 t u ϖ p h e M _ _ _ (hN _) hu he hp (hmv _ hr))))
  have := key s le_rfl
  rw [Nat.sub_self] at this
  exact this

end PhiModuleTheory.D
end
end
