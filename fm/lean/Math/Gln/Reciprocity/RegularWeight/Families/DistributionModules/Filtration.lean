import Gln.Reciprocity.RegularWeight.Families.DistributionModules.TorusConjugation
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.DoubleCosetContraction
import Gln.Reciprocity.RegularWeight.Families.Distributions.AdicSums
import Gln.Reciprocity.RegularWeight.Families.Distributions.TorsionCokernel
import Gln.Reciprocity.RegularWeight.Families.Distributions.WeightedDegrees
section

noncomputable section
namespace PhiModuleTheory.D.DistributionModuleFiltration
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.AdicLimitSum PhiModuleTheory.D.KernelModuleAction

variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) {B : Type} [CommRing B]
  [Algebra A B] {J : Type} (deg : J → ℕ) {K : Δ → J → J → B}

def filtrationIdeal (i : ℕ) (j : J) : Ideal B :=
  Ideal.span {algebraMap A B ϖ ^ (i - deg j)} ⊔ (𝔪 ^ i).map (algebraMap A B)

def filt (i : ℕ) : Submodule A (J → B) where
  carrier := {μ | ∀ j, μ j ∈ filtrationIdeal ϖ 𝔪 deg i j}
  add_mem' ha hb j := Ideal.add_mem _ (ha j) (hb j)
  zero_mem' _ := zero_mem _
  smul_mem' a μ h j := by
    rw [Pi.smul_apply, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (h j)

theorem mem_fil (i : ℕ) (μ : J → B) : μ ∈ filt ϖ 𝔪 deg i ↔ ∀ j, μ j ∈ filtrationIdeal ϖ 𝔪 deg i j := Iff.rfl

variable {ϖ 𝔪 deg}

theorem qId_anti {i i' : ℕ} (h : i ≤ i') (j : J) : filtrationIdeal ϖ 𝔪 deg i' j ≤ filtrationIdeal (B := B) ϖ 𝔪 deg i j :=
  sup_le_sup (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (by omega)))
    (Ideal.map_mono (Ideal.pow_le_pow_right h))

theorem fil_anti : Antitone (filt (B := B) ϖ 𝔪 deg) := fun _ _ h _ hμ j => qId_anti h j (hμ j)

theorem pow_le_qId (hK : Ker A Δ ϖ 𝔪 B J deg K) (i : ℕ) (j : J) :
    Ideal.span {algebraMap A B ϖ} ^ i ≤ filtrationIdeal ϖ 𝔪 deg i j := by
  rw [Ideal.span_singleton_pow]
  refine le_sup_of_le_right ((Ideal.span_singleton_le_iff_mem ((𝔪 ^ i).map (algebraMap A B))).mpr ?_)
  rw [← map_pow]
  exact Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hK.mem i)

theorem term_mem (hK : Ker A Δ ϖ 𝔪 B J deg K) {i : ℕ} {μ : J → B} (hμ : μ ∈ filt ϖ 𝔪 deg i)
    (δ : Δ) (j l : J) : K δ j l * μ l ∈ filtrationIdeal ϖ 𝔪 deg i j := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hμ l)
  rw [← hyz, mul_add]
  refine Ideal.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ hz))
  rw [Ideal.mem_span_singleton] at hy ⊢
  have hk := Ideal.mem_span_singleton.mp (hK.wt δ j l)
  exact (pow_dvd_pow _ (by omega : i - deg j ≤ (deg l - deg j) + (i - deg l))).trans
    (by rw [pow_add]; exact mul_dvd_mul hk hy)

theorem fil_stab (hK : Ker A Δ ϖ 𝔪 B J deg K) (i : ℕ) (δ : Δ) (μ : J → B) (hμ : μ ∈ filt ϖ 𝔪 deg i) :
    distributionActionHom hK δ μ ∈ filt ϖ 𝔪 deg i := fun j => by
  have := hK.cpl
  rw [distributionActionHom_apply]
  obtain ⟨S, -, hSL⟩ := isLimSum_nsum (row_null hK δ j μ) i
  have h := (filtrationIdeal ϖ 𝔪 deg i j).sub_mem
    (Submodule.sum_mem (filtrationIdeal ϖ 𝔪 deg i j) (t := S) (f := fun l => K δ j l * μ l)
      fun l _ => term_mem hK hμ δ j l) (pow_le_qId hK i j hSL)
  rw [sub_sub_cancel] at h
  exact h

theorem fil_fin (hK : Ker A Δ ϖ 𝔪 B J deg K) (i : ℕ) : Finite ((J → B) ⧸ filt (B := B) ϖ 𝔪 deg i) := by
  have hT : Finite {j // deg j < i} :=
    ((hK.lev i).subset fun j (hj : deg j < i) => hj.le).to_subtype
  have := hK.fin i
  let ψ : (J → B) →ₗ[A] ({j // deg j < i} → B ⧸ (𝔪 ^ i).map (algebraMap A B)) :=
    LinearMap.pi fun t => (Ideal.Quotient.mkₐ A _).toLinearMap ∘ₗ LinearMap.proj t.1
  have hker : LinearMap.ker ψ ≤ filt ϖ 𝔪 deg i := fun μ hμ j => by
    by_cases hj : deg j < i
    · have h1 := congr_fun (LinearMap.mem_ker.mp hμ) ⟨j, hj⟩
      have h2 : μ j ∈ (𝔪 ^ i).map (algebraMap A B) := by
        simpa [ψ, Ideal.Quotient.eq_zero_iff_mem] using h1
      exact Submodule.mem_sup_right h2
    · refine Submodule.mem_sup_left ?_
      rw [show i - deg j = 0 by omega, pow_zero, Ideal.span_singleton_one]
      exact Submodule.mem_top
  have h3 : Finite ((J → B) ⧸ LinearMap.ker ψ) :=
    Finite.of_injective (fun x => ((LinearMap.quotKerEquivRange ψ x : LinearMap.range ψ) :
      {j // deg j < i} → B ⧸ (𝔪 ^ i).map (algebraMap A B)))
      fun a b h => (LinearMap.quotKerEquivRange ψ).injective (Subtype.ext h)
  refine Finite.of_surjective (Submodule.factor hker) fun y => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

def distributionModuleOfKernel (hK : Ker A Δ ϖ 𝔪 B J deg K) : ProfiniteCoefficientModule A Δ where
  X := J → B
  act := distributionActionHom hK
  F := filt ϖ 𝔪 deg
  anti := fil_anti
  stab := fil_stab hK
  fin := fil_fin hK

theorem isDistributionModule_dmod (hK : Ker A Δ ϖ 𝔪 B J deg K) :
    IsDistributionModule ϖ 𝔪 deg K (distributionModuleOfKernel hK) (LinearEquiv.refl A (J → B)) :=
  ⟨fun _ _ _ => rfl, fun _ _ => Iff.rfl⟩

end PhiModuleTheory.D.DistributionModuleFiltration
end
end
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.AdicLimitSum PhiModuleTheory.D.DistributionModuleFiltration

theorem exists_distributionModule : DistributionModuleExists := fun A _ Δ _ ϖ 𝔪 B _ _ J deg K hK =>
  ⟨distributionModuleOfKernel hK, LinearEquiv.refl A (J → B), isDistributionModule_dmod hK⟩

theorem mapK : KernelChangeOfCoefficients := by
  intro A _ Δ _ ϖ 𝔪 B B' _ _ _ _ φ J deg K hK hc hf
  refine ⟨hK.lev, hc, hK.mem, hf, fun δ j l => ?_, fun j l => ?_, fun δ δ' j l => ?_⟩
  · have := span_map φ.toRingHom (deg l - deg j) (hK.wt δ j l)
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes] using this
  · obtain ⟨h1, h2⟩ := hK.one j l
    exact ⟨fun h => by simp only [h1 h, map_one], fun h => by simp only [h2 h, map_zero]⟩
  · have := isLimSum_map₂ φ.toRingHom (hK.mul δ δ' j l)
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes, map_mul] using this

theorem subQ : SubQ := by
  intro A Δ _ _ M S h
  refine ⟨⟨S.subtype, fun δ v => rfl, fun i => ⟨i, fun v hv => hv⟩⟩,
    ⟨S.mkQ, fun δ v => rfl, fun i => ⟨i, fun v hv => ⟨v, hv, rfl⟩⟩⟩,
    Subtype.val_injective, Submodule.mkQ_surjective S, ?_, fun i => ⟨i, fun v hv => hv⟩,
    fun i => ⟨i, fun w hw => ?_⟩⟩
  · show LinearMap.range S.subtype = LinearMap.ker S.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  · obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨v, hv, rfl⟩

end PhiModuleTheory.D
end
end
section

noncomputable section
namespace PhiModuleTheory.D.KernelRowComposition
open ChangeOfWeight.TateRestrictedSeries

variable {A : Type} [CommRing A] (ϖ : A) {B : Type} [CommRing B] [Algebra A B]
  {J P β : Type} (ev : J → P → B) [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]

theorem rows_comp [Fintype β] {a : P → P} {W : P → β → β → B} {K : J × β → J × β → B}
    (hK : ∀ x, IsNull (Ideal.span {algebraMap A B ϖ}) (K x)) (hR : Repr (algebraMap A B ϖ) ev a W K)
    {f : P → β → B} {T : J × β → B} (hT : Rows ϖ ev f T) :
    Rows ϖ ev (fun p b' => ∑ b, W p b' b * f (a p) b) (fun y => pair ϖ T (fun x => K x y)) := by
  refine ⟨AdicSumInterchange.isNull_col_sums (F := fun x y => T x * K x y) (AdicSumInterchange.prod_null hT.1 hK), fun p b' => ?_⟩
  show IsLimSum _ (fun l => pair ϖ T (fun x => K x (l, b')) * ev l p) (∑ b, W p b' b * f (a p) b)
  have hF : IsNull (Ideal.span {algebraMap A B ϖ})
      (fun q : (J × β) × J => T q.1 * (K q.1 (q.2, b') * ev q.2 p)) :=
    AdicPairingComposition.isNull_mul_kernel_mul hT.1 (fun x => AdicSumInterchange.null_slice (hK x) b') (fun l => ev l p)
  have hD := isLimSum_nsum hF
  have hrow : IsLimSum (Ideal.span {algebraMap A B ϖ})
      (fun x => adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun l => T x * (K x (l, b') * ev l p)))
      (adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun q : (J × β) × J => T q.1 * (K q.1 (q.2, b') * ev q.2 p))) :=
    AdicSumInterchange.isLimSum_row_adicSum (F := fun x l => T x * (K x (l, b') * ev l p)) hF hD
  have hcol : IsLimSum (Ideal.span {algebraMap A B ϖ})
      (fun l => adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun x => T x * (K x (l, b') * ev l p)))
      (adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun q : (J × β) × J => T q.1 * (K q.1 (q.2, b') * ev q.2 p))) :=
    AdicSumInterchange.isLimSum_col_adicSum (F := fun x l => T x * (K x (l, b') * ev l p)) hF hD
  have e1 : (fun x => adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun l => T x * (K x (l, b') * ev l p))) =
      fun x : J × β => T x * (W p b' x.2 * ev x.1 (a p)) := funext fun x => by
    rw [nsum_mul_left_of_isNull (NullFamilyRows.null_mul (AdicSumInterchange.null_slice (hK x) b') _),
      nsum_eq_of_isNull_of_isLimSum (NullFamilyRows.null_mul (AdicSumInterchange.null_slice (hK x) b') _) (hR p x.1 x.2 b')]
  rw [e1] at hrow
  have hfin : IsLimSum (Ideal.span {algebraMap A B ϖ})
      (fun q : J × β => T (q.1, q.2) * (W p b' q.2 * ev q.1 (a p))) (∑ b, W p b' b * f (a p) b) :=
    AdicSumInterchange.lim_fin (G := fun j b => T (j, b) * (W p b' b * ev j (a p)))
      (L := fun b => W p b' b * f (a p) b) fun b => by
        have := (hT.2 (a p) b).mul_left (W p b' b)
        convert this using 1
        ext l; ring
  have e2 : (fun l => pair ϖ T (fun x => K x (l, b')) * ev l p) =
      fun l => adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun x => T x * (K x (l, b') * ev l p)) :=
    funext fun l => by
      unfold pair
      rw [mul_comm, ← nsum_mul_left_of_isNull (NullFamilyRows.null_mul hT.1 _)]
      congr 1; ext x; ring
  rw [e2, ← hrow.unique hfin]
  exact hcol

end PhiModuleTheory.D.KernelRowComposition
end
end
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries

namespace KernelNullFamily

theorem ker_null {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B : Type}
    [CommRing B] [Algebra A B] {J : Type} {deg : J → ℕ} {K : Δ → J → J → B}
    (hK : Ker A Δ ϖ 𝔪 B J deg K) (δ : Δ) (x : J) :
    IsNull (Ideal.span {algebraMap A B ϖ}) (K δ x) := fun k =>
  (hK.lev (deg x + k)).subset fun l hl => by
    simp only [Set.mem_ofPred_eq] at hl ⊢
    by_contra h
    apply hl
    have := hK.wt δ x l
    rw [← Ideal.span_singleton_pow] at this
    exact Ideal.pow_le_pow_right (by omega) this

end KernelNullFamily

theorem annK : AnnihilatorProperties := by
  intro A _ Δ _ ϖ 𝔪 B _ _ _ J P β _ deg ev K M ε hK hM hid
  have := hK.cpl
  refine ⟨fun 𝒱 => ?_, fun 𝒱 h𝒱 x hx f r hr hf T hT => ?_, fun δ a W hR 𝒱 𝒱' h𝒱 h𝒱' x hx => ?_⟩
  · refine ⟨{ carrier := AnnihilatorDistributions ϖ ev M ε 𝒱, zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }, rfl, ?_⟩
    · intro x y hx hy f hf T hT
      rw [map_add, NullFamilyRows.pair_add_right ϖ hT.1, hx f hf T hT, hy f hf T hT, add_zero]
    · intro f _ T _
      rw [map_zero]
      exact NullFamilyRows.pair_zero_right ϖ T
    · intro c x hx f hf T hT
      rw [map_smul, NullFamilyRows.pair_smul_right_algebraMap ϖ hT.1, hx f hf T hT, mul_zero]
    · intro r x hr hx f hf T hT
      have := hx f hf T hT
      rw [map_smul, NullFamilyRows.pair_smul_right_algebraMap ϖ hT.1] at this
      exact (mul_eq_zero.mp this).resolve_left hr
  · exact AdicPairingComposition.pair_eq_zero_of_smul_mem_span ϖ ev hid (ε x) 𝒱 h𝒱 (fun g hg T' hT' => hx g hg T' hT') hr hf hT
  · intro f hf T hT
    obtain ⟨r, hr, hrf⟩ := h𝒱' f hf
    have e : ε (M.act δ x) = fun j => pair ϖ (K δ j) (ε x) := funext fun j => hM.act δ x j
    rw [e, AdicPairingComposition.pair_comp ϖ hT.1 (KernelNullFamily.ker_null hK δ) (ε x)]
    exact AdicPairingComposition.pair_eq_zero_of_smul_mem_span ϖ ev hid (ε x) 𝒱 h𝒱 (fun g hg T' hT' => hx g hg T' hT') hr hrf
      (KernelRowComposition.rows_comp ϖ ev (KernelNullFamily.ker_null hK δ) hR hT)

end PhiModuleTheory.D
end
end
section

namespace PhiModuleTheory.D
example : DistributionModuleExists := exists_distributionModule
example : KernelFinitenessDatum := finK
example : KernelFibres := mulK
example : KernelChangeOfCoefficients := mapK
example : KernelEquivariantMap := homK
example : SubQ := subQ
example : SmK := smK
example : ChainK := chainK
example : ImK := imK
example : AnnihilatorProperties := annK
example : DoubleCosetContraction₂ := cosK
example : PtK := ptK
end PhiModuleTheory.D
end
section

noncomputable section
namespace PhiModuleTheory.D.QuotientFiltrationHom
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.AdicSumStrictExactness

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ]

theorem mk_mem_quotient_filtration_iff (M : ProfiniteCoefficientModule A Δ) (N : Submodule A M.X) (hN : IsStableSubmodule₅ M N) (i : ℕ) (v : M.X) :
    (Submodule.Quotient.mk v : (stableQuotientFiltered M N hN).X) ∈ (stableQuotientFiltered M N hN).F i ↔ v ∈ N ⊔ M.F i := by
  rw [← Submodule.comap_map_mkQ]
  rfl

def qHom {M M' : ProfiniteCoefficientModule A Δ} (g : ProfiniteCoefficientModule.Hom M M') (N : Submodule A M.X) (N' : Submodule A M'.X)
    (hN : IsStableSubmodule₅ M N) (hN' : IsStableSubmodule₅ M' N') (h : N ≤ N'.comap g.1) : ProfiniteCoefficientModule.Hom (stableQuotientFiltered M N hN) (stableQuotientFiltered M' N' hN') :=
  ⟨N.mapQ N' g.1 h, fun δ v => by
    induction v using Submodule.Quotient.induction_on with
    | H v =>
      change Submodule.Quotient.mk (g.1 (M.act δ v)) = Submodule.Quotient.mk (M'.act δ (g.1 v))
      rw [g.2.1], fun i => by
    obtain ⟨k, hk⟩ := g.2.2 i
    refine ⟨k, fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨g.1 w, hk w hw, rfl⟩⟩

theorem qHom_mk {M M' : ProfiniteCoefficientModule A Δ} (g : ProfiniteCoefficientModule.Hom M M') (N : Submodule A M.X) (N' : Submodule A M'.X)
    (hN : IsStableSubmodule₅ M N) (hN' : IsStableSubmodule₅ M' N') (h : N ≤ N'.comap g.1) (v : M.X) :
    (qHom g N N' hN hN' h).1 (Submodule.Quotient.mk v) = Submodule.Quotient.mk (g.1 v) := rfl

end

end PhiModuleTheory.D.QuotientFiltrationHom
end
end
section

noncomputable section
namespace PhiModuleTheory.D.QuotientMultiplicationSequence
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.AdicSumStrictExactness PhiModuleTheory.D.QuotientFiltrationHom

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B B' : Type} [CommRing B]
  [Algebra A B] [CommRing B'] [Algebra A B'] (φ : B →ₐ[A] B') (x : A) {J : Type} {deg : J → ℕ}
  {K : Δ → J → J → B} {M M' : ProfiniteCoefficientModule A Δ} {ε : M.X ≃ₗ[A] (J → B)} {ε' : M'.X ≃ₗ[A] (J → B')}

theorem gL_eq (v : M.X) : gL φ ε ε' v = ε'.symm (fun j => φ (ε v j)) := by
  apply ε'.injective
  funext j
  rw [gL_apply, LinearEquiv.apply_symm_apply]

theorem gL_surj (hs : Function.Surjective φ) (w : M'.X) : ∃ v, gL φ ε ε' v = w := by
  choose b hb using fun j => hs (ε' w j)
  refine ⟨ε.symm b, ε'.injective (funext fun j => ?_)⟩
  rw [gL_apply, LinearEquiv.apply_symm_apply, hb]

theorem gL_smul (hx : ∀ b, φ b = 0 ↔ algebraMap A B x ∣ b) (u : M.X) : gL φ ε ε' (x • u) = 0 := by
  apply ε'.injective
  funext j
  rw [gL_apply, smul_coord, map_zero, Pi.zero_apply]
  exact (hx _).2 (dvd_mul_right _ _)

theorem gL_ker (hx : ∀ b, φ b = 0 ↔ algebraMap A B x ∣ b) (v : M.X) (h : gL φ ε ε' v = 0) :
    ∃ c, v = x • c := by
  have h1 : ∀ j, algebraMap A B x ∣ ε v j := fun j => (hx _).1 (by
    have h3 := congrArg (fun z => ε' z j) h
    simp only [gL_apply, map_zero, Pi.zero_apply] at h3
    exact h3)
  choose c hc using h1
  refine ⟨ε.symm c, ε.injective (funext fun j => ?_)⟩
  rw [smul_coord, LinearEquiv.apply_symm_apply, hc j]

theorem gL_lift (hs : Function.Surjective φ) (hM : IsDistributionModule ϖ 𝔪 deg K M ε)
    (hM' : IsDistributionModule ϖ 𝔪 deg (fun δ j l => φ (K δ j l)) M' ε') (i : ℕ) (w : M'.X) (hw : w ∈ M'.F i) :
    ∃ v ∈ M.F i, gL φ ε ε' v = w := by
  have h1 : ∀ j, ∃ b, b ∈ Ideal.span {algebraMap A B ϖ ^ (i - deg j)} ⊔ (𝔪 ^ i).map (algebraMap A B) ∧
      φ b = ε' w j := fun j => by
    have h2 := (hM'.fil i w).1 hw j
    rw [← map_fil φ] at h2
    exact (Ideal.mem_map_iff_of_surjective (φ : B →+* B') hs).1 h2
  choose b hb hφ using h1
  refine ⟨ε.symm b, (hM.fil i _).2 fun j => by simpa using hb j, ε'.injective (funext fun j => ?_)⟩
  rw [gL_apply, LinearEquiv.apply_symm_apply, hφ]

end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B B' : Type} [CommRing B]
  [Algebra A B] [CommRing B'] [Algebra A B'] (φ : B →ₐ[A] B') (x : A) {J : Type} {deg : J → ℕ}
  {K : Δ → J → J → B} {M M' : ProfiniteCoefficientModule A Δ} {ε : M.X ≃ₗ[A] (J → B)} {ε' : M'.X ≃ₗ[A] (J → B')}

theorem shortExact_mul_quotient (N : Submodule A M.X) (N' : Submodule A M'.X) (hN : IsStableSubmodule₅ M N) (hN' : IsStableSubmodule₅ M' N')
    (hK : Ker A Δ ϖ 𝔪 B J deg K) (hs : Function.Surjective φ)
    (hx : ∀ b, φ b = 0 ↔ algebraMap A B x ∣ b)
    (hc : IsAdicComplete (Ideal.span {algebraMap A B' ϖ}) B')
    (hM : IsDistributionModule ϖ 𝔪 deg K M ε) (hM' : IsDistributionModule ϖ 𝔪 deg (fun δ j l => φ (K δ j l)) M' ε')
    (h1 : ∀ y ∈ N, ε'.symm (fun j => φ (ε y j)) ∈ N')
    (h2 : ∀ y' ∈ N', ∃ y ∈ N, ε'.symm (fun j => φ (ε y j)) = y')
    (h3 : ∀ y, x • y ∈ N → y ∈ N) (h4 : ∀ i, ∃ k, ∀ y, x • y ∈ N ⊔ M.F k → y ∈ N ⊔ M.F i) :
    ProfiniteCoefficientModule.IsCokernelOfSmul x (stableQuotientFiltered M N hN) (stableQuotientFiltered M' N' hN') := by
  let g0 : ProfiniteCoefficientModule.Hom M M' := ⟨gL φ ε ε', gL_act_equivariant φ hK hc hM hM', fun i => ⟨i, gL_mem_filtration φ hM hM' i⟩⟩
  have hle : N ≤ N'.comap g0.1 := fun y hy => by
    show gL φ ε ε' y ∈ N'
    rw [gL_eq]
    exact h1 y hy
  refine ⟨qHom g0 N N' hN hN' hle, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    change x • (Submodule.Quotient.mk v : M.X ⧸ N) = x • Submodule.Quotient.mk w at hab
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, ← smul_sub] at hab
    exact (Submodule.Quotient.eq N).2 (h3 _ hab)
  · intro b
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨v, hv⟩ := gL_surj φ hs w
    exact ⟨Submodule.Quotient.mk v, by rw [qHom_mk]; exact congrArg _ hv⟩
  · ext a
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    constructor
    · intro hr
      obtain ⟨b, hb⟩ := LinearMap.mem_range.1 hr
      refine LinearMap.mem_ker.2 ?_
      change Submodule.Quotient.mk (gL φ ε ε' v) = (0 : M'.X ⧸ N')
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      change x • (Submodule.Quotient.mk u : M.X ⧸ N) = Submodule.Quotient.mk v at hb
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hb
      have hb' : gL φ ε ε' (x • u - v) ∈ N' := hle hb
      have e : gL φ ε ε' v = gL φ ε ε' (x • u) - gL φ ε ε' (x • u - v) := by
        rw [LinearMap.map_sub, sub_sub_cancel]
      rw [e, Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero N').2 hb', gL_smul φ x hx,
        Submodule.Quotient.mk_zero, sub_zero]
    · intro h
      have h' : (Submodule.Quotient.mk (g0.1 v) : M'.X ⧸ N') = 0 := LinearMap.mem_ker.1 h
      have hv : gL φ ε ε' v ∈ N' := (Submodule.Quotient.mk_eq_zero N').1 h'
      obtain ⟨y, hy, hyv⟩ := h2 _ hv
      rw [← gL_eq] at hyv
      obtain ⟨c, hc'⟩ := gL_ker φ x hx (v - y) (by rw [LinearMap.map_sub, hyv, sub_self])
      refine LinearMap.mem_range.2 ⟨Submodule.Quotient.mk c, ?_⟩
      change x • (Submodule.Quotient.mk c : M.X ⧸ N) = Submodule.Quotient.mk v
      rw [← Submodule.Quotient.mk_smul, ← hc', Submodule.Quotient.eq, sub_sub_cancel_left]
      exact N.neg_mem hy
  · intro i
    obtain ⟨k, hk⟩ := h4 i
    refine ⟨k, fun a ha => ?_⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    change x • (Submodule.Quotient.mk v : M.X ⧸ N) ∈ (stableQuotientFiltered M N hN).F k at ha
    rw [← Submodule.Quotient.mk_smul, mk_mem_quotient_filtration_iff] at ha
    exact (mk_mem_quotient_filtration_iff M N hN i v).2 (hk v ha)
  · intro i
    refine ⟨i, fun b hb => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hb
    obtain ⟨v, hv, hvw⟩ := gL_lift φ hs hM hM' i w hw
    exact ⟨Submodule.Quotient.mk v, ⟨v, hv, rfl⟩, by rw [qHom_mk]; exact congrArg _ hvw⟩

end

end PhiModuleTheory.D.QuotientMultiplicationSequence
end
end
section

noncomputable section
namespace PhiModuleTheory.D.ArtinReesFiltrationLift
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.AdicSumDivision PhiModuleTheory.D.ArtinReesFiniteQuotient

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] {J : Type} {deg : J → ℕ} {K : Δ → J → J → B} {M : ProfiniteCoefficientModule A Δ} {ε : M.X ≃ₗ[A] (J → B)}

theorem smul_le_F (hD : IsDistributionModule ϖ 𝔪 deg K M ε) (t : ℕ) : (𝔪 ^ t • ⊤ : Submodule A M.X) ≤ M.F t := by
  refine Submodule.smul_le.2 fun r hr x _ => (hD.fil t _).2 fun j => ?_
  rw [e_smul]
  exact Submodule.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr))

theorem F_le (hK : Ker A Δ ϖ 𝔪 B J deg K) (hD : IsDistributionModule ϖ 𝔪 deg K M ε) {a k : ℕ} (hak : a ≤ k) :
    M.F k ≤ fil ε ϖ deg a ⊔ (𝔪 ^ k • ⊤ : Submodule A M.X) := by
  classical
  intro m hm
  have h1 : ∀ j, ∃ u ∈ Ideal.span {algebraMap A B ϖ ^ (k - deg j)}, ∃ w ∈ (𝔪 ^ k).map (algebraMap A B),
      u + w = ε m j := fun j => Submodule.mem_sup.1 ((hD.fil k m).1 hm j)
  choose u hu w hw huw using h1
  have hC : ({j | deg j < a} : Set J).Finite := (hK.lev a).subset fun j (hj : deg j < a) => hj.le
  let s := hC.toFinset
  let wv : M.X := ∑ j ∈ s, ε.symm (Pi.single j (w j))
  have hwv : ∀ j, ε wv j = if j ∈ s then w j else 0 := by
    intro j
    simp only [wv, map_sum, LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.single_apply]
    rw [Finset.sum_ite_eq]
  have hw2 : wv ∈ (𝔪 ^ k • ⊤ : Submodule A M.X) := by
    refine Submodule.sum_mem _ fun j _ => ?_
    have h2 : w j ∈ (𝔪 ^ k • ⊤ : Submodule A B) := by
      rw [Ideal.smul_top_eq_map]; exact hw j
    have h3 := Submodule.mem_map_of_mem (f := ε.symm.toLinearMap ∘ₗ LinearMap.single A (fun _ => B) j) h2
    rw [Submodule.map_smul''] at h3
    exact SetLike.le_def.1 (smul_mono_right (𝔪 ^ k) le_top) h3
  have hw1 : m - wv ∈ fil ε ϖ deg a := by
    intro j
    rw [map_sub, Pi.sub_apply, hwv]
    by_cases hj : deg j < a
    · have hjs : j ∈ s := hC.mem_toFinset.2 hj
      rw [if_pos hjs, ← huw, add_sub_cancel_right]
      refine (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (by omega))) (hu j)
    · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero, Ideal.span_singleton_one]
      trivial
  have := Submodule.add_mem_sup hw1 hw2
  rwa [sub_add_cancel] at this

end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] {J : Type} {deg : J → ℕ} {K : Δ → J → J → B} {M : ProfiniteCoefficientModule A Δ} {ε : M.X ≃ₗ[A] (J → B)}

theorem lift [IsNoetherianRing A] [Module.Finite A B] (hK : Ker A Δ ϖ 𝔪 B J deg K)
    (hD : IsDistributionModule ϖ 𝔪 deg K M ε) (N : Submodule A M.X) (a t : ℕ) :
    ∃ k, ∀ f ∈ fil ε ϖ deg a, f ∈ N ⊔ M.F k → ∃ x ∈ fil ε ϖ deg a, x ∈ M.F t ∧ f - x ∈ N := by
  have := finite_quo ε ϖ deg a (hK.lev a)
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul 𝔪 (N.map (fil ε ϖ deg a).mkQ)
  refine ⟨t + c + a, fun f hf hfN => ?_⟩
  obtain ⟨n, hn, m, hm, rfl⟩ := Submodule.mem_sup.1 hfN
  have hm2 := F_le hK hD (a := a) (k := t + c + a) (by omega) hm
  have hm3 : (fil ε ϖ deg a).mkQ m ∈ (𝔪 ^ (t + c + a) • ⊤ : Submodule A (M.X ⧸ fil ε ϖ deg a)) := by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hm2
    rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hy, zero_add]
    have h4 := Submodule.mem_map_of_mem (f := (fil ε ϖ deg a).mkQ) hz
    rw [Submodule.map_smul''] at h4
    exact SetLike.le_def.1 (smul_mono_right _ le_top) h4
  have hnm : (fil ε ϖ deg a).mkQ n = - (fil ε ϖ deg a).mkQ m := by
    have h5 : (fil ε ϖ deg a).mkQ (n + m) = 0 := (Submodule.Quotient.mk_eq_zero _).2 hf
    rw [map_add] at h5
    exact eq_neg_of_add_eq_zero_left h5
  have hn4 : (fil ε ϖ deg a).mkQ n ∈ (𝔪 ^ (t + c) • ⊤ : Submodule A (M.X ⧸ fil ε ϖ deg a)) ⊓
      N.map (fil ε ϖ deg a).mkQ := by
    refine ⟨?_, Submodule.mem_map_of_mem hn⟩
    rw [hnm]
    refine Submodule.neg_mem _ (SetLike.le_def.1 (Submodule.smul_mono_left ?_) hm3)
    exact Ideal.pow_le_pow_right (by omega)
  rw [hc (t + c) (by omega), Nat.add_sub_cancel] at hn4
  have hn5 := SetLike.le_def.1 (smul_mono_right (𝔪 ^ t) inf_le_right) hn4
  rw [← Submodule.map_smul''] at hn5
  obtain ⟨n₂, hn₂, he⟩ := hn5
  have hn₂N : n₂ ∈ N := Submodule.smul_le_right hn₂
  have hn₂F : n₂ ∈ M.F t := smul_le_F hD t (SetLike.le_def.1 (smul_mono_right _ le_top) hn₂)
  have hdiff : n - n₂ ∈ fil ε ϖ deg a := (Submodule.Quotient.eq _).1 he.symm
  refine ⟨m + n₂, ?_, (M.F t).add_mem (M.anti (by omega : t ≤ t + c + a) hm) hn₂F, ?_⟩
  · have h6 := (fil ε ϖ deg a).sub_mem hf hdiff
    rwa [show n + m - (n - n₂) = m + n₂ by abel] at h6
  · rw [show n + m - (m + n₂) = n - n₂ by abel]
    exact N.sub_mem hn hn₂N

end

end PhiModuleTheory.D.ArtinReesFiltrationLift
end
end
