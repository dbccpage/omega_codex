import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.FiniteLengthModules
import Gln.GaussianModel.QuaternionForms.Disc.Comparison.SaturatedLimits

noncomputable section
namespace FormsAsCovers.Rate
open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound GenericFibreTheory.Rational
open scoped ENNReal

variable {K : Type} [OpField K]

section
variable {L M N : Type} [AddCommGroup L] [Module Kᵐᵒᵖ L] [IsLat K L] [AddCommGroup M] [Module Kᵐᵒᵖ M] [AddCommGroup N] [Module Kᵐᵒᵖ N] {ε : ℝ≥0∞}

theorem exists_fg (Y : Submodule Kᵐᵒᵖ L) (p : ε ≠ 0) : ∃ P ≤ Y, Saturated P ∧ Rk Y P ≤ ε :=
  (Rk.exists_fg_near (ne_top_of_le_ne_top (Rk_ne_top (X := ⊤) Module.Finite.fg_top ⊥) (Rk.mono_left (le_top (a := Y)))) p).imp
    fun _ ⟨a, b, c⟩ => ⟨a, saturated_iff_fg.2 b, by simpa using c.le⟩

theorem Rk_le_of_free {Y : Submodule Kᵐᵒᵖ M} {r} (h : ∀ (n : ℕ) (f : (Fin n → K) →ₗ[Kᵐᵒᵖ] M) (δ : ℕ → ℝ≥0∞), (∀ i, δ i ≠ 0) → Rk ⊤ (Y.comap f) ≤ r + ∑' i, δ i) :
    Rk ⊤ Y ≤ r := Rk.le_of_fg fun Z _ g => ENNReal.le_of_forall_pos_le_add fun ε p _ => by
  have := Module.Finite.iff_fg.2 g
  obtain ⟨n, f, o⟩ := (Bezout.eventually_surjective (A := K) (M := Z)).exists
  obtain ⟨δ, pos, lt⟩ := ENNReal.exists_pos_sum_of_countable' (ε := ε) (by simpa using p.ne') ℕ
  rw [show Z = (Z.subtype ∘ₗ f).range by simp [LinearMap.range_comp, f.range_eq_top.2 o], Rk.range_left]
  grw [h _ _ δ fun i => (pos i).ne', lt]

theorem Rk_iInf (Y : ℕ → Submodule Kᵐᵒᵖ M) : Rk ⊤ (⨅ n, Y n) ≤ ⨆ n, Rk ⊤ ((Finset.range n).inf Y) := Rk_le_of_free fun _ f δ pos => by
  choose P le sat near using fun n => exists_fg ((Y n).comap f) (pos n)
  have := DiscComparison.rk_iInf (Y := fun n => (Finset.range n).inf P) fun n => by rw [Finset.inf_eq_iInf]; exact .iInf fun i => .iInf fun _ => sat i
  refine le_trans (Rk.anti_right ?_) (this.trans (ENNReal.tsum_le_of_sum_range_le fun n => ?_))
  · rw [Submodule.comap_iInf]; exact le_iInf fun n => iInf_le_of_le (n + 1) ((Finset.inf_le (by simp)).trans (le n))
  rw [Rk.sum_chain fun _ _ l => Finset.inf_mono (Finset.range_mono l)]
  refine (Rk.triangle ⊤ (((Finset.range n).inf Y).comap f) _).trans (add_le_add (le_iSup_of_le n (Rk.comap_le f ⊤ _)) ?_)
  exact (Rk.finsetInf_le ..).trans ((Finset.sum_le_sum fun i m => (Rk.mono_left (Submodule.comap_mono (Finset.inf_le m))).trans (near i)).trans (ENNReal.sum_le_tsum _))

theorem exists_near_lift (f : N →ₗ[Kᵐᵒᵖ] M) (g : L →ₗ[Kᵐᵒᵖ] M) (p : ε ≠ 0) : ∃ y : L →ₗ[Kᵐᵒᵖ] N, Rk ⊤ (g - f ∘ₗ y).ker ≤ Rk ⊤ f.range + ε := by
  obtain ⟨P, le, sat, near⟩ := exists_fg (f.range.comap g) p
  obtain ⟨X, c, -⟩ := sat.exists_isCompl
  obtain ⟨π, e⟩ : ∃ π : L →ₗ[Kᵐᵒᵖ] P, ∀ x : P, π x = x := let f := Submodule.isComplEquivProj P ⟨X, c.symm⟩; ⟨f.1, f.2⟩
  obtain ⟨y, h⟩ := Module.projective_lifting_property f.rangeRestrict (g.restrict le ∘ₗ π) f.surjective_rangeRestrict
  refine ⟨y, le_trans (Rk.anti_right fun x m => ?_) ((Rk.triangle ⊤ _ P).trans (add_le_add (Rk.comap_le g ⊤ _) near))⟩
  exact sub_eq_zero.2 (congr($h x |>.1).trans congr(g $(e ⟨x, m⟩).1)).symm

end

instance instBigLengthMulOpposite : BigLength Kᵐᵒᵖ where
  elen M := Rk (⊤ : Submodule Kᵐᵒᵖ M) ⊥
  elength_zero z := have := ModuleCat.subsingleton_of_isZero z; Rk.eq_zero (Subsingleton.elim ..).le
  elength_add S h := by
    rw [← Rk.range_add_ker S.g.hom, add_comm, LinearMap.range_eq_top.2 h.moduleCat_surjective_g, ← h.exact.moduleCat_range_eq_ker, Rk.range_left,
      Submodule.comap_bot, LinearMap.ker_eq_bot.2 h.moduleCat_injective_f]
  elength_le_iSup_fg _ := Rk.le_of_fg fun Z _ g => le_iSup₂_of_le Z g (Rk.top_bot_subtype Z).ge
  elength_pi_le M := by
    have := Rk_iInf fun n => (LinearMap.proj (R := Kᵐᵒᵖ) (φ := fun n => M n) n).ker
    rw [LinearMap.iInf_ker_proj] at this
    refine this.trans (iSup_le fun n => ?_)
    exact (Rk.finsetInf_le ..).trans ((Finset.sum_le_sum fun i _ => (Rk.range_left _ ⊥).ge.trans (Rk.mono_left le_top)).trans (ENNReal.sum_le_tsum _))
  elength_le_iSup_quot M N anti z := le_trans (by rw [z]) ((Rk_iInf N).trans (iSup_mono fun n =>
    (Rk.anti_right (Finset.le_inf fun _ m => anti (Finset.mem_range_le m))).trans (Rk.top_bot_quotient _).ge))
  elength_limOne_le M f := by
    simp only [Gauge.top_bot_quotient]
    refine Rk_le_of_free fun m φ δ pos => ?_
    choose lift near using fun n (g : (Fin m → K) →ₗ[Kᵐᵒᵖ] M n) => exists_near_lift (f n) (g - .proj (φ := fun n => M n) n ∘ₗ φ) (pos n)
    let y : ∀ n, (Fin m → K) →ₗ[Kᵐᵒᵖ] M n := Nat.rec 0 lift
    rw [← ENNReal.tsum_add]
    refine le_trans (Rk.anti_right fun x h => ⟨(y · x), funext fun n => ?_⟩) ((Rk_iInf _).trans (iSup_le fun n =>
      (Rk.finsetInf_le ..).trans ((Finset.sum_le_sum fun i _ => near i (y i)).trans (ENNReal.sum_le_tsum _))))
    exact sub_eq_zero.1 ((sub_right_comm ..).trans ((Submodule.mem_iInf _).1 h n))

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {M N : ModuleCat.{0} Kᵐᵒᵖ}

theorem elen_kernel_eq_Rk (f : M ⟶ N) : elen (kernel f) = Rk f.hom.ker ⊥ := (Rk.congr (ModuleCat.kernelIsoKer f).toLinearEquiv).trans (Rk.top_bot_subtype _)

theorem elen_cokernel_eq_Rk (f : M ⟶ N) : elen (cokernel f) = Rk ⊤ f.hom.range :=
  (Rk.congr (ModuleCat.cokernelIsoRangeQuotient f).toLinearEquiv).trans (Rk.top_bot_quotient _)

theorem mono_toQuot (f : M ⟶ N) : Mono ((toQuot _).map f) ↔ Rk f.hom.ker ⊥ = 0 :=
  elen_kernel_eq_Rk f ▸ ObjectProperty.SerreClassLocalization.mono_map_iff (toQuot _) (BigLength.null Kᵐᵒᵖ) f

theorem epi_toQuot (f : M ⟶ N) : Epi ((toQuot _).map f) ↔ Rk ⊤ f.hom.range = 0 :=
  elen_cokernel_eq_Rk f ▸ ObjectProperty.SerreClassLocalization.epi_map_iff (toQuot _) (BigLength.null Kᵐᵒᵖ) f

theorem exists_preimage [IsLat K N] (φ : (toQuot _).obj M ⟶ (toQuot _).obj N) : ∃ f, (toQuot _).map f = φ := by
  obtain ⟨Z, f, s, _, e⟩ := exists_fraction φ
  have bij : Function.Bijective ((Rk.closure ⊥).mkQ ∘ₗ s.hom) := by
    rw [Function.Bijective, ← LinearMap.ker_eq_bot, ← LinearMap.range_eq_top, LinearMap.ker_comp, LinearMap.range_comp, Submodule.ker_mkQ,
      Submodule.map_mkQ_eq_top, ← Rk.closure_comap, sup_comm]
    exact ⟨bot_unique (saturated_bot (by simpa using (mono_toQuot s).1 inferInstance)), top_unique (Saturated.sup_of_field (Rk.closed_closure ⊥)
      (Submodule.fg_range _) (le_zero_iff.1 ((Rk.anti_right le_sup_left).trans ((epi_toQuot s).1 inferInstance).le)))⟩
  obtain ⟨r, h⟩ : ∃ r, s ≫ r = 𝟙 _ :=
    ⟨ModuleCat.ofHom ((LinearEquiv.ofBijective _ bij).symm.toLinearMap ∘ₗ (Rk.closure ⊥).mkQ), by ext x; exact (LinearEquiv.ofBijective _ bij).symm_apply_apply x⟩
  exact ⟨f ≫ r, by rw [Functor.map_comp, ← e, Category.assoc, ← Functor.map_comp, h]; simp⟩

variable (K ι) in
abbrev columns : ModuleCat.{0} Kᵐᵒᵖ := .of _ (ι → K)

theorem elen_columns_eq_card : elen (columns K ι) = Fintype.card ι := Rk_top_pi

variable (K ι) in
def free : Spaces Kᵐᵒᵖ := ⟨(toQuot _).obj (columns K ι), elen_columns_eq_card.trans_ne (by simp)⟩

@[simp] theorem len_free : len (free K ι) = Fintype.card ι := (congrArg ENNReal.toReal elen_columns_eq_card).trans (by simp)

abbrev linear (a : Matrix κ ι K) : columns K ι ⟶ columns K κ := ModuleCat.ofHom (Mx.lin a)

def mat : Matrix κ ι K →+ (free K ι ⟶ free K κ) := .mk' (fun a => ObjectProperty.homMk ((toQuot _).map (linear a) :)) fun a b =>
  have : linear (a + b) = linear a + linear b := ModuleCat.hom_ext (LinearMap.ext (Matrix.add_mulVec a b))
  ObjectProperty.hom_ext _ ((congrArg (toQuot _).map this).trans (toQuot _).map_add :)

@[reassoc] theorem mat_comp (a : Matrix κ ι K) (b : Matrix μ κ K) : mat a ≫ mat b = mat (b * a) :=
  have : linear (b * a) = linear a ≫ linear b := ModuleCat.hom_ext (Mx.lin_mul b a)
  ObjectProperty.hom_ext _ (((congrArg (toQuot _).map this).trans ((toQuot _).map_comp ..)).symm :)

@[simp] theorem mat_one [DecidableEq ι] : mat (1 : Matrix ι ι K) = 𝟙 _ :=
  have : linear (1 : Matrix ι ι K) = 𝟙 _ := ModuleCat.hom_ext (LinearMap.ext Matrix.one_mulVec)
  ObjectProperty.hom_ext _ ((congrArg (toQuot _).map this).trans ((toQuot _).map_id _) :)

theorem mat_surjective : Function.Surjective (mat : Matrix κ ι K → _) := fun φ => by
  classical
  obtain ⟨f, e⟩ := exists_preimage (M := columns K ι) (N := columns K κ) φ.hom
  suffices linear (.of fun i j => f (Pi.single j 1) i) = f from ⟨_, ObjectProperty.hom_ext _ ((congrArg (toQuot _).map this).trans e :)⟩
  refine ModuleCat.hom_ext (LinearMap.pi_ext fun j c => ?_)
  have := f.hom.map_smul (MulOpposite.op c) (Pi.single j 1)
  rw [← Pi.single_smul', op_smul_eq_mul, one_mul] at this
  rw [this]; ext; simp

theorem rank_mat (a : Matrix κ ι K) : rank (mat a) = Mx.rk a := by
  have h : isoError (mat a) = (elen (kernel (linear a))).toReal + (elen (cokernel (linear a))).toReal := (isoError_toQuot (linear a) (free K ι).2 (free K κ).2 :)
  have l (ι : Type) [Fintype ι] : len (free K ι) = (Rk (⊤ : Submodule Kᵐᵒᵖ (ι → K)) ⊥).toReal := by simp
  have x := len_kernel (mat a); have y := len_cokernel (mat a)
  rw [l, ← Rk.range_add_ker (Mx.lin a), ENNReal.toReal_add (by simp) (by simp)] at x
  rw [l, ← Rk.add_of_le (Y := (Mx.lin a).range) le_top bot_le, ENNReal.toReal_add (by simp) (by simp)] at y
  rw [isoError, elen_kernel_eq_Rk, elen_cokernel_eq_Rk, ModuleCat.hom_ofHom] at h
  change _ = (Rk (Mx.lin a).range ⊥).toReal
  linarith

theorem mat_injective : Function.Injective (mat : Matrix κ ι K → _) :=
  (injective_iff_map_eq_zero _).2 fun a z => Mx.rk_eq_zero.1 (by rw [← rank_mat, z]; simp)

theorem exists_retraction {X : Spaces Kᵐᵒᵖ} (φ : X ⟶ free K ι) [Mono φ] : ∃ p, φ ≫ p = 𝟙 _ := by
  have mono : Mono φ.hom := (isFinite Kᵐᵒᵖ).ι.map_mono φ
  suffices ∀ Z (ψ : Z ⟶ (toQuot _).obj (columns K ι)), Mono ψ → ∃ p, ψ ≫ p = 𝟙 _ from
    let ⟨p, e⟩ := this _ φ.hom mono; ⟨ObjectProperty.homMk p, ObjectProperty.hom_ext _ e⟩
  refine toQuot_surjective.forall.2 fun M ψ mono => ?_
  obtain ⟨f, rfl⟩ := exists_preimage (N := columns K ι) ψ
  obtain ⟨Y, c, -⟩ := Saturated.exists_isCompl (Rk.closed_closure f.hom.range)
  obtain ⟨π, e⟩ := Submodule.isComplEquivProj _ ⟨Y, c.symm⟩
  have eq : (Rk.closure f.hom.range).subtype ∘ₗ (f ≫ ModuleCat.ofHom π).hom = f.hom := LinearMap.ext fun x => congr($(e ⟨_, Rk.le_closure _ ⟨x, rfl⟩⟩).1)
  have := (mono_toQuot (f ≫ ModuleCat.ofHom π)).2 (by rw [← LinearMap.ker_comp_of_ker_eq_bot _ (Submodule.ker_subtype _), eq]; exact (mono_toQuot f).1 mono)
  have := (epi_toQuot (f ≫ ModuleCat.ofHom π)).2 (by rw [← Rk.map_eq (Submodule.injective_subtype _), ← LinearMap.range_comp, eq]; simp)
  have := isIso_of_mono_of_epi ((toQuot _).map (f ≫ ModuleCat.ofHom π))
  exact ⟨(toQuot _).map (ModuleCat.ofHom π) ≫ inv ((toQuot _).map (f ≫ ModuleCat.ofHom π)), by rw [← Functor.map_comp_assoc, IsIso.hom_inv_id]⟩

end FormsAsCovers.Rate
