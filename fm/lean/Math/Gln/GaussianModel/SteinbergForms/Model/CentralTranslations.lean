import Gln.GaussianModel.SteinbergForms.Model.CartanDecomposition
import Gln.GaussianModel.SteinbergForms.Model.PowerDetection

noncomputable section

namespace SteinbergForms
open Matrix NumberField Filter Topology GaussianFoundations.Ideles
open scoped MatrixGroups

variable [Datum]

def ExtendedGroup.scalar : Fˣ →* ExtendedGroup := toGt.comp (Units.map (algebraMap F D').toMonoidHom)

@[simp] theorem ExtendedGroup.val_scalar (a) : (ExtendedGroup.scalar a).1.1 = algebraMap Scal Addr (algebraMap F Scal a) := Alg.of_algebraMap ..

theorem ExtendedGroup.scalar_comm (a) (g : ExtendedGroup) : Commute (ExtendedGroup.scalar a) g := Subtype.ext (Units.ext (by simp [Algebra.commutes]))

theorem ExtendedGroup.exists_reducedNorm_eq_algebraMap (g : ExtendedGroup) : ∃ a : Fˣ, reducedNorm₂ g.1.1 = algebraMap F Scal a := by
  obtain ⟨δ, h, e⟩ := mem_Gt.1 g.2
  exact ⟨Units.map baseReducedNorm δ, by simp [← e]⟩

def Addr.IsScalar (x : Addr) : Prop := ∀ v h, (ℓ : 𝓞 F) ∉ v.asIdeal → ∃ r : v.adicCompletion F, Addr.fin v h x = algebraMap _ _ r

def Addr.IsGlobal (x : Addr) : Prop := ∃ a : F, ∀ v h, (addrLevel : 𝓞 F) ∈ v.asIdeal → Addr.fin v h x = algebraMap _ _ (algebraMap F (v.adicCompletion F) a)

namespace Gd

def scalars : Subgroup Gd := (mk.comp ExtendedGroup.scalar).range

theorem isGlobal {g : ExtendedGroup} (h : mk g ∈ scalars) : Addr.IsGlobal g.1.1 := by
  obtain ⟨a, e⟩ := h
  have k := (mem_unseen.1 ((mk_eq_one (u := (ExtendedGroup.scalar a)⁻¹ * g)).1 (by simp [← e]))).2.2.2
  refine ⟨a, fun v h l => ?_⟩
  rw [← mul_inv_cancel_left (ExtendedGroup.scalar a) g, Subgroup.coe_mul, Units.val_mul, map_mul, k v h l]; simp

theorem exists_scalar {K : Type} [NormedField K] [CharZero K] (s : Split D' Scal K) (u : ∀ x ∈ unseen, ∃ c : K, s.mat x.1 = algebraMap _ _ c) {g : ExtendedGroup}
    (h : ∀ i j (d : i ≠ j), ∃ a ≠ 0, let t := LeafGroup.toTranslationGroup (G.toGc (s.sl (.transvection d a))); mk g * t * (mk g)⁻¹ * t⁻¹ ∈ scalars) :
    ∃ c : K, s.mat g.1.1 = algebraMap _ _ c := by
  refine (mem_range_scalar_of_commute_single fun i j d => ?_).imp fun _ => Eq.symm
  obtain ⟨a, z, b, e⟩ := h i j d
  have m : s.mat (G.toGt (s.sl (.transvection d a))).1.1 = 1 + a • single i j 1 :=
    (s.mat_gl _).trans (by simp; rfl)
  rw [← mk_toGt'] at e
  generalize G.toGt (s.sl (.transvection d a)) = t at e m
  obtain ⟨c, k⟩ := u _ ((mk_eq_one (u := (ExtendedGroup.scalar b)⁻¹ * (g * t * g⁻¹ * t⁻¹))).1 (by simp only [map_mul, map_inv, ← e]; simp))
  obtain ⟨c, k⟩ : ∃ c : K, s.mat (g * t * g⁻¹).1.1 = c • s.mat t.1.1 := by
    rw [show g * t * g⁻¹ = ExtendedGroup.scalar b * ((ExtendedGroup.scalar b)⁻¹ * (g * t * g⁻¹ * t⁻¹)) * t by group]
    generalize (ExtendedGroup.scalar b)⁻¹ * (g * t * g⁻¹ * t⁻¹) = x at k
    exact ⟨s.val (algebraMap F _ b) * c, by simp [k, s.mat_algebraMap, Algebra.smul_def]⟩
  simp only [Subgroup.coe_mul, Units.val_mul, map_mul] at k
  have inv : s.mat g⁻¹.1.1 * s.mat g.1.1 = 1 := by simp [← map_mul]
  obtain rfl : c = 1 := by
    have := congrArg trace k
    rw [trace_mul_cycle, inv, one_mul, trace_smul, m, trace_add, trace_smul, trace_single_eq_of_ne _ _ _ d, smul_zero, add_zero, trace_one] at this
    exact (right_eq_mul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 this
  have k := congrArg (· * s.mat g.1.1) k
  simp only [mul_assoc, inv, mul_one, one_smul] at k
  simp only [m, mul_add, add_mul, mul_one, one_mul, add_right_inj, mul_smul_comm, smul_mul_assoc] at k
  exact (smul_right_injective _ z k).symm

theorem exists_small {K : Type} [NontriviallyNormedField K] (s : Split D' Scal K) {i j} (d : i ≠ j) {p : LeafGroup → Prop} (h : ∀ᶠ t in 𝓝 1, p t) :
    ∃ a ≠ 0, p (G.toGc (s.sl (.transvection d a))) := by
  have c : Continuous fun a : K => (.transvection d a : SL(n, K)) := Continuous.subtype_mk (continuous_const.add <|
    (continuous_id.smul (continuous_const (y := single i j (1 : K)))).congr (g := fun a : K => single i j a) (by simp)) _
  exact ((eventually_mem_nhdsWithin (s := {0}ᶜ)).and (eventually_nhdsWithin_of_eventually_nhds
    (((G.continuous_toGc.comp (s.continuous_sl.comp c)).tendsto' 0 1 (by simp)).eventually h))).exists

theorem isScalar {g : ExtendedGroup} (h : ∀ᶠ t in 𝓝 (1 : LeafGroup), realFactor.proj t = 1 → mk g * LeafGroup.toTranslationGroup t * (mk g)⁻¹ * (LeafGroup.toTranslationGroup t)⁻¹ ∈ scalars) :
    Addr.IsScalar g.1.1 := fun v k l => by
  obtain ⟨ρ⟩ := nonempty_algEquiv D' l
  have : CharZero (v.adicCompletion F) := charZero_of_injective_algebraMap (algebraMap F _).injective
  let s := Split.ofAlgEquiv k ρ
  refine (exists_scalar s (g := g) (fun x m => ((mem_unseen.1 m).2.2.1 v k l).imp fun c e => by simp [s, e]) fun i j d => ?_).imp
    fun c e => ρ.injective (by simpa [s] using e)
  obtain ⟨a, z, e⟩ := exists_small s d h
  refine ⟨a, z, e (ArchimedeanGroup.toReal_eq_one.2 fun w => ?_)⟩
  rw [show G.realPart (s.sl (.transvection d a)) w = 1 from Subtype.ext <| show (realSplit D' lams w).mat (1 + s.single _) = 1 by
    rw [map_add, ((Split.isAt_ofAlgEquiv k ρ).apart_real w).symm.mat_single]; simp]
  exact one_mem _

def real : realFactor.R →* Gd := LeafGroup.toTranslationGroup.comp realFactor.incl.toMonoidHom

theorem real_apply (r) : real r = LeafGroup.toTranslationGroup (realFactor.incl r) := rfl
theorem real_injective : Function.Injective real := LeafGroup.isOpenEmbedding_groupInclusion.injective.comp (Function.LeftInverse.injective realFactor.proj_incl)

theorem exists_real (g : Gd) : ∃ (z : ExtendedGroup) (r : _), (∀ w, ∃ c : ℂ, realMat z.1.1 w = algebraMap _ _ c) ∧ mk z * real r = g := by
  obtain ⟨g, rfl⟩ := mk_surjective g
  choose c e using fun w => IsAlgClosed.exists_pow_nat_eq (realMat g.1.1 w).det (Fintype.card_pos (α := Fin n))
  have one (w) : realMat g.1.1 w * realMat g⁻¹.1.1 w = 1 := by rw [← Pi.mul_apply, ← map_mul]; simp
  let r : ArchimedeanGroup := fun w => ⟨c w • realMat g⁻¹.1.1 w, by rw [det_smul, e, ← det_mul, one, det_one]⟩
  refine ⟨g * G.toGt (G.real r), (ArchimedeanGroup.toReal r)⁻¹, fun w => ⟨c w, ?_⟩, by simp [real_apply]⟩
  have : realMat (G.real r).1.1 w = c w • realMat g⁻¹.1.1 w := congr(($(G.realPart_real (B := D') (S := lams) r) w).1)
  rw [Subgroup.coe_mul, Units.val_mul, map_mul, Pi.mul_apply, G.val_toGt, this, mul_smul_comm, one, Algebra.algebraMap_eq_smul_one]

theorem commute_real {z : ExtendedGroup} (h : ∀ w, ∃ c : ℂ, realMat z.1.1 w = algebraMap _ _ c) (r) : Commute (mk z) (real r) := by
  obtain ⟨r, rfl⟩ := ArchimedeanGroup.toReal_surjective r
  refine Commute.map (y := G.toGt (G.real r)) (Subtype.ext (Units.ext (Addr.ext_real (funext fun w => ?_) (by simp)))) mk
  obtain ⟨c, e⟩ := h w
  simp [e, Algebra.commutes]

theorem real_eq_one {r : realFactor.R} (h : ∀ᶠ x in 𝓝 1, r * x * r⁻¹ = x) : r = 1 := by
  classical
  obtain ⟨g, rfl⟩ := ArchimedeanGroup.toReal_surjective r
  refine ArchimedeanGroup.toReal_eq_one.2 fun w => ?_
  obtain ⟨c, e⟩ := exists_scalar (realSplit D' lams w) (g := G.toGt (G.real g)) (fun x m =>
    (Matrix.SpecialLinearGroup.mem_center_iff.1 (((G.mem_unseen (g := ⟨x, (mem_unseen.1 m).2.1⟩)).1 m).1 w)).imp fun _ e => e.2.symm) fun i j d =>
      (exists_small (realSplit D' lams w) d (((map_continuous realFactor.proj).tendsto' 1 1 (map_one _)).eventually h)).imp fun a => .imp_right fun e => by
        rw [← G.real_mulSingle] at e ⊢
        convert one_mem scalars
        exact mul_inv_eq_one.2 (by simpa [real_apply] using congrArg real e)
  have e : (g w).1 = algebraMap ℂ _ c := congr(($(G.realPart_real (B := D') (S := lams) g) w).1).symm.trans e
  exact Subgroup.mem_center_iff.2 fun y => Subtype.ext (by simp [e, Algebra.commutes])

theorem exists_proj : ∃ π : Gd →* realFactor.R, ∀ g r, π g = r ↔ ∀ x, g * real x * g⁻¹ = real (r * x * r⁻¹) := by
  have (g : Gd) : ∃ r, ∀ x, g * real x * g⁻¹ = real (r * x * r⁻¹) := by
    obtain ⟨z, r, h, rfl⟩ := exists_real g
    exact ⟨r, fun x => by rw [← (commute_real h (r * x * r⁻¹)).mul_inv_cancel]; simp [mul_assoc]⟩
  choose π h using this
  have k (g r) : π g = r ↔ ∀ x, g * real x * g⁻¹ = real (r * x * r⁻¹) := by
    refine ⟨fun e => e ▸ h g, fun e => inv_mul_eq_one.1 (real_eq_one (.of_forall fun x => ?_))⟩
    simpa [mul_assoc] using congrArg ((π g)⁻¹ * · * π g) (real_injective ((e x).symm.trans (h g x)))
  refine ⟨.mk' π fun a b => (k ..).2 fun x => ?_, k⟩
  rw [show a * b * real x * (a * b)⁻¹ = a * (b * real x * b⁻¹) * a⁻¹ by group, h b, h a]; congr 1; group

def proj : Gd →* realFactor.R := exists_proj.choose

theorem proj_eq_iff {g r} : proj g = r ↔ ∀ x, g * real x * g⁻¹ = real (r * x * r⁻¹) := exists_proj.choose_spec g r

@[simp] theorem proj_groupInclusion (g) : proj (LeafGroup.toTranslationGroup g) = realFactor.proj g := proj_eq_iff.2 fun x => by
  rw [real_apply, real_apply, ← realFactor.conj_incl]; simp

@[simp] theorem proj_real (r) : proj (real r) = r := by simp [real_apply]

theorem continuous_proj : Continuous proj := continuous_of_continuousAt_one proj <| by
  rw [← map_one LeafGroup.toTranslationGroup, ← LeafGroup.isOpenEmbedding_groupInclusion.continuousAt_iff]
  simpa [Function.comp_def] using (map_continuous realFactor.proj).continuousAt

theorem mem_scalars {N : Subgroup Gd} (le : scalars ≤ N)
    (h : ∀ g : G, LeafGroup.toTranslationGroup (G.toGc g) ∈ N → realFactor.proj (G.toGc g) = 1 → Addr.IsScalar g.1.1 → Addr.IsGlobal g.1.1) {z : ExtendedGroup} (m : mk z ∈ N)
    (r : proj (mk z) = 1) (s : Addr.IsScalar z.1.1) : mk z ∈ scalars := by
  let M : Submonoid ExtendedGroup := ⟨⟨{z | mk z ∈ N ⊓ proj.ker ∧ Addr.IsScalar z.1.1}, fun a b => ⟨by simpa only [map_mul] using mul_mem a.1 b.1, fun v k l =>
    let ⟨x, e⟩ := a.2 v k l; let ⟨y, f⟩ := b.2 v k l; ⟨x * y, by simp [e, f]⟩⟩⟩, by simp, fun _ _ _ => ⟨1, by simp⟩⟩
  have scalar (a) : ExtendedGroup.scalar a ∈ M := ⟨⟨le ⟨a, rfl⟩, proj_eq_iff.2 fun x => by
    obtain ⟨g, e⟩ := mk_surjective (real x); simpa [e] using ((ExtendedGroup.scalar_comm a g).map mk).mul_inv_cancel⟩, fun v _ _ => ⟨algebraMap F _ a, by simp⟩⟩
  obtain ⟨v, q⟩ := exists_addrPlace
  have l := ell_notMem_of_addrLevel q
  have k := notMem_excludedPlaces l
  have root {z} (m : z ∈ M) (e : reducedNorm₂ z.1.1 = 1) : ∃ a : F, a ^ n = 1 ∧
      ∀ v h, (addrLevel : 𝓞 F) ∈ v.asIdeal → Addr.fin v h z.1.1 = algebraMap _ _ (algebraMap F (v.adicCompletion F) a) :=
    (h ⟨z.1, mem_G.2 e⟩ m.1.1 ((proj_groupInclusion _).symm.trans m.1.2) m.2).imp fun a f =>
      ⟨(algebraMap F (v.adicCompletion F)).injective (by simpa [e] using congrArg reducedNorm₂ (f v k q).symm), f⟩
  have key (j) (d : j ∣ n) : ∀ z ∈ M, (∃ b : Fˣ, reducedNorm₂ (z ^ j * ExtendedGroup.scalar b).1.1 = 1) → ∃ b : Fˣ, reducedNorm₂ (z * ExtendedGroup.scalar b).1.1 = 1 := by
    induction j using induction_on_primes with
    | zero => exact (n_ne_zero (zero_dvd_iff.1 d)).elim
    | one => simp
    | prime_mul p j prime ih =>
      rintro z m ⟨b, e⟩
      refine ih (dvd_of_mul_left_dvd d) z m ?_
      rw [pow_mul'] at e
      replace m := M.pow_mem m j
      generalize z ^ j = z at e m
      obtain ⟨ζ, one, f⟩ := root (M.mul_mem (M.pow_mem m p) (scalar b)) e
      have pow (v k) (q : (addrLevel : 𝓞 F) ∈ v.asIdeal) {x : v.adicCompletion F} (r : Addr.fin v k z.1.1 = algebraMap _ _ x) : x ^ p = algebraMap F _ (ζ / b) := by
        rw [map_div₀, eq_div_iff (by simp)]
        exact (algebraMap _ (Alg D' (v.adicCompletion F))).injective (by simpa [r] using f v k q)
      obtain ⟨c, r⟩ := detectsPowers p (Nat.mem_primeFactors.2 ⟨prime, dvd_of_mul_right_dvd d, n_ne_zero⟩) (ζ / b)
        (fun v l => (m.2 v (notMem_excludedPlaces l) l).imp fun x r => (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) n_ne_zero).1 <| by
          have := congrArg (Away.fin v (notMem_excludedPlaces l)) e
          rw [← Addr.reducedNorm_finiteComponent] at this
          rw [← norm_pow, ← norm_pow, ← map_pow, div_pow, one, pow_right_comm, one_div, map_inv₀]
          exact congrArg norm (eq_inv_of_mul_eq_one_left (by simpa [r] using this)))
        fun v q => (m.2 v (notMem_excludedPlaces (ell_notMem_of_addrLevel q)) (ell_notMem_of_addrLevel q)).imp fun _ => pow v _ q
      obtain ⟨a, nrm⟩ := ExtendedGroup.exists_reducedNorm_eq_algebraMap z
      obtain ⟨x, s⟩ := m.2 v k l
      obtain ⟨i, d⟩ := dvd_of_mul_right_dvd d
      have : c ^ n = a := (algebraMap F (v.adicCompletion F)).injective <| by
        rw [show algebraMap F _ a = x ^ n by simpa [nrm] using congrArg reducedNorm₂ s, d, pow_mul, pow_mul, pow v k q s, r, map_pow]
      have z : c ≠ 0 := fun z => a.ne_zero (by simpa [z] using this.symm)
      exact ⟨(.mk0 c z)⁻¹, by simp [-map_inv, -map_inv₀, nrm, ← this, ← mul_pow, ← map_mul (algebraMap F Scal), z]⟩
  obtain ⟨a, nrm⟩ := ExtendedGroup.exists_reducedNorm_eq_algebraMap z
  obtain ⟨b, e⟩ := key n dvd_rfl z ⟨⟨m, r⟩, s⟩ ⟨a⁻¹, by simp [-map_inv, -map_inv₀, nrm, ← mul_pow, ← map_mul (algebraMap F Scal)]⟩
  have m := M.mul_mem (x := z) ⟨⟨m, r⟩, s⟩ (scalar b)
  rw [← mul_mem_cancel_right (H := scalars) (show mk (ExtendedGroup.scalar b) ∈ scalars from ⟨b, rfl⟩), ← map_mul]
  generalize z * ExtendedGroup.scalar b = z at m e
  obtain ⟨ζ, one, f⟩ := root m e
  lift ζ to Fˣ using IsUnit.of_pow_eq_one one n_ne_zero
  replace m := M.mul_mem m (scalar ζ⁻¹)
  let g : G := ⟨(z * ExtendedGroup.scalar ζ⁻¹).1, mem_G.2 (by simp [e, -map_inv, ← map_pow, one])⟩
  refine ⟨ζ, (mul_inv_eq_one.1 ?_).symm⟩
  simpa only [map_mul, map_inv, MonoidHom.comp_apply] using (mk_eq_one (u := z * ExtendedGroup.scalar ζ⁻¹)).2 ((G.mem_unseen (g := g)).2
    ⟨ArchimedeanGroup.toReal_eq_one.1 ((proj_groupInclusion (G.toGc g)).symm.trans m.1.2), m.2, fun v k q => by
      simp only [g, Subgroup.coe_mul, Units.val_mul, map_mul, f v k q, ExtendedGroup.val_scalar, Addr.fin_algebraMap, Away.fin_algebraMap]
      rw [← map_mul, ← map_mul]; simp⟩)

end Gd
end SteinbergForms
