import Gln.GaussianModel.SteinbergForms.Definite.Defs
import Gln.GaussianModel.SteinbergForms.Crossing.ModelClasses
import Gln.GaussianModel.SteinbergForms.Crossing.Eigenform.TracePreservingTranslate

noncomputable section
namespace SteinbergForms.Definite.Far
open GaussianFoundations.Ideles Finset Filter Topology MeasureTheory ComplexConjugate IsLattice Crossing
variable [Datum] {p : ℕ} [Fact p.Prime] {P : SplitPrime D p} {a : Place F → ℂ} {φ ψ : (Full D)ˣ → ℂ} {h h' : (Full D)ˣ} {U : Wide}

def corr (φ ψ : (Full D)ˣ → ℂ) (h h' : (Full D)ˣ) : ℂ := ∫ x, conj (φ (x.1 * h)) * ψ (x.1 * h') ∂prob (NormOneGroup.of (B := D) FullAdeleRing)

theorem integrable_prob {f : NormOneGroup D FullAdeleRing → ℂ} (c : Continuous f) : Integrable f (prob (NormOneGroup.of (B := D) FullAdeleRing)) :=
  (c.continuousOn.integrableOn_compact (μ := volume) (exists_domain (NormOneGroup.of (B := D) FullAdeleRing)).choose_spec.2.1 |>.mono_set subset_closure).integrable.smul_measure
    (ENNReal.inv_ne_top.2 ((isFundamentalDomain _).measure_ne_zero (NeZero.ne _)))

theorem integrable_conj_mul_translate (c : Continuous φ) (d : Continuous ψ) (h h') : Integrable (fun x => conj (φ (x.1 * h)) * ψ (x.1 * h')) (prob (NormOneGroup.of (B := D) FullAdeleRing)) :=
  integrable_prob (by fun_prop)

theorem formMeanProduct_self_re_pos (c : Continuous φ) (left : ∀ δ g, φ (Alg.unitOf FullAdeleRing δ * g) = φ g) {x : NormOneGroup D FullAdeleRing} (ne : φ (x * h) ≠ 0) : 0 < (corr φ φ h h).re := by
  have i := (integrable_conj_mul_translate c c h h).re
  refine lt_of_lt_of_eq ?_ (integral_re (integrable_conj_mul_translate c c h h))
  simp only [Complex.conj_mul', RCLike.re_to_complex, ← Complex.ofReal_pow, Complex.ofReal_re] at i ⊢
  have o : IsOpen (Function.support fun x : NormOneGroup D FullAdeleRing => ‖φ (x * h)‖ ^ 2) := Continuous.isOpen_support (by fun_prop)
  rw [integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) i, pos_iff_ne_zero]
  refine fun z => o.measure_ne_zero volume ⟨x, by simpa⟩ ((isFundamentalDomain (NormOneGroup.of (B := D) FullAdeleRing)).measure_zero_of_invariant _ ?_ ?_)
  · rintro ⟨_, γ, rfl⟩; ext y
    simp only [Set.mem_smul_set_iff_inv_smul_mem, Subgroup.smul_def, Subgroup.coe_inv, ← map_inv, smul_eq_mul, Function.mem_support, Subgroup.coe_mul, Γ.val_normOneGroup_of, mul_assoc, left]
  · rw [prob, Measure.smul_apply, Measure.restrict_apply o.measurableSet] at z
    exact (mul_eq_zero.1 z).resolve_left fun e => IsProbabilityMeasure.ne_zero (prob (NormOneGroup.of (B := D) FullAdeleRing)) (by rw [prob, e, zero_smul])

section
variable {a' : Place F → ℂ} (f : IsForm a φ) (f' : IsForm a' ψ)
include f f'

theorem formMeanProduct_mul_left (g : NormOneGroup D FullAdeleRing) (h h') : corr φ ψ (g * h) (g * h') = corr φ ψ h h' := by
  simpa [corr, mul_assoc] using Periodic.integral_mul_right (d := NormOneGroup.of (B := D) FullAdeleRing) (f := fun x => conj (φ (x.1 * h)) * ψ (x.1 * h'))
    (fun γ x => by simp [mul_assoc, f.left, f'.left]) g

theorem formMeanProduct_unitOf_mul (δ h h') : corr φ ψ (Alg.unitOf FullAdeleRing δ * h) (Alg.unitOf FullAdeleRing δ * h') = corr φ ψ h h' := by
  let d := NormOneGroup.of (B := D) FullAdeleRing
  let c := G.conj (Alg.unitOf FullAdeleRing δ)
  let u (x : NormOneGroup D FullAdeleRing) := conj (φ (x.1 * (Alg.unitOf FullAdeleRing δ * h))) * ψ (x.1 * (Alg.unitOf FullAdeleRing δ * h'))
  have pres : MeasurePreserving c := G.measurePreserving_conj _
  have e (γ) : c (d γ) = d (MulAut.conjNormal δ γ) := Subtype.ext (by simp [c, d])
  have k (x) : u (c x) = conj (φ (x.1 * h)) * ψ (x.1 * h') := by simp [u, c, mul_assoc, f.left, f'.left]
  have dom := isFundamentalDomain_of d (pres.measurable (exists_domain d).choose_spec.1) fun x =>
    ((MulAut.conjNormal δ).toEquiv.existsUnique_congr fun γ => by simp [e]).2 ((exists_domain d).choose_spec.2.2 (c x))
  simp only [corr, prob, integral_smul_measure]; congr 1
  rw [← pres.setIntegral_preimage_emb (equivOfBijective c.toMonoidHom (G.continuous_conj continuous_const continuous_id) c.bijective).toHomeomorph.measurableEmbedding u]
  simp only [k]
  exact dom.setIntegral_eq (isFundamentalDomain d) (by rintro ⟨_, γ, rfl⟩ x; simp [d, Subgroup.smul_def, mul_assoc, f.left, f'.left])

theorem meanProduct_eq_of_det_eq (k : CM.det h = CM.det h') : corr φ ψ h h = corr φ ψ h' h' := by
  obtain ⟨δ, x, rfl⟩ := exists_of_det k
  rw [formMeanProduct_unitOf_mul f f', formMeanProduct_mul_left f f']

theorem formMeanProduct_mul_step {c b} (s : HasTrace P c φ) (t : HasTrace P b ψ) (i : P.full.glAt (h⁻¹ * h') ∈ integralGL ℚ_[p]) :
    (∑ i ∈ range n, p ^ i : ℕ) * corr φ ψ h (h' * P.full.gl (step p)) = (√p : ℝ) ^ m * b * corr φ ψ h h' := by
  obtain ⟨ι, _, k, card, sum⟩ := t.sum
  have e (j) : corr φ ψ h (h' * P.full.gl (k j * step p)) = corr φ ψ h (h' * P.full.gl (step p)) := by
    obtain ⟨u, w, um, wm, e⟩ := exists_special (k j).2 (.mk0 (p : ℚ_[p]) (NeZero.ne _))
    rw [← formMeanProduct_mul_left f f' (G.conj h' (P.full.sl u)) h (h' * P.full.gl (step p))]
    refine integral_congr_ae (.of_forall fun x => congrArg₂ (fun a b => conj a * b) ?_ ?_)
    · rw [G.val_conj, Split.val_sl, Split.conj_gl, gl_mul_eq, ← mul_assoc, s.unramified]
      simpa [mul_assoc] using mul_mem (mul_mem i um) (inv_mem i)
    · rw [step, e, map_mul, ← mul_assoc, ← mul_assoc, t.unramified _ wm]; simp [mul_assoc]
  rw [← card, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_congr rfl fun j _ => e j]
  simp only [corr]
  rw [← integral_finsetSum _ fun _ _ => integrable_conj_mul_translate f.continuous f'.continuous .., ← integral_const_mul]
  congr 1; ext x
  simp only [← mul_sum, ← mul_assoc x.1, sum]; ring

theorem meanProduct_offset_of_hasTrace {c b} (s : HasTrace P c φ) (t : HasTrace P b ψ) :
    cross p 1 0 * corr φ ψ (offset P 1) 1 = (√p : ℝ) ^ m * b * corr φ ψ (offset P 1) (offset P 1) := by
  simpa only [cross, offset, pow_one, pow_zero, one_pow, mul_one, inv_mul_cancel] using formMeanProduct_mul_step f f' s t (h := offset P 1) (h' := offset P 1) (by simp)

end

theorem exists_steady {J : Type} [Finite J] {a : J → _} {φ : J → _} (f : ∀ j, IsForm (a j) (φ j)) : ∃ N ≠ 0, steady N ≤ U.group ∧ ∀ j g, ∀ h ∈ steady N, φ j (g * h) = φ j g := by
  have := Fintype.ofFinite J
  obtain ⟨M, z, le⟩ := U.level
  choose N pos level using fun j => (f j).level
  refine ⟨M * ∏ j, N j, by simp [z, prod_eq_zero_iff, pos], fun _ ⟨u, z, k, l, e⟩ => le ⟨u, z, k, SteinbergForms.level_le (dvd_mul_right ..) l, e⟩, ?_⟩
  rintro j g _ ⟨-, z, k, l, rfl⟩
  rw [← mul_assoc, level j _ _ (SteinbergForms.level_le ((dvd_prod_of_mem N (mem_univ j)).mul_left M) l), ← (f j).fixed.central z g]
  exact congrArg _ (Units.ext (Algebra.commutes z.1 g.1).symm)

variable (U) in
structure Pool where
  I : Type
  [finite : Finite I]
  [action : MulAction U.group I]
  φ : I → (Full D)ˣ → ℂ
  a : I → Place F → ℂ
  isForm (i) : IsForm (a i) (φ i)
  φ_smul (h : U.group) (i g) : φ (h • i) g = φ i (g * h)
  a_smul (h : U.group) (i) : a (h • i) = a i
  ext {i j} : φ i = φ j → a i = a j → i = j

attribute [instance] Pool.finite Pool.action

variable (U) in
theorem exists_pool {J : Type} [Finite J] {a : J → _} {φ : J → _} (f : ∀ j, IsForm (a j) (φ j)) : ∃ (𝓘 : Pool U) (k : J → 𝓘.I), ∀ j, 𝓘.φ (k j) = φ j ∧ 𝓘.a (k j) = a j := by
  obtain ⟨N, pos, -, level⟩ := exists_steady (U := U) f
  let K := (steady N).subgroupOf U.group
  have : K.FiniteIndex := U.finite pos
  have out (j g) (h : U.group) : φ j (g * (h : U.group ⧸ K).out.1) = φ j (g * h) := by
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K h
    rw [e, Subgroup.coe_mul, ← mul_assoc]; exact level _ _ _ k.2
  let I : Set (((Full D)ˣ → ℂ) × (Place F → ℂ)) := {x | ∃ (j : J) (h : U.group), (fun g => φ j (g * h), a j) = x}
  have : Finite I := (Set.finite_range fun x : J × U.group ⧸ K => (fun g => φ x.1 (g * x.2.out.1), a x.1)).subset fun _ ⟨j, h, e⟩ => ⟨(j, h), by simpa only [out]⟩
  let : MulAction U.group I :=
    { smul h x := ⟨(fun g => x.1.1 (g * h), x.1.2), let ⟨j, k, e⟩ := x.2; ⟨j, h * k, by simp [← e, mul_assoc]⟩⟩
      one_smul x := Subtype.ext (Prod.ext (funext fun g => congrArg x.1.1 (mul_one g)) rfl)
      mul_smul h k x := Subtype.ext (Prod.ext (funext fun g => congrArg x.1.1 (mul_assoc g h k).symm) rfl) }
  refine ⟨⟨I, (·.1.1), (·.1.2), ?_, fun _ _ _ => rfl, fun _ _ => rfl, fun a b => Subtype.ext (Prod.ext a b)⟩, fun j => ⟨_, j, 1, rfl⟩, by simp⟩
  rintro ⟨_, j, h, rfl⟩
  exact (f j).mul_right _

theorem Pool.bounded (𝓘 : Pool U) : ∃ b, ∀ i g, ‖𝓘.φ i g‖ ≤ b := by
  choose b l using fun i => (𝓘.isForm i).exists_bound 1
  refine (Set.finite_range b).bddAbove.imp fun _ le i g => ?_
  obtain ⟨h, m, e⟩ := U.onto (CM.det g)
  obtain ⟨δ, x, rfl⟩ := exists_of_det e
  simpa [(𝓘.isForm i).left, 𝓘.φ_smul] using (l ((⟨h, m⟩ : U.group) • i) x).trans (le ⟨_, rfl⟩)

theorem eventually_conj_mem {V : Set LeafGroup} (n : V ∈ 𝓝 1) :
    ∀ᶠ u in 𝓝 1, ∀ h ∈ U.group, LeafGroup.conj (Full.toAddr h) u ∈ V := by
  let K := (Crossing.steady 1).subgroupOf U.group
  have : K.FiniteIndex := U.finite one_ne_zero
  refine (Crossing.eventually_conj_mem (N := 1) (eventually_all.2 fun q : U.group ⧸ K => (LeafGroup.continuous_conj (Full.toAddr q.out.1)).tendsto' 1 1 (map_one _) n)).mono fun u l h m => ?_
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K ⟨h, m⟩
  have : LeafGroup.conj _ (LeafGroup.conj _ u) ∈ V := l _ (inv_mem k.2) (⟨h, m⟩ : U.group)
  simpa [e, ← LeafGroup.conj_mul] using this

variable {O : SteinbergRankThree.Origin} [GaussianFoundations.Sheaves O.L] [GaussianFoundations.Places O.L] (C : TrueCover O) (U)

def pairs : Subgroup (C.Z × (Full D)ˣ) := C.pairs ⊓ U.group.comap (.snd ..)

open Matrix in
structure Classes where
  r : ℕ
  dot : (Fin r → ℂ) →ₗ⋆[ℂ] (Fin r → ℂ) →ₗ[ℂ] ℂ
  ρ : pairs U C →* Matrix (Fin r) (Fin r) ℂ
  continuous : Continuous ρ
  dot_act (s v w) : dot (ρ s *ᵥ v) (ρ s *ᵥ w) = dot v w

variable {C U}

def toGroup : pairs U C →* U.group := ((MonoidHom.snd ..).comp (pairs U C).subtype).codRestrict _ (·.2.2)

@[simp] theorem val_toGroup (u : pairs U C) : (toGroup u).1 = u.1.2 := rfl

structure FarClasses (H : Classes U C) (𝓘 : Pool U) (e : LeafGroup → ℝ) (P : SplitPrime D p) (z : C.Z) where
  artin : (z⁻¹, offset P 1) ∈ C.pairs
  far : (Fin 2 → ℝ) → Fin 2 → 𝓘.I → Fin H.r → ℂ
  κ : ℂ
  κ_ne : κ ≠ 0
  gram : ∀ᶠ w in atTop, ∀ i j x y, H.dot (far w i x) (far w j y) = κ * cross p i j * corr (𝓘.φ x) (act e (𝓘.φ y)) (offset P i) (offset P j)

open Matrix in
def FarClasses.Agree {H : Classes U C} {𝓘 e z} (A : FarClasses H 𝓘 e P z) (Z : (Fin 2 → ℝ) → 𝓘.I → Fin H.r → ℂ) : Prop :=
  ∀ (j : Fin 2) (u : pairs U C), u.1.1 = (z ^ j.1)⁻¹ → ∃ t > (0 : ℝ), ∀ x, ∀ᶠ w in atTop, H.ρ u *ᵥ A.far w j x = (t : ℂ) • Z w (toGroup u • x)

end SteinbergForms.Definite.Far
