import Gln.GaussianModel.LanglandsGroup.Defs
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Motives.DecompositionGroup
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.Main
import Gln.GaussianModel.Foundations.Statement.Representations

noncomputable section
namespace LanglandsGroupTheory.Motivic
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Motives Filter NumberField MeasureTheory SteinbergRankThree SteinbergRankThree.Decomposition
open GaussianFoundations.Ideles (Place pnorm primeClass atFin)
open NumberField.RingOfIntegers (mapRingHom)

variable {Z : Flow} {W : Weil Z} {E : Type} [Field E] [NumberField E] {v 𝔭 : Ideles.Place E} {c : Ideles.Class E} {p : ℕ} [hp : Fact p.Prime] {H : Subgroup Z}

theorem decomposes_periods {L Ω : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Tensor Ω] {Θ : Integers.Theta L} {N : Cover Θ Z} {A : Artin Z E}
    (h : A.IsEuler N) {x : Maass.Legs.CoverPoint N Ω} (l : Z.HasLength x.periods (Real.log p)) : Decomposes A p x.periods := by
  have := Zeros.riemann (Join.weilBound ℚ).zeta
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨_, s⟩ := (Crossings.arith (GaloisCurveConstruction.arithmetic R)).solved
  refine decomposes l (Conductors.slice R.curve.κTotal p) (fun j pos => ⟨fun c => ?_, fun a => integral_ind h R a hp.out pos⟩)
    (fun _ pos _ => mem_support R l pos) (ae_periods R l one_pos hp.out)
  have : IsFiniteMeasure (Conductors.slice R.curve.κTotal p j) := ⟨by simp [Conductors.slice_univ s.full hp.out pos]⟩
  obtain ⟨C, le⟩ := (Crossings.isCompact_level (Z := Z) (j * Real.log p)).exists_bound_of_continuousOn c.continuousOn
  exact .of_bound c.aestronglyMeasurable C (ae_restrict_of_forall_mem (Crossings.measurableSet_level _) le)

theorem eq_of_mem_completion (m : c ∈ completion v) (h : c / primeClass 𝔭 ∈ Ideles.U E 1) : v = 𝔭 := by
  obtain ⟨x, rfl⟩ := m
  obtain ⟨y, eq⟩ := primeClass_mem (v := 𝔭)
  obtain ⟨u, m, e⟩ := h
  rw [← eq, eq_div_iff_mul_eq'] at e
  replace e : u * atFin 𝔭 y = atFin v x :=
    (ideleClass_eq_iff_of_arch (by rw [Units.val_mul, map_mul, arch_atFin, arch_atFin, (Ideles.mem_level.1 m).1, one_mul])).1 e
  by_contra ne
  replace e := congrArg (‖Ideles.ev 𝔭 ·.1‖) e
  simp only [Units.val_mul, map_mul, ev_atFin, ev_atFin_ne (Ne.symm ne), norm_mul, ((Ideles.mem_level.1 m).2 𝔭).1, one_mul, norm_one] at e
  have := (pos_atFin y).symm.trans ((congrArg Ideles.pos eq).trans (Ideles.pos_primeClass 𝔭))
  exact (Real.log_pos (Nat.one_lt_cast.2 (Ideles.one_lt_pnorm 𝔭))).ne (by rw [← this, e]; simp)

theorem pnorm_under_equiv {K : Type} [Field K] [NumberField K] (e : K ≃+* E) : pnorm (primeUnder e.toRingHom v) = pnorm v :=
  Nat.card_eq_of_bijective (Ideal.quotientMap v.asIdeal (mapRingHom e.toRingHom) le_rfl)
    ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective (RingOfIntegers.mapRingEquiv e).surjective⟩

open IntermediateField in
theorem exists_generated (x : 𝓞 Qbar) : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (i : F →+* Qbar) (b : _), mapRingHom i b = x ∧
    ∀ σ : GalQ, σ • x = x → ∀ a, σ (i a) = i a :=
  ⟨adjoin ℚ {x.1}, _, numberField_adjoin _, algebraMap _ _, ⟨AdjoinSimple.gen ℚ x.1, (isIntegral_algebraMap_iff (B := Qbar)).1 x.2⟩, rfl,
    fun σ e => AlgHom.congr_fun (adjoin_algHom_ext ℚ (φ₁ := σ.toAlgHom.comp (val _)) (φ₂ := val _) (by rintro _ rfl; exact congrArg Subtype.val e))⟩

variable (h : ∀ {F : Type} [Field F] [NumberField F] (i : F →+* Qbar), Decomposes (W.artin i) p H)
include h

theorem exists_prime : ∃ 𝔔 : Ideal (𝓞 Qbar), 𝔔.IsPrime ∧ (∀ z ∈ H, ∀ x, W.gal z • x ∈ 𝔔 ↔ x ∈ 𝔔) ∧
    ∀ {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) (a), a ∈ (h i).prime.asIdeal ↔ mapRingHom i a ∈ 𝔔 := by
  obtain ⟨Q, e⟩ : ∃ Q : Set (𝓞 Qbar), ∀ {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) (a), a ∈ (h i).prime.asIdeal ↔ mapRingHom i a ∈ Q :=
    (exists_emb (p := p) (fun i => (h i).prime) (h _).mem_prime (prime_comp h)).elim fun ι e => ⟨{x | ‖ι x‖ < 1}, e⟩
  refine ⟨⟨⟨⟨Q, fun {x y} => ?_⟩, by simpa using e (Rat.castHom _) 0⟩, fun x y => ?_⟩,
    ⟨(Ideal.ne_top_iff_one _).2 fun m => (h _).prime.isPrime.one_notMem ((e (Rat.castHom _) 1).2 (by rwa [map_one])), fun {x y} => ?_⟩, fun z m x => ?_, e⟩
  · obtain ⟨F, _, _, i, a, b, rfl, rfl⟩ := exists_pair x y
    rw [← map_add, ← e, ← e, ← e]; exact add_mem
  · obtain ⟨F, _, _, i, a, b, rfl, rfl⟩ := exists_pair x y
    change _ ∈ Q → _ * _ ∈ Q
    rw [← map_mul, ← e, ← e]; exact Ideal.mul_mem_left _ _
  · obtain ⟨F, _, _, i, a, b, rfl, rfl⟩ := exists_pair x y
    change _ ∈ Q → _ ∈ Q ∨ _ ∈ Q
    rw [← map_mul, ← e, ← e, ← e]; exact (h i).prime.isPrime.mem_or_mem
  · obtain ⟨F, _, _, i, a, -, rfl, -⟩ := exists_pair x x
    exact (e ((W.gal z : Qbar →+* Qbar).comp i) a).symm.trans (prime_conj h i ⟨z, m⟩ ▸ e i a)

theorem exists_isFrobAt {γ : Z →ₜ* GalQ}
    (fixes : ∀ {F : Type} [Field F] [NumberField F] (i : F →+* Qbar), ∀ z ∈ (W.artin i).group, (γ z : Qbar →+* Qbar).comp i = i)
    {k : IntermediateField ℚ Qbar} [NumberField k] (e : k ≃+* E) (le : inertia p ≤ k.fixingSubgroup) {z} (m : z ∈ H) (frob : IsFrobMod p (γ z)) {d : ℕ}
    (norm : pnorm v = p ^ d) (r : (z ^ d, c) ∈ (W.artin ((algebraMap k Qbar).comp e.symm.toRingHom)).rel) (cls : c / primeClass v ∈ Ideles.U E 1) :
    ∃ σ, SlidingFunctions.IsFrobAt (primeUnder e.toRingHom v) σ ∧ σ.1⁻¹ * γ (z ^ d) ∈ inertia p := by
  obtain ⟨σ, ⟨𝔓, _, lies, frob⟩, near⟩ := frob
  obtain ⟨𝔔, _, keeps, prime⟩ := exists_prime h
  have eq := eq_of_mem_completion ((h _).mem_completion (pow_mem m d) r) cls
  have pow : (σ ^ d)⁻¹ * γ (z ^ d) ∈ inertia p := by
    rw [← QuotientGroup.eq] at near ⊢; rw [map_pow, QuotientGroup.mk_pow, QuotientGroup.mk_pow, near]
  have mem : γ (z ^ d) ∈ k.fixingSubgroup := fun a => by
    simpa [-map_pow] using RingHom.congr_fun (fixes _ _ ((Artin.mem_group _).2 ⟨c, r⟩)) (e a)
  refine ⟨⟨σ ^ d, inv_mem_iff.1 ((mul_mem_cancel_right mem).1 (le pow))⟩, ⟨𝔓, ‹_›, ⟨.symm ?_⟩, ?_⟩, pow⟩
  swap
  · rw [show SlidingFunctions.normOf _ = p ^ d from (pnorm_under_equiv e).trans norm]; exact frobenius_pow frob d
  have above : (p : 𝓞 k) ∈ 𝔓.under _ := by simpa
  refine (Ideal.IsPrime.isMaximal inferInstance fun z => hp.out.ne_zero (by simpa using z.le above)).eq_of_le Ideal.IsPrime.ne_top' fun a ha => ?_
  have same : mapRingHom ((algebraMap k Qbar).comp e.symm.toRingHom) (mapRingHom e.toRingHom a) = algebraMap _ (𝓞 Qbar) a :=
    RingOfIntegers.ext (congrArg (algebraMap k Qbar) (e.symm_apply_apply a))
  rw [mem_primeUnder, ← eq, prime, same]
  refine mem_of_frobenius hp.out (by simpa using (prime _ _).1 (h (Rat.castHom _)).mem_prime) frob (keeps z m) (fun x t un => ?_)
    (fun g i => RingOfIntegers.ext (le i a.1)) ha
  obtain ⟨F, _, _, i, b, rfl, gen⟩ := exists_generated x
  exact inv_mem_iff.1 ((mul_mem_cancel_right (RingOfIntegers.ext (RingHom.congr_fun (fixes i z (W.mem_group.2 (gen _ t))) b))).1 (un near))

end LanglandsGroupTheory.Motivic
