import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Defs
import Gln.PadicHodgeTheory.PeriodRings.PeriodRingProperties

noncomputable section

open PeriodRingTheory Filter Topology WittVector

namespace FontaineMazurTheory.Local.Periods

export DeRham.Kummer (PadicAlgClosureIntegers₄)

variable (ℓ : ℕ) [Fact ℓ.Prime]

instance instPerfectFieldResidueFieldPadicInt : PerfectField (IsLocalRing.ResidueField ℤ_[ℓ]) :=
  have := Finite.of_equiv _ (PadicInt.residueField (p := ℓ)).symm.toEquiv
  inferInstance

abbrev PadicComplexCompletion : Type := CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ]

abbrev Bmax : Type := BB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)

instance : Algebra ℚ_[ℓ] (Bmax ℓ) := (padicToTiltCompletion ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)).toAlgebra

instance : Algebra ℤ_[ℓ] (Bmax ℓ) := ((algebraMap ℚ_[ℓ] (Bmax ℓ)).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])).toAlgebra

instance : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] (Bmax ℓ) := .of_algebraMap_eq' rfl

def cyclo {K L : Type} [Field K] [Field L] [Algebra K L] : Gal(L/K) →* ℤ_[ℓ]ˣ :=
  (cyclotomicCharacter L ℓ).comp (MulSemiringAction.toRingAut _ L)

def root (i : ℕ) : Bmax ℓ := ιb ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) (teichmuller ℓ (rt i (pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ])))

def deep : Ideal (Bmax ℓ) := .span {root ℓ 0}

variable {ℓ}

local notation "ι" => ιb ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "♯" => sharp ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)

def IsSmall (x : Bmax ℓ) : Prop := ∃ a : Ainf ℓ (PadicAlgClosureIntegers₄ ℓ), (∀ n, ‖♯ (a.coeff n)‖ < 1) ∧ x - ι a ∈ deep ℓ

theorem norm_ell_pos : 0 < ‖(ℓ : PadicComplexCompletion ℓ)‖ := by simpa using (Fact.out : ℓ.Prime).ne_zero

theorem norm_ell_lt : ‖(ℓ : PadicComplexCompletion ℓ)‖ < 1 := IsC.norm_p (PadicAlgClosureIntegers₄ ℓ)

theorem isUnit_ell : IsUnit (ℓ : Bmax ℓ) := isUnit_p_gaussCompletion ..

theorem tendsto_ell_pow_mul (x : Bmax ℓ) : Tendsto (fun n => (ℓ : Bmax ℓ) ^ n * x) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one norm_p_tiltCompletion_lt_one).mul_const x

theorem eventually_norm_le (x : Bmax ℓ) {ε : ℝ} (h : 0 < ε) : ∀ᶠ n in atTop, ‖(ℓ : Bmax ℓ) ^ n * x‖ ≤ ε :=
  (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_ell_pow_mul x)).eventually_le_const h

@[simp] theorem fr_algebraMap (c : ℚ_[ℓ]) : fr (algebraMap _ (Bmax ℓ) c) = algebraMap _ _ c :=
  (plus ℓ ℤ_[ℓ] ℚ_[ℓ]).φ_q c

@[simp] theorem fr_algebraMap_int (c : ℤ_[ℓ]) : fr (algebraMap _ (Bmax ℓ) c) = algebraMap _ _ c :=
  fr_algebraMap (c : ℚ_[ℓ])

theorem jB_algebraMap_eq_qp (c : ℚ_[ℓ]) : jB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) (algebraMap _ _ c) = qp ℓ (PadicAlgClosureIntegers₄ ℓ) c :=
  (plus ℓ ℤ_[ℓ] ℚ_[ℓ]).j_q c

theorem algebraMap_int (c : ℤ_[ℓ]) : algebraMap _ (Bmax ℓ) c =
    ι (WittVector.map (ZMod.castHom (dvd_refl ℓ) (PreTilt (PadicAlgClosureIntegers₄ ℓ) ℓ)) ((WittVector.equiv ℓ).symm c)) :=
  (plus ℓ ℤ_[ℓ] ℚ_[ℓ]).q_coe c

instance : SMulCommClass (GalK ℚ_[ℓ]) ℚ_[ℓ] (Bmax ℓ) :=
  ⟨fun g c x => by
    rw [Algebra.smul_def c, Algebra.smul_def c, smul_mul']
    exact congrArg (· * _) ((plus ℓ ℤ_[ℓ] ℚ_[ℓ]).a_q g c)⟩

instance : SMulCommClass (GalK ℚ_[ℓ]) ℤ_[ℓ] (Bmax ℓ) := ⟨fun g c x => smul_comm g (c : ℚ_[ℓ]) x⟩

variable (ℓ) in
def frobAlg : Bmax ℓ →ₐ[ℚ_[ℓ]] Bmax ℓ := ⟨fr, fr_algebraMap⟩

@[simp] theorem coe_frobAlg : ⇑(frobAlg ℓ) = fr := rfl

theorem cyclo_spec {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L] [CharZero L] (g : Gal(L/K))
    {ζ : L} {n : ℕ} (h : ζ ^ ℓ ^ n = 1) : g ζ = ζ ^ (PadicInt.toZModPow n (cyclo ℓ g : ℤ_[ℓ])).val :=
  cyclotomicCharacter.spec ℓ (MulSemiringAction.toRingAut _ L g) ζ h

theorem smul_teichmullerLog_eq_cyclotomic_smul (g : GalK ℚ_[ℓ]) {η : PreTilt (PadicAlgClosureIntegers₄ ℓ) ℓ} (h : ♯ η = 1) :
    g • lg ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) η = (cyclo ℓ g : ℤ_[ℓ]) • lg ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) η := by
  apply toDeRham_injective₂
  rw [toDeRham_smul₂, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ], jB_algebraMap_eq_qp]
  refine deRhamPlusAction_cyclotomicPeriod (PadicComplexCompletion ℓ) (ε := fun n => rt n η) (fun n => tiltRoot_succ_pow₂ n η) (isLog_teichmullerLog h) g _ fun n => ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl ℓ) (ℓ ^ n)
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective (toC ℤ_[ℓ] ℚ_[ℓ]).injective).eq_pow_of_pow_eq_one
    (ξ := ♯ (rt n η)) (by rw [← map_pow, tiltRoot_pow₃, h])
  rw [← hi, ← map_pow, smul_toCompletion, ← map_pow]
  exact congrArg _ (cyclo_spec g (by rw [pow_right_comm, hζ.pow_eq_one, one_pow]))

variable (ℓ) in
theorem exists_twoPiI : ∃ n, ‖(ℓ : Bmax ℓ) ^ n * tB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)‖ ≤ ‖(ℓ : PadicComplexCompletion ℓ)‖ ^ 3 :=
  (eventually_norm_le _ (pow_pos norm_ell_pos 3)).exists

variable (ℓ) in
def twoPiI : Bmax ℓ := ℓ ^ (exists_twoPiI ℓ).choose * tB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)

theorem norm_twoPiI : ‖twoPiI ℓ‖ ≤ ‖(ℓ : PadicComplexCompletion ℓ)‖ ^ 3 := (exists_twoPiI ℓ).choose_spec

theorem associated_twoPiI : Associated (twoPiI ℓ) (tB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)) :=
  associated_unit_mul_left _ _ (isUnit_ell.pow _)

theorem twoPiI_ne_zero : twoPiI ℓ ≠ 0 := (associated_twoPiI (ℓ := ℓ)).ne_zero_iff.2 period_tB_ne_zero

theorem fr_twoPiI : fr (twoPiI ℓ) = ℓ * twoPiI ℓ := by
  rw [twoPiI, map_mul, map_pow, map_natCast, eig_one.1 cyclotomicPeriod_spec.2.1, mul_left_comm]

theorem fr_iterate_twoPiI (n : ℕ) : fr^[n] (twoPiI ℓ) = ℓ ^ n * twoPiI ℓ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_natCast, fr_twoPiI]; ring

theorem smul_twoPiI (g : GalK ℚ_[ℓ]) : g • twoPiI ℓ = (cyclo ℓ g : ℤ_[ℓ]) • twoPiI ℓ := by
  obtain ⟨ε, -, h, prim, -⟩ := (exists_cyclotomicPeriod_associated ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)).choose_spec
  have : g • tB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) = (cyclo ℓ g : ℤ_[ℓ]) • tB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) := by
    rw [tB, h, smul_teichmullerLog_eq_cyclotomic_smul g (by rw [map_pow, prim.pow_eq_one])]
  rw [twoPiI, smul_mul', this, mul_smul_comm, smul_pow']
  exact congrArg (fun x => _ • (x ^ _ * _)) (map_natCast (MulSemiringAction.toRingHom _ (Bmax ℓ) g) ℓ)

theorem fil_eq_span : fil ℓ (PadicAlgClosureIntegers₄ ℓ) 1 = .span {jB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) (twoPiI ℓ)} :=
  (cyclotomicPeriod_spec (C := PadicComplexCompletion ℓ)).1.trans <| le_antisymm
    (Ideal.span_singleton_le_span_singleton.2 (map_dvd _ (associated_twoPiI (ℓ := ℓ)).dvd))
    (Ideal.span_singleton_le_span_singleton.2 (map_dvd _ (associated_twoPiI (ℓ := ℓ)).symm.dvd))

@[simp] theorem ev_twoPiI (i : ℕ) : ev ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) i (twoPiI ℓ) = 0 := by
  rw [ev_apply, ← mem_fil_one, fil_eq_span, fr_iterate_twoPiI, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem twoPiI_dvd {x : Bmax ℓ} (h : ∀ i, ev ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) i x = 0) : twoPiI ℓ ∣ x :=
  (associated_twoPiI (ℓ := ℓ)).dvd.trans <| tB_dvd_of_forall_frobenius_mem_fil fun i => (mem_fil_one (C := PadicComplexCompletion ℓ)).2 <| by rw [← ev_apply, h]

theorem root_zero : root ℓ 0 = ι (teichmuller ℓ (pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ])) := rfl

theorem root_succ_pow (i : ℕ) : root ℓ (i + 1) ^ ℓ = root ℓ i := by
  simp only [root, ← map_pow (ιb ..), ← map_pow (teichmuller ℓ), tiltRoot_succ_pow₂]

theorem root_pow (i : ℕ) : root ℓ i ^ ℓ ^ i = root ℓ 0 := by
  rw [root, ← map_pow (ιb ..), ← map_pow (teichmuller ℓ), tiltRoot_pow₃, root_zero]

theorem fr_iterate_root (n i : ℕ) : fr^[n] (root ℓ i) = root ℓ i ^ ℓ ^ n := by
  rw [root, fr_iterate_teich, map_pow, map_pow]

theorem norm_root_zero : ‖root ℓ 0‖ = ‖(ℓ : PadicComplexCompletion ℓ)‖ := by rw [root_zero, norm_ιb_teichmuller, sharp_pFlat₂]

theorem norm_root_lt (i : ℕ) : ‖root ℓ i‖ < 1 := by
  refine lt_of_pow_lt_pow_left₀ (ℓ ^ i) zero_le_one ?_
  rw [← norm_pow, root_pow, norm_root_zero, one_pow]
  exact norm_ell_lt

theorem mem_deep {x : Bmax ℓ} : x ∈ deep ℓ ↔ root ℓ 0 ∣ x := Ideal.mem_span_singleton

theorem fr_iterate_mem_deep {x : Bmax ℓ} {j : ℕ} (h : root ℓ j ∣ x) : fr^[j] x ∈ deep ℓ := by
  obtain ⟨y, rfl⟩ := h
  rw [mem_deep, iterate_map_mul, fr_iterate_root, root_pow]
  exact dvd_mul_right ..

theorem fr_mem_deep {x : Bmax ℓ} (h : x ∈ deep ℓ) : fr x ∈ deep ℓ :=
  fr_iterate_mem_deep (j := 1) <| .trans (root_succ_pow (ℓ := ℓ) 0 ▸ dvd_pow_self _ (NeZero.ne ℓ)) (mem_deep.1 h)

theorem smul_mem_deep (g : GalK ℚ_[ℓ]) {x : Bmax ℓ} (h : x ∈ deep ℓ) : g • x ∈ deep ℓ := by
  obtain ⟨y, rfl⟩ := mem_deep.1 h
  rw [mem_deep, smul_mul', root_zero, smul_ιb, map_teichmuller]
  exact .mul_right (map_dvd _ (map_dvd _ (Dvd.intro_left _ (smul_eq_kummerCocycle_mul _ g).symm))) _

theorem exists_sub_mem_deep {x : Bmax ℓ} (h : ‖x‖ ≤ ‖(ℓ : PadicComplexCompletion ℓ)‖) : ∃ a, x - ι a ∈ deep ℓ := by
  simp only [mem_deep]
  refine exists_eq_mul_add (m := pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ]) ?_ (by rwa [sharp_pFlat₂])
  rw [root_zero, sub_self, norm_zero, sharp_pFlat₂]
  exact norm_ell_pos

theorem norm_coeff_pow_le (a : Ainf ℓ (PadicAlgClosureIntegers₄ ℓ)) (n m : ℕ) :
    ‖♯ (a.coeff n)‖ ^ ℓ ^ m ≤ (‖fr^[m] (ι a)‖ / ‖(ℓ : Bmax ℓ)‖ ^ n) ^ ℓ ^ n := by
  have e : fr^[m] (ι a) = ι (frobenius^[m] a) :=
    (Function.Semiconj.iterate_right (f := ι) (fun a => (fr_ιB a).symm) m a).symm
  rw [e, ← norm_pow, ← map_pow, ← iterate_frobenius_coeff]
  generalize frobenius^[m] a = b
  have : WittGaussValuation.teichmullerCoeff b n ^ ℓ ^ n = b.coeff n := (iterateFrobeniusEquiv _ ℓ n).apply_symm_apply _
  rw [← this, map_pow, norm_pow]
  gcongr
  rw [le_div_iff₀ (pow_pos norm_p_tiltCompletion_pos n), norm_ιB, norm_p_gaussCompletion]
  have := WittGaussValuation.gaussTerm_le (exists_tiltValuation ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)).choose_spec.1 (rad ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)) b n
  rw [WittGaussValuation.gaussTerm, (exists_tiltValuation ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)).choose_spec.2] at this
  exact_mod_cast this

theorem tendsto_ell_pow : Tendsto (fun m : ℕ => ℓ ^ m) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (Fact.out : ℓ.Prime).one_lt

theorem norm_coeff_le {a : Ainf ℓ (PadicAlgClosureIntegers₄ ℓ)} (h : ι a ∈ deep ℓ) (n : ℕ) :
    ‖♯ (a.coeff n)‖ ≤ ‖(ℓ : PadicComplexCompletion ℓ)‖ ^ ℓ ^ n := by
  obtain ⟨y, e⟩ := mem_deep.1 h
  have pos := norm_ell_pos (ℓ := ℓ)
  by_contra! lt
  obtain ⟨m, hm⟩ := (((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (by positivity)).2 lt)).comp
    (tendsto_ell_pow (ℓ := ℓ))).eventually_gt_atTop ((‖y‖ / ‖(ℓ : Bmax ℓ)‖ ^ n) ^ ℓ ^ n)).exists
  refine hm.not_ge ?_
  rw [Function.comp, div_pow, div_le_iff₀ (by positivity)]
  refine (norm_coeff_pow_le a n m).trans ?_
  rw [e, iterate_map_mul, norm_mul, fr_iterate_root, norm_pow, norm_root_zero, pow_right_comm, ← mul_pow,
    mul_div_assoc, mul_comm]
  gcongr
  exact norm_fr_iterate_le ..

theorem tendsto_fr_of_dvd {x y : Bmax ℓ} (h : Tendsto (fr^[·] x) atTop (𝓝 0)) (dvd : x ∣ y) :
    Tendsto (fr^[·] y) atTop (𝓝 0) := by
  obtain ⟨z, rfl⟩ := dvd
  simp only [iterate_map_mul]
  exact h.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨‖z‖, fun n => norm_fr_iterate_le n z⟩)

theorem tendsto_fr_root (i : ℕ) : Tendsto (fr^[·] (root ℓ i)) atTop (𝓝 0) := by
  simp only [fr_iterate_root]
  exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_root_lt (ℓ := ℓ) i)).comp (tendsto_ell_pow (ℓ := ℓ))

theorem isSmall_of_tendsto {x : Bmax ℓ} (le : ‖x‖ ≤ ‖(ℓ : PadicComplexCompletion ℓ)‖) (h : Tendsto (fr^[·] x) atTop (𝓝 0)) :
    IsSmall x := by
  obtain ⟨a, ha⟩ := exists_sub_mem_deep le
  refine ⟨a, fun n => ?_, ha⟩
  have := h.sub (tendsto_fr_of_dvd (tendsto_fr_root 0) (mem_deep.1 ha))
  simp only [← iterate_map_sub, sub_sub_cancel, sub_zero] at this
  have pos : 0 < ‖(ℓ : Bmax ℓ)‖ ^ n := pow_pos norm_p_tiltCompletion_pos n
  obtain ⟨m, hm⟩ := ((tendsto_zero_iff_norm_tendsto_zero.1 this).eventually_lt_const pos).exists
  refine lt_of_pow_lt_pow_left₀ (ℓ ^ m) zero_le_one ((norm_coeff_pow_le a n m).trans_lt ?_)
  rw [one_pow]
  exact pow_lt_one₀ (by positivity) ((div_lt_one pos).2 hm) (NeZero.ne _)

theorem isSmall_of_root_dvd {x : Bmax ℓ} {j : ℕ} (le : ‖x‖ ≤ ‖(ℓ : PadicComplexCompletion ℓ)‖) (h : root ℓ j ∣ x) : IsSmall x :=
  isSmall_of_tendsto le (tendsto_fr_of_dvd (tendsto_fr_root j) h)

theorem isSmall_of_twoPiI_dvd {x : Bmax ℓ} (le : ‖x‖ ≤ ‖(ℓ : PadicComplexCompletion ℓ)‖) (h : twoPiI ℓ ∣ x) : IsSmall x :=
  isSmall_of_tendsto le <| tendsto_fr_of_dvd (by simpa only [fr_iterate_twoPiI] using tendsto_ell_pow_mul _) h

theorem norm_twoPiI_le : ‖twoPiI ℓ‖ ≤ ‖(ℓ : PadicComplexCompletion ℓ)‖ :=
  norm_twoPiI.trans (pow_le_of_le_one (norm_nonneg _) norm_ell_lt.le three_ne_zero)

theorem isSmall_twoPiI_mul {x : Bmax ℓ} (le : ‖x‖ ≤ 1) : IsSmall (twoPiI ℓ * x) :=
  isSmall_of_twoPiI_dvd (by grw [norm_mul, le, mul_one, norm_twoPiI_le]) (dvd_mul_right ..)

theorem isSmall_twoPiI : IsSmall (twoPiI ℓ) := isSmall_of_twoPiI_dvd norm_twoPiI_le dvd_rfl

theorem exists_twoPiI_mul_eq : ∃ (ε : PreTilt (PadicAlgClosureIntegers₄ ℓ) ℓ) (y : Bmax ℓ) (n : ℕ), IsPrimitiveRoot (♯ ε) ℓ ∧
    IsSmall y ∧ twoPiI ℓ * y = ℓ ^ n * ι (teichmuller ℓ ε ^ ℓ - 1) ^ 2 := by
  obtain ⟨ε, -, -, prim, -, -, -, -, -, h⟩ := (exists_cyclotomicPeriod_associated ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)).choose_spec
  obtain ⟨u, hu⟩ := ((associated_twoPiI (ℓ := ℓ)).trans h).dvd
  obtain ⟨n, hn⟩ := (eventually_norm_le (u ^ 2) one_pos).exists
  exact ⟨ε, _, n, prim, isSmall_twoPiI_mul hn, by rw [hu]; ring⟩

section Decomposition

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (e : Ω →+* PadicAlgCl ℓ)

def restrict : GalK ℚ_[ℓ] →* Gal(Ω/ℚ) :=
  letI := e.toAlgebra
  (AlgEquiv.restrictNormalHom Ω).comp (MulSemiringAction.toAlgAut (GalK ℚ_[ℓ]) ℚ (PadicAlgCl ℓ))

@[simp] theorem restrict_apply (g : GalK ℚ_[ℓ]) (x : Ω) : e (restrict e g x) = g (e x) :=
  letI := e.toAlgebra
  AlgEquiv.restrictNormal_commutes (MulSemiringAction.toAlgAut (GalK ℚ_[ℓ]) ℚ (PadicAlgCl ℓ) g) Ω x

@[simp] theorem cyclo_restrict [IsAlgClosed Ω] (g : GalK ℚ_[ℓ]) : cyclo ℓ (restrict e g) = cyclo ℓ g := by
  refine Units.ext <| PadicInt.ext_of_toZModPow.1 fun n => ZMod.val_injective _ ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (ℓ ^ n)
  refine hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (e.injective ?_)
  rw [← cyclo_spec _ hζ.pow_eq_one, restrict_apply, map_pow]
  exact cyclo_spec g (by rw [← map_pow, hζ.pow_eq_one, map_one])

end Decomposition

def IsPeriod {n : Type} [Fintype n] (ρ : GalK ℚ_[ℓ] → Matrix n n ℤ_[ℓ]) (w : ℕ) (Ψ : n → Bmax ℓ) : Prop :=
  ∀ g a, ∑ b, ρ g a b • g • Ψ b = (cyclo ℓ g : ℤ_[ℓ]) ^ w • Ψ a

end FontaineMazurTheory.Local.Periods
