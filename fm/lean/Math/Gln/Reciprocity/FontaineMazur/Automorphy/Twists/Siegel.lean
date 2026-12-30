import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Height

noncomputable section

open NumberField Matrix MeasureTheory Filter Topology Real
open UnitaryLift (GG OddUnitaryBorelRadical UQ mG uG uX mat whittakerArgument rationalPointsToAdelic₂)
open UnitaryWhittaker (ht)
open UnitaryWhittaker.AdelicUnitaryHeight (one_le_ht)
open LocalHarmonicAnalysis.FlathNumberField (LogIdeleNorm φK)
open AutomorphicRepresentationsGL (dK)
open FontaineMazurTheory.Automorphy.Geometry
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists

variable {r : ℕ}

abbrev low (i : Fin r) : UnitaryLift.OddUnitaryIndex r := .inl (.inr i)

abbrev high (i : Fin r) : UnitaryLift.OddUnitaryIndex r := .inl (.inl i)

section

variable {A : Type} [CommRing A]

theorem unitriangular_upper (x : Fin r → Fin r → A) : SymplecticTransfer.UniT (upper x) := fun i j h => by
  simp [upper_entry, h.not_gt, Matrix.one_apply]

theorem upper_val {u : GL (Fin r) A} (h : SymplecticTransfer.UniT u) : upper u.val = u := by
  ext i j
  refine (upper_entry (fun i j => u.val i j) i j).trans ?_
  rcases lt_or_ge i j with k | k
  · rw [if_pos k]
  · simp [k.not_gt, h i j k, Matrix.one_apply]

variable [StarRing A] {g k u : GG r A}

theorem mG_mem_NG_iff_mem_unipotent {y : GL (Fin r) A} : mG y ∈ OddUnitaryBorelRadical r A ↔ y ∈ unipotent r A :=
  ⟨fun h => Subgroup.subset_closure ⟨_, upper_val (UnitaryLift.oddLevi_mem_NG_iff.1 h)⟩, fun h =>
    (Subgroup.closure_le ((OddUnitaryBorelRadical r A).comap (UnitaryLift.emb.comp UnitaryLift.mH))).2
      (Set.range_subset_iff.2 fun x => UnitaryLift.oddLevi_mem_NG_iff.2 (unitriangular_upper x)) h⟩

theorem characterArg_leviElement_upper (x : Fin r → Fin r → A) : whittakerArgument (mG (upper x)) = superSum x := by
  rw [UnitaryLift.whittakerArg_oddLevi]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : i ⋖ j ↔ j.val = i.val + 1 := by rw [Fin.covBy_iff, Order.covBy_iff_add_one_eq, eq_comm]
  by_cases h : i ⋖ j
  · rw [if_pos h, if_pos (this.1 h), upper_entry, if_pos h.lt]
  · rw [if_neg h, if_neg (mt this.2 h)]

theorem mat_central (ε : unitary A) : mat (central r ε) = ε.1 • 1 := rfl

theorem central_comm (ε : unitary A) (g : GG r A) : Commute (central r ε) g :=
  UnitaryLift.unitaryGroup_ext_mat (by simp only [UnitaryLift.mat_mul, mat_central]; simp)

def middle (g : GG r A) : A := mat g (.inr ()) (.inr ())

theorem middle_mul_leviElement (g : GG r A) (y : GL (Fin r) A) : middle (g * mG y) = middle g := by
  simp only [middle, UnitaryLift.mat_mul, UnitaryLift.mat_oddLevi]; simp [Matrix.mul_apply]

theorem middle_leviElement_mul (g : GG r A) (y : GL (Fin r) A) : middle (mG y * g) = middle g := by
  simp only [middle, UnitaryLift.mat_mul, UnitaryLift.mat_oddLevi]; simp [Matrix.mul_apply]

theorem middle_unipotent (hu : u ∈ OddUnitaryBorelRadical r A) : middle u = 1 := (UnitaryLift.mem_unitaryRadical_iff.1 hu _ _ le_rfl).trans (one_apply_eq _)

theorem middle_central (ε : unitary A) : middle (central r ε) = ε.1 := by simp [middle, mat_central]

theorem middle_mul_central (hu : u ∈ OddUnitaryBorelRadical r A) (ε : unitary A) : middle (u * central r ε) = ε.1 := by
  have := middle_unipotent hu
  simp only [middle, UnitaryLift.mat_mul, mat_central] at this ⊢; simp [this]

structure IsParabolic (g : GG r A) : Prop where
  high_eq : ∀ i j, mat g (low i) (high j) = 0
  middle_eq : ∀ i, mat g (low i) (.inr ()) = 0

theorem IsParabolic.rows_mul (h : IsParabolic g) (k : GG r A) (i j) :
    mat (g * k) (low i) j = ∑ a, mat g (low i) (low a) * mat k (low a) j := by
  rw [UnitaryLift.mat_mul]; simp [Matrix.mul_apply, h.1, h.2]

theorem IsParabolic.minor_mul (h : IsParabolic g) (k : GG r A) (f : Fin r → UnitaryLift.OddUnitaryIndex r) :
    ((mat (g * k)).submatrix low f).det = ((mat g).submatrix low low).det * ((mat k).submatrix low f).det := by
  rw [← det_mul]; congr 1; ext i j; exact h.rows_mul ..

theorem IsParabolic.mul (h : IsParabolic g) (h' : IsParabolic k) : IsParabolic (g * k) :=
  ⟨fun i j => by rw [h.rows_mul]; simp [h'.1], fun i => by rw [h.rows_mul]; simp [h'.2]⟩

theorem isParabolic_leviElement (y : GL (Fin r) A) : IsParabolic (mG y) := by constructor <;> simp [UnitaryLift.mat_oddLevi]

theorem isParabolic_unipotentElement (x : Fin r → A) (b h) : IsParabolic (uG x b h) := by constructor <;> simp [UnitaryLift.mat_oddUnipotent]

theorem isParabolic_central (ε : unitary A) : IsParabolic (central r ε) := by constructor <;> simp [mat_central]

theorem isParabolic_of_mem (hu : u ∈ OddUnitaryBorelRadical r A) : IsParabolic u := by
  obtain ⟨ν, x, b, h, -, rfl⟩ := UnitaryLift.mem_oddUnitaryBorelRadical_iff_levi_mul.1 hu
  exact (isParabolic_leviElement ν).mul (isParabolic_unipotentElement ..)

theorem exists_blocks (hu : u ∈ OddUnitaryBorelRadical r A) (y : GL (Fin r) A) : ∃ ν, SymplecticTransfer.UniT ν ∧
    (mat (u * mG y)).submatrix high high = (ν * y).val ∧ (mat (u * mG y)).submatrix low low = ((ν * y)⁻¹).valᴴ := by
  obtain ⟨ν, x, b, h, hν, rfl⟩ := UnitaryLift.mem_oddUnitaryBorelRadical_iff_mul_levi.1 hu
  refine ⟨ν, hν, ?_⟩
  rw [mul_assoc, ← UnitaryLift.oddLevi_mul, UnitaryLift.mat_mul, UnitaryLift.mat_oddLevi, UnitaryLift.mat_oddUnipotent]
  generalize (ν * y).val = p, ((ν * y)⁻¹).val = q
  constructor <;> ext i j <;> simp [fromBlocks_multiply]

theorem IsParabolic.exists_eq (h : IsParabolic g) : ∃ u ∈ OddUnitaryBorelRadical r A, ∃ ε y, g = u * (central r ε * mG y) := by
  have inv : (mat g).submatrix high high * ((mat g).submatrix low low)ᴴ = 1 := by
    ext i j; simpa [h.1, h.2, UnitaryLift.OddFormMatrix, UnitaryLift.EvenFormMatrix, Matrix.mul_apply] using UnitaryLift.form_entry g (high i) (low j)
  have row : (fun j => mat g (.inr ()) (high j)) ᵥ* ((mat g).submatrix low low)ᴴ = 0 := by
    ext j; simpa [h.1, h.2, UnitaryLift.OddFormMatrix, vecMul, dotProduct] using UnitaryLift.form_entry g (.inr ()) (low j)
  replace row := congrArg (· ᵥ* (mat g).submatrix high high) row
  simp only [vecMul_vecMul, mul_eq_one_comm.1 inv, vecMul_one, zero_vecMul] at row
  obtain ⟨y, ε, x, b, hb, -, -, eq⟩ := UnitaryLift.exists_oddParabolic_levi_decomposition h.1 (congrFun row) h.2
  have cen : UnitaryLift.anisotropicDiagonalElement ε = central r ε * mG (GeneralLinearGroup.scalar (Fin r) (Unitary.toUnits ε)⁻¹) := by
    refine UnitaryLift.unitaryGroup_ext_mat ?_
    rw [UnitaryLift.mat_mul, mat_central, smul_one_mul, UnitaryLift.mat_oddLevi, UnitaryLift.mat_anisotropicUnitary, ← map_inv (GeneralLinearGroup.scalar (Fin r)), inv_inv]
    have : ε.1 * (ε⁻¹).1 = 1 := ε.2.2
    ext ((i | i) | i) ((j | j) | j) <;>
      simp [GeneralLinearGroup.scalar, Matrix.one_apply, diagonal_apply, -map_inv, this]
  rw [mul_assoc, UnitaryLift.zG_mul_oddUnipotent, ← mul_assoc, UnitaryLift.oddLevi_mul_oddUnipotent, mul_assoc, cen, ← (central_comm ε (mG y)).left_comm,
    ← UnitaryLift.oddLevi_mul] at eq
  exact ⟨_, UnitaryLift.oddUnipotent_mem_NG _ _ _, _, _, eq⟩

end

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝒲 : UnitaryLift.AdelicOddUnitary E r → ℂ}

theorem exists_rationalPoint_central (ε : unitary E) : ∃ z : unitary (Adele E), z.1 = φK E ε.1 ∧ rationalPointsToAdelic₂ (central r ε) = central r z := by
  refine ⟨⟨φK E ε.1, by simp [Unitary.mem_iff, ← UnitaryLift.φK_star, ← map_mul]⟩, rfl, UnitaryLift.unitaryGroup_ext_mat (Matrix.ext fun i j => ?_)⟩
  rw [mat_rationalPoint, mat_central, mat_central]; simp [Matrix.one_apply, apply_ite (φK E)]

theorem rationalPoint_central_commute (ε : unitary E) (g : UnitaryLift.AdelicOddUnitary E r) : Commute (rationalPointsToAdelic₂ (central r ε)) g := by
  obtain ⟨z, -, eq⟩ := exists_rationalPoint_central (r := r) ε
  exact eq ▸ central_comm ..

theorem distinct_levi : Distinct fun x : (GL (Fin r) E ⧸ unipotent r E) × unitary E => central r x.2 * mG x.1.out⁻¹ := by
  rintro ⟨x, ε⟩ ⟨y, δ⟩ h
  replace h : central r (ε * δ⁻¹) * mG (x.out⁻¹ * y.out) ∈ OddUnitaryBorelRadical r E := by
    convert h using 1
    rw [map_mul, mul_assoc, (central_comm δ⁻¹ _).eq]; simp [mul_assoc, mG]
  have one := middle_unipotent h
  rw [middle_mul_leviElement, middle_central, OneMemClass.coe_eq_one] at one
  rw [one, map_one, one_mul, mG_mem_NG_iff_mem_unipotent, ← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq'] at h
  rw [h, mul_inv_eq_one.1 one]

theorem distinct_central : Distinct (central r : unitary E → GG r E) := fun ε δ h => by
  have one := middle_unipotent h
  rwa [← map_inv, ← map_mul, middle_central, OneMemClass.coe_eq_one, mul_inv_eq_one] at one

theorem distinct_leviElement_out_inv : Distinct fun x : GL (Fin r) E ⧸ unipotent r E => mG x.out⁻¹ := fun x y h =>
  congrArg Prod.fst (distinct_levi (x, 1) (y, 1) (by simpa only [map_one, one_mul]))

def IsWhittakerU (𝒲 : UnitaryLift.AdelicOddUnitary E r → ℂ) : Prop := ∀ u ∈ OddUnitaryBorelRadical r (Adele E), ∀ g, 𝒲 (u * g) = psi E (whittakerArgument u) * 𝒲 g

namespace IsWhittakerU

theorem norm_eq (h : IsWhittakerU 𝒲) {u} (hu : u ∈ OddUnitaryBorelRadical r (Adele E)) (g) : ‖𝒲 (u * g)‖ = ‖𝒲 g‖ := by
  rw [h u hu, norm_mul, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK.nrm, one_mul]

theorem rational (h : IsWhittakerU 𝒲) {δ} (hδ : δ ∈ OddUnitaryBorelRadical r E) (γ g) : 𝒲 (rationalPointsToAdelic₂ (δ * γ) * g) = 𝒲 (rationalPointsToAdelic₂ γ * g) := by
  rw [map_mul, mul_assoc, h _ (rationalPoint_mem_unipotentRadical_iff.2 hδ), show whittakerArgument (rationalPointsToAdelic₂ δ) = φK E (whittakerArgument δ) from UnitaryLift.whittakerArg_mapOddUnitary ..,
    LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK.rat, one_mul]

omit [NumberField E] [IsCMField E] in
private theorem apply_out {H : Type} [Group H] {N : Subgroup H} {F : H → ℂ} (h : ∀ δ ∈ N, ∀ γ, F (δ * γ) = F γ) (γ : H) :
    F (γ : H ⧸ N).out⁻¹ = F γ⁻¹ := by
  obtain ⟨δ, eq⟩ := QuotientGroup.mk_out_eq_mul N γ
  rw [eq, _root_.mul_inv_rev, h _ (inv_mem δ.2)]

theorem poincare_rat_mul (h : IsWhittakerU 𝒲) (γ g) : poincare 𝒲 (rationalPointsToAdelic₂ γ * g) = poincare 𝒲 g := by
  refine ((MulAction.toPerm γ).tsum_eq _).symm.trans (tsum_congr fun c => ?_)
  conv_lhs => rw [← c.out_eq']
  refine (apply_out (F := fun δ => 𝒲 (rationalPointsToAdelic₂ δ * (rationalPointsToAdelic₂ γ * g))) (fun δ hδ _ => h.rational hδ ..) (γ * c.out)).trans ?_
  simp [mul_assoc]

theorem tsum_parabolic (h : IsWhittakerU 𝒲) (y : G E r) (u : Fin r → Adele E)
    (sum : Summable fun γ : GG r E ⧸ OddUnitaryBorelRadical r E => if IsParabolic γ.out⁻¹ then 𝒲 (rationalPointsToAdelic₂ γ.out⁻¹ * (mG y * uX (-star u))) else 0) :
    (∑' γ : GG r E ⧸ OddUnitaryBorelRadical r E, if IsParabolic γ.out⁻¹ then 𝒲 (rationalPointsToAdelic₂ γ.out⁻¹ * (mG y * uX (-star u))) else 0) =
      series (fun y => ∑' ε : unitary E, 𝒲 (rationalPointsToAdelic₂ (central r ε) * mG y)) u y := by
  let F (γ : GG r E) := if IsParabolic γ then 𝒲 (rationalPointsToAdelic₂ γ * (mG y * uX (-star u))) else 0
  have inv (δ) (hδ : δ ∈ OddUnitaryBorelRadical r E) (γ) : F (δ * γ) = F γ :=
    if_congr ⟨fun k => by simpa using (isParabolic_of_mem (inv_mem hδ)).mul k, (isParabolic_of_mem hδ).mul⟩
      (h.rational hδ ..) rfl
  let ι (x : (GL (Fin r) E ⧸ unipotent r E) × unitary E) : GG r E ⧸ OddUnitaryBorelRadical r E := ((central r x.2 * mG x.1.out⁻¹)⁻¹ : GG r E)
  have inj : Function.Injective ι := fun x z e => distinct_levi x z (by simpa only [inv_inv] using QuotientGroup.eq.1 e)
  refine (inj.tsum_eq (f := fun γ => F γ.out⁻¹) fun γ hγ => ?_).symm.trans
    ((sum.comp_injective inj).tsum_prod.trans (tsum_congr fun c => ?_))
  · obtain ⟨δ, hδ, ε, a, eq⟩ := (ite_ne_right_iff.1 hγ).1.exists_eq
    obtain ⟨ν, out⟩ := QuotientGroup.mk_out_eq_mul (unipotent r E) a⁻¹
    refine ⟨((a⁻¹ : GL (Fin r) E), ε), Eq.trans (QuotientGroup.eq.2 ?_).symm γ.out_eq'⟩
    simp only [eq, out, (central_comm ε _).eq]
    simpa [mG, mul_assoc] using mul_mem hδ (mG_mem_NG_iff_mem_unipotent.2 ν.2)
  rw [← tsum_mul_right]
  refine tsum_congr fun ε => (apply_out inv _).trans ?_
  rw [inv_inv]
  refine (if_pos ((isParabolic_central ε).mul (isParabolic_leviElement _))).trans ?_
  rw [map_mul, rationalPoint_leviElement, mul_assoc, ← mul_assoc (mG _), ← UnitaryLift.oddLevi_mul]
  generalize rat E c.out⁻¹ * y = z
  rw [UnitaryLift.oddLevi_mul_vectorUnipotent, (rationalPoint_central_commute ε _).left_comm, h _ (UnitaryLift.vectorUnipotent_mem_NG _), UnitaryLift.whittakerArg_radicalSection, mul_comm, star_vecMul,
    conjTranspose_conjTranspose, star_neg, star_star, dotProduct_mulVec, dotProduct_neg, neg_neg]
  congr 3; funext j
  refine (Fintype.sum_eq_single (⟨r - 1, Nat.sub_one_lt_of_lt j.2⟩ : Fin r) fun i hi => ?_).trans ?_
  · exact mul_eq_zero_of_left (if_neg fun e => hi (Fin.ext (by simp only; omega))) _
  · simp [SymplecticTransfer.eA, Nat.sub_add_cancel j.pos, lastRow]

end IsWhittakerU

end FontaineMazurTheory.Automorphy.Twists
