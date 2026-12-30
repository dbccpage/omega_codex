import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.GraphsOverNoises
import Gln.Reciprocity.FontaineMazur.FineMarks.Reading.Defs
import Gln.Reciprocity.FontaineMazur.Boxes.Reading.Basic

noncomputable section

open Function Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Fine.FibrePointBoxesNoise

variable {B : Base} {M : Type} [AddCommGroup M] [Module B.Adic M] (P : Points) {t k n : ℕ} {ψ : M}
  {l : M →ₗ[B.Adic] B.Adic}

theorem mul_one_eq (t n : ℕ) (z : B.Digits t) :
    B.mul 1 t n z = Submodule.Quotient.mk (algebraMap _ B.Adic (B.integer z)) := by
  rw [Base.mul, one_mul]; rfl

theorem shift_mk_of_le (le : k ≤ n) (f : M) :
    B.shift n k (Submodule.Quotient.mk f) = Submodule.Quotient.mk f := by
  rw [B.shift_mk, Nat.sub_eq_zero_of_le le, pow_zero, one_smul]

theorem shift_mul_one (le : k ≤ n) (z : B.Digits t) : B.shift n k (B.mul 1 t n z) = B.mul 1 t k z := by
  rw [mul_one_eq, mul_one_eq, shift_mk_of_le le]

theorem mul_one_self (z : B.Digits t) : B.mul 1 t t z = z := by rw [mul_one_eq, B.mk_integer]

variable (t n ψ l) in
def lineGauge (f : B.Level M n) : B.Level M n :=
  f - B.along n ψ (B.mul 1 t n (B.shift n t (B.atLevel n l f)))

theorem lineGauge_mk (le : t ≤ n) (f : M) : lineGauge t n ψ l (Submodule.Quotient.mk f) =
    Submodule.Quotient.mk
      (f - algebraMap _ B.Adic (B.integer (Submodule.Quotient.mk (l f) : B.Digits t)) • ψ) := by
  rw [lineGauge, B.atLevel_mk, shift_mk_of_le le, mul_one_eq, B.along_mk, Submodule.Quotient.mk_sub]

theorem shift_lineGauge (le : t ≤ k) (le' : k ≤ n) (f : B.Level M n) :
    B.shift n k (lineGauge t n ψ l f) = lineGauge t k ψ l (B.shift n k f) := by
  induction f using Base.Level.ind
  rw [lineGauge_mk (le.trans le'), shift_mk_of_le le', shift_mk_of_le le', lineGauge_mk le]

theorem coord_line (one : l ψ = 1) (le : t ≤ n) (c : B.Digits t) :
    ((B.shift n t).comp (B.atLevel n l)) (B.along n ψ (B.mul 1 t n c)) = c := by
  rw [AddMonoidHom.comp_apply, B.atLevel_along, one, one_smul, shift_mul_one le, mul_one_self]

theorem isFrame_lineGauge (one : l ψ = 1) (le : t ≤ n) :
    IsFrame (fun f => B.shift n t (B.atLevel n l f)) (lineGauge t n ψ l) :=
  isFrame_sub _ (coord_line one le)

variable [Module.Finite B.Adic M]

theorem lineInfoSubWhole_eq_lineGauge : lineNoiseFibrePoint P t n ψ l = P.noise (lineGauge t n ψ l) := rfl

theorem norm_lineInfoSubWhole_sq (one : l ψ = 1) (le : t ≤ n) : ‖lineNoiseFibrePoint P t n ψ l‖ ^ 2 = t * B.unit :=
  (norm_infoSubWhole_sub_section_sq P _ (coord_line one le)).trans (B.log_card_digits t)

theorem mass_lineInfoSubWhole (one : l ψ = 1) (le : t ≤ n) : P.mass (lineNoiseFibrePoint P t n ψ l) = -(t * B.unit) :=
  B.log_card_digits t ▸ mass_infoSubWhole_sub_section P _ (coord_line one le)

theorem lineInfoSubWhole_coneAdd_info_shift (one : l ψ = 1) (le : t ≤ k) (le' : k ≤ n) :
    lineNoiseFibrePoint P t n ψ l ∔ P.info (B.shift n k) = P.info fun f => lineGauge t k ψ l (B.shift n k f) := by
  have frame := isFrame_lineGauge one le
  have uniform := frame.right.comp (isUniform_addMonoidHom (B.shift (M := M) n k)) (B.shift_surjective le')
  rw [← P.noise_info_pair_coneAdd_infoSubWhole (Z := fun f => lineGauge t k ψ l (B.shift n k f))
    (isFrame_lineGauge one (le.trans le')).symm
    uniform
    (fun x y e => by simp only [← shift_lineGauge le le', e]), coneAdd_comm, lineInfoSubWhole_eq_lineGauge]
  refine congrArg (· ∔ _) (P.info_congr fun x y => ?_)
  rw [← frame.symm.injective.eq_iff]
  simp only [B.atLevel_shift, B.shift_shift (.inr ⟨le, le'⟩)]

theorem inner_info_shift_lineInfoSubWhole (one : l ψ = 1) (le : t ≤ k) (le' : k ≤ n) :
    ⟪P.info (B.shift n k), lineNoiseFibrePoint P t n ψ l⟫ = -(t * B.unit) := by
  have := P.mass_info_eq_norm_sq fun f => lineGauge t k ψ l (B.shift n k f)
  rw [← lineInfoSubWhole_coneAdd_info_shift P one le le', P.mass_coneAdd, norm_coneAdd_sq, P.mass_info_eq_norm_sq,
    norm_lineInfoSubWhole_sq P one (le.trans le'), mass_lineInfoSubWhole P one (le.trans le'),
    EuclideanCone.inner_comm] at this
  linarith

theorem relabel_act_lineInfoSubWhole {Γ : Type} [Group Γ] (L : AdicRep Γ B) (le : t ≤ n) (g : Γ) (ψ : L.M)
    {l l' : L.M →ₗ[B.Adic] B.Adic} (eq : ∀ f, l' (L.ρ g f) = l f) :
    P.relabel (L.act n g) (lineNoiseFibrePoint P t n ψ l) = lineNoiseFibrePoint P t n (L.ρ g ψ) l' := by
  have (f : L.Reg n) : lineGauge t n (L.ρ g ψ) l' (L.act n g f) = L.act n g (lineGauge t n ψ l f) := by
    induction f using Base.Level.ind
    simp only [L.act_apply, lineGauge_mk le, L.rep_mk, eq, LinearMap.map_sub, LinearMap.map_smul]
  rw [lineInfoSubWhole_eq_lineGauge, lineInfoSubWhole_eq_lineGauge]
  exact P.noise_relabel_infoSubWhole_eq _ fun x y => by rw [this, this, (L.act n g).apply_eq_iff_eq]

theorem isMark_norm_mass_graphInfoSubWhole {A : Type} [AddCommGroup A] [Finite A] (one : l ψ = 1) (h : B.Digits k → A) :
    P.IsMark (graphNoiseFibrePoint P k ψ l h) ∧ ‖graphNoiseFibrePoint P k ψ l h‖ ^ 2 = k * B.unit ∧
      P.mass (graphNoiseFibrePoint P k ψ l h) = -(k * B.unit) := by
  have coord (c : B.Digits k) : ((B.atLevel k l).comp (.fst _ A)) (B.along k ψ c, h c) = c := by simp [one]
  have := And.intro (P.isMark_infoSubWhole_for_noise (isFrame_sub _ coord).right)
    (And.intro (norm_infoSubWhole_sub_section_sq P _ coord) (mass_infoSubWhole_sub_section P _ coord))
  rwa [B.log_card_digits] at this

variable (n) in
def formOver (j : ℕ) (e : M →ₗ[B.Adic] B.Adic) : B.Level M n →+ B.Torus := (B.read j e).comp (B.shift n j)

variable {j : ℕ} {e : M →ₗ[B.Adic] B.Adic}

omit [Module.Finite B.Adic M] in
theorem formOver_mk (le : j ≤ n) (f : M) : formOver n j e (Submodule.Quotient.mk f) = B.frac j (e f) := by
  rw [formOver, AddMonoidHom.comp_apply, shift_mk_of_le le, B.read_mk]

theorem exists_frac_eq {a : B.Torus} (h : B.ϖ ^ j • a = 0) : ∃ c, B.frac j c = a := by
  obtain ⟨f, rfl⟩ := B.exists_read_eq (l := .id) surjective_id h
  induction f using Base.Level.ind with | mk c => exact ⟨c, rfl⟩

theorem le_inner_digit (one : l ψ = 1) (le : t ≤ j) (lt : j + 1 ≤ n) (onto : Surjective e)
    {a : NumberField.RingOfIntegers B.E} (value : algebraMap _ _ a = e ψ) :
    -√(B.holder * B.radius * (‖B.emb a‖ + 1) / 2 ^ (j - t)) ≤
      ⟪P.info fun f => B.round 1 (formOver n (j + 1) e f), lineNoiseFibrePoint P t n ψ l⟫ := by
  let _ := Fintype.ofFinite (B.Level M n)
  have le' : t ≤ n := by omega
  have fills : Fills (j + 1) (formOver n (j + 1) e) := fills_of_translate fun b hb => by
    obtain ⟨c, rfl⟩ := exists_frac_eq hb
    obtain ⟨f, rfl⟩ := onto c
    exact ⟨Submodule.Quotient.mk f, fun x => by rw [map_add, formOver_mk lt]⟩
  have fills₁ := fills.mono (Nat.le_add_left 1 j)
  have fills' : Fills 1 fun f => formOver n (j + 1) e (lineGauge t n ψ l f) := fills_of_translate fun b hb => by
    obtain ⟨c, rfl⟩ := exists_frac_eq hb
    obtain ⟨f, rfl⟩ := onto c
    refine ⟨Submodule.Quotient.mk (B.gen ^ j • f), fun x => ?_⟩
    have : B.shift n t (B.atLevel n l (Submodule.Quotient.mk (B.gen ^ j • f))) = 0 := by
      rw [B.atLevel_mk, shift_mk_of_le le', map_smul, B.mk_eq_zero]
      exact ⟨B.gen ^ (j - t) • l f, by rw [smul_smul, ← pow_add, Nat.add_sub_cancel' le]⟩
    rw [lineGauge, map_add, map_add, this, add_zero, add_sub_right_comm, map_add, formOver_mk lt, map_smul,
      smul_eq_mul, B.frac_pow_mul, lineGauge]
  have near (x : B.Level M n) : B.len 1 (formOver n (j + 1) e x - formOver n (j + 1) e (lineGauge t n ψ l x)) ≤
      B.radius * ‖B.emb a‖ / 2 ^ (j - t) := by
    rw [← map_sub, lineGauge, sub_sub_cancel, mul_one_eq, B.along_mk, formOver_mk lt, map_smul, ← value,
      smul_eq_mul, ← map_mul, B.frac_algebraMap, map_mul, B.emb_integer]
    generalize B.shift n t (B.atLevel n l x) = z
    refine (B.len_toTorus_le _ _).trans (le_trans (le_of_eq (congrArg _ ?_))
      ((B.norm_mul_div_le (B.seed z * B.emb a) le).trans ?_))
    · ext w
      have := B.radix_ne_zero w
      simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      field_simp
      ring
    · grw [norm_mul_le, B.norm_seed_le]
  have small := (P.dist_info_sq_le_entropy fills₁.isUniform_round fills'.isUniform_round _
    fun x y => Points.eq_iff_eq_of_sub_eq).trans (B.exists_holder.choose_spec.2 fills (Nat.le_add_left 1 j) near)
  rw [lineInfoSubWhole_eq_lineGauge]
  refine le_trans (neg_le_neg ?_) (P.noise_neg_dist_sq_le_inner_infoSubWhole fills₁.isUniform_round fills'.isUniform_round
    (isFrame_lineGauge one le').right (fun x y eq => by simp only [eq])
    (by rw [fills₁.logRange_round, fills'.logRange_round]))
  refine (half_le_self (sq_nonneg _)).trans (small.trans (sqrt_le_sqrt ?_))
  have := B.one_le_holder
  have := B.radius_pos
  calc _ ≤ B.holder * (B.radius * ‖B.emb a‖ / 2 ^ (j - t) + B.radius / 2 ^ (j - t)) := by
        change B.holder * _ ≤ _
        gcongr _ * (_ + _ / 2 ^ ?_)
        exacts [one_le_two, by omega]
    _ = _ := by ring

theorem info_coneAdd_digit {ι : Type} [DecidableEq ι] (c : ι → M →ₗ[B.Adic] B.Adic)
    (basis : Bijective fun f i => c i f) {d : ι → ℕ} (le : ∀ i, d i ≤ n) {i : ι} (least : ∀ i', d i ≤ d i')
    (lt : d i + 1 ≤ n) (near : ∀ f, B.gen ∣ e f - c i f) :
    let Z (d : ι → ℕ) := P.info fun f i => formOver n (d i) (c i) f
    Z d ∔ (P.info fun f => B.round 1 (formOver n (d i + 1) e f)) = Z (update d i (d i + 1)) ∧
      ‖Z (update d i (d i + 1))‖ ^ 2 = ‖Z d‖ ^ 2 + B.unit := by
  intro Z
  have value (f : M) : formOver n (d i + 1) e (Submodule.Quotient.mk (B.gen ^ d i • f)) = B.frac 1 (c i f) := by
    rw [formOver_mk lt, map_smul, smul_eq_mul, B.frac_pow_mul, ← sub_eq_zero, ← map_sub, B.frac_eq_zero, pow_one]
    exact near f
  have fills : FillsGiven 1 (formOver n (d i + 1) e) fun f i => formOver n (d i) (c i) f := fun b hb => by
    obtain ⟨x, rfl⟩ := exists_frac_eq hb
    obtain ⟨f, hf⟩ := basis.2 (Pi.single i x)
    have hf (i') : c i' f = (Pi.single i x : ι → _) i' := congrFun hf i'
    refine ⟨.addRight (Submodule.Quotient.mk (B.gen ^ d i • f)), fun y => ⟨?_, funext fun i' => ?_⟩⟩
    · rw [Equiv.coe_addRight, map_add, value, hf, Pi.single_eq_same]
    · dsimp only [Equiv.coe_addRight]
      rw [map_add, formOver_mk (le i'), add_eq_left, B.frac_eq_zero, map_smul, hf]
      obtain rfl | ne := eq_or_ne i' i <;> simp [*]
  have indep := (fills.isIndependent
    (isUniform_addMonoidHom (AddMonoidHom.pi fun i => formOver n (d i) (c i)))).symm
  have sum : Z d ∔ (P.info fun f => B.round 1 (formOver n (d i + 1) e f)) = Z (update d i (d i + 1)) := by
    refine (P.info_eq_coneAdd indep fun x y => ?_).symm
    obtain ⟨w, rfl⟩ := (Equiv.addLeft y).surjective x
    induction w using Base.Level.ind with | mk w => ?_
    have le' (i') : update d i (d i + 1) i' ≤ n := by grind
    simp only [Equiv.coe_addLeft, funext_iff, map_add, add_eq_left, formOver_mk (le _), formOver_mk (le' _),
      B.frac_eq_zero]
    trans (∀ i', B.gen ^ d i' ∣ c i' w) ∧ B.gen ^ (d i + 1) ∣ c i w
    · exact ⟨fun h => ⟨fun i' => (pow_dvd_pow _ (by grind)).trans (h i'), by simpa using h i⟩,
        fun h i' => by obtain rfl | ne := eq_or_ne i' i <;> simp [*]⟩
    refine and_congr_right fun h => ?_
    choose x hx using fun i' => (pow_dvd_pow _ (least i')).trans (h i')
    obtain ⟨f, rfl⟩ := basis.2 x
    obtain rfl : w = B.gen ^ d i • f := basis.1 (funext fun i' => by simpa using hx i')
    have kill : B.ϖ ^ 1 • B.frac 1 (c i f) = 0 := B.smul_read (l := c i) (Submodule.Quotient.mk f)
    rw [value, B.round_add _ kill, add_eq_left, ← B.frac_eq_zero, map_smul, smul_eq_mul, B.frac_pow_mul]
  refine ⟨sum, ?_⟩
  rw [← sum, norm_coneAdd_sq, P.inner_info_eq_zero indep, P.norm_info_sq indep.right, fills.fills.logRange_round]
  simp

end FontaineMazurTheory.Fine.FibrePointBoxesNoise
