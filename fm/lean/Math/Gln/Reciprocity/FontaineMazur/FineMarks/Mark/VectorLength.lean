import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.Defs
import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.Displacement
import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.LatticeVectors
import Gln.Reciprocity.FontaineMazur.FineMarks.PureTraceLattice
import Gln.Reciprocity.FontaineMazur.FineMarks.Descent.ReaderBoxes

noncomputable section

open Real Finset NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes

namespace FontaineMazurTheory.Fine

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {A 𝒮 : Type} [Finite A] [Nonempty A] [Finite 𝒮] [Nonempty 𝒮]
  {t n N L : ℕ} {X ε : ℝ} {γ : Γ} {S : W.Stage}

theorem fills_fst_iff {ξ : A → B.Torus} : (Fills t fun x : A × 𝒮 => ξ x.1) ↔ Fills t ξ := by
  refine ⟨fun h a ha => ?_, Fills.comp_fst⟩
  obtain ⟨σ, hσ⟩ := h a ha
  have (c : B.Torus) : Nonempty ({x // ξ x + a = c} ≃ {x // ξ x = c}) := by
    have := Nat.card_congr (σ.subtypeEquiv (p := fun x => ξ x.1 + a = c) (q := fun x => ξ x.1 = c) (by simp [hσ]))
    rw [Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := (ξ · + a = c))),
      Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := (ξ · = c))), Nat.card_prod, Nat.card_prod] at this
    exact Finite.card_eq.1 (Nat.eq_of_mul_eq_mul_right Nat.card_pos this)
  exact ⟨Equiv.ofFiberEquiv fun c => (this c).some, Equiv.ofFiberEquiv_map (g := ξ) _⟩

theorem modulus_mul (B : Base) (ε : ℝ) {c : ℝ} (h : 0 ≤ c) : B.modulus (ε * c) = c ^ (1 / 4 : ℝ) * B.modulus ε := by
  rw [Base.modulus, Base.modulus, ← mul_assoc, sqrt_mul' _ h, sqrt_mul' _ (sqrt_nonneg c), mul_comm, sqrt_eq_rpow √c,
    sqrt_eq_rpow c, ← rpow_mul h]
  norm_num

section Reader

variable {M : AdicRep Γ B} {R : M.Reader} {Y : Box S.toPoints (M.Reg N)}

variable (R S N t γ) in
theorem exists_isBoxAtFrequencyAndSheet (pos : 0 < X) : ∃ Y : Box S.toPoints (M.Reg N), Y.IsBoxAtFrequencyAndSheet R t X γ := by
  classical
  let r {Ω : Type} [Finite Ω] [Nonempty Ω] (ξ : Ω → B.Torus) := if Fills t ξ then S.reading t ξ else 0
  have is {Ω : Type} [Finite Ω] [Nonempty Ω] (ξ : Ω → M.Reg N) :=
    S.isBarycentre_centre (fun _ g => R.weight g • r fun x => B.read N (R.form g) (ξ x)) one_pos pos γ
  rw [one_mul] at is
  have relabel {A A' : Type} [Finite A] [Nonempty A] [Finite A'] [Nonempty A'] (e : A ≃ A') (ξ : A → B.Torus) :
      S.relabel e (r ξ) = r fun x => ξ (e.symm x) := by
    by_cases h : Fills t ξ
    · simp only [r, if_pos h, if_pos (h.comp_equiv _), S.relabel_reading h]
    · have : ¬Fills t fun x => ξ (e.symm x) := fun k => h (by simpa using k.comp_equiv e)
      simp [r, h, this]
  have fst {A A' : Type} [Finite A] [Nonempty A] [Finite A'] [Nonempty A'] (ξ : A → B.Torus) :
      S.sum (r ξ) 0 = r fun x : A × A' => ξ x.1 := by
    by_cases h : Fills t ξ <;> simp [r, fills_fst_iff, h, S.reading_comp_fst]
  exact ⟨⟨fun ξ => S.centre (fun _ g => R.weight g • r fun x => B.read N (R.form g) (ξ x)) 1 X γ,
    fun e ξ => ((is ξ).relabel e).unique ((is _).congr fun p _ v => by rw [S.relabel_smul, relabel]),
    fun ξ => (is _).unique ((is ξ).sum_zero.congr fun p _ v => by
      rw [← fst fun x => B.read N _ (ξ x), S.smul_sum, EuclideanCone.smul_zero])⟩,
    fun Ω _ _ ξ h => (is ξ).congr fun p _ v => congrArg _ (if_pos (h p v))⟩

theorem Box.IsBoxAtFrequencyAndSheet.pt_eq (h : Y.IsBoxAtFrequencyAndSheet R t X γ) (pos : 0 < X) (le : t ≤ n) {ξ : M.Reg n → M.Reg N}
    (eq : ∀ l f, B.read N l (ξ f) = B.read n l f) : Y.pt ξ = R.box S t n 1 X γ := by
  have a := h ξ
  have b := R.isBarycentre_box S t n one_pos pos γ
  simp only [eq, one_mul] at a b
  exact (a fun _ _ => R.fills le _).unique b

theorem Box.IsBoxAtFrequencyAndSheet.pt_id (h : Y.IsBoxAtFrequencyAndSheet R t X γ) (pos : 0 < X) (le : t ≤ N) : Y.pt id = R.box S t N 1 X γ :=
  h.pt_eq pos le fun _ _ => rfl

theorem Box.IsBoxAtFrequencyAndSheet.pt_relevel (h : Y.IsBoxAtFrequencyAndSheet R t X γ) (pos : 0 < X) (le : t ≤ n) (le' : n ≤ N) :
    Y.pt (B.levelChange₃ M.M n N).toAddMonoidHom = R.box S t n 1 X γ := h.pt_eq pos le fun _ => B.read_levelChange₃ le'

end Reader

variable (W) in
structure Beyond (X : ℝ) : Prop where
  pos : 0 < X
  lt : ∀ p ∈ W.bad, p < X

theorem Beyond.mono {X' : ℝ} (h : Beyond W X) (le : X ≤ X') : Beyond W X' := ⟨h.pos.trans_le le, fun p m => (h.lt p m).trans_le le⟩

theorem eventually_beyond : ∀ᶠ X in Filter.atTop, Beyond W X := by
  filter_upwards [Filter.eventually_gt_atTop 0, W.bad.eventually_all.2 fun p _ => Filter.eventually_gt_atTop (p : ℝ)]
    with X a b using ⟨a, b⟩

theorem Beyond.isFrob (h : Beyond W X) {p} (mem : p ∈ window 1 X) (v : S.Place p) : W.IsFrob p (S.frob v) :=
  S.isFrob (mem_window.1 mem).1 (fun m => (h.lt p m).not_ge (mem_window.1 mem).2.1) v

namespace Member

variable (T : Member B W)

def boundedTrace (X : ℝ) (φ : Γ) : B.Space := (√X ^ T.w)⁻¹ • B.emb (T.trace φ)

theorem norm_boundedTrace_le (h : Beyond W X) {p} (mem : p ∈ window 1 X) (v : S.Place p) :
    ‖T.boundedTrace X (S.frob v)‖ ≤ T.bound * √(exp 1) ^ T.w := by
  have := h.pos
  have := T.one_le_bound
  rw [boundedTrace, _root_.norm_smul, norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  grw [(T.trace_spec (h.isFrob mem v)).2, (mem_window.1 mem).2.2.le, sqrt_mul (exp_pos 1).le]
  exact le_of_eq (by ring)

theorem slope_eq (ι) (X : ℝ) (φ : Γ) : slope ι T.w X (T.trace φ) = Pi.single ι 1 * T.boundedTrace X φ := by
  rw [← Pi.single_mul_left]; simp [slope, boundedTrace, div_eq_inv_mul]

def IsSloped (t : ℕ) (X : ℝ) (γ : Γ) (σ : 𝒮 → B.Space) (η : S.Point (T.Reg n × 𝒮)) : Prop :=
  S.IsBarycentre (window 1 X) X (fun _ v => T.reader.weight (γ⁻¹ * S.frob v) • S.reading t fun x =>
    B.read n (T.reader.form (γ⁻¹ * S.frob v)) x.1 + B.toTorus (σ x.2 * T.boundedTrace X (S.frob v))) η

theorem isSloped_fineMark (ι) (pos : 0 < X) :
    T.IsSloped t X γ (fun z => -B.seed z * Pi.single ι 1) (fineMark T.reader ι T.w T.trace S t n X γ) :=
  (isBarycentre_fineMark _ _ _ _ _ _ _ pos _).congr fun _ _ _ => by
    simp only [fineDatum, AdicRep.Reader.displaced, slope_eq, mul_assoc, neg_mul, map_neg, sub_eq_add_neg]

theorem exists_slopeBound : ∃ C > (0 : ℝ), ∀ {S : W.Stage} {𝒮 : Type} [Finite 𝒮] [Nonempty 𝒮] {t n X γ σ σ' ε}
    {η η' : S.Point (T.Reg n × 𝒮)}, Beyond W X → t ≤ n → T.IsSloped t X γ σ η → T.IsSloped t X γ σ' η' →
    (∀ z, ‖B.radix ^ t * (σ z - σ' z)‖ ≤ ε) → dist η η' ≤ C * B.modulus ε := by
  obtain ⟨C, pos, total⟩ := Descent.exists_total_le W T.reader
  have := T.one_le_bound
  refine ⟨C * (T.bound * √(exp 1) ^ T.w) ^ (1 / 4 : ℝ), by positivity, fun {S _ _ _ t n X γ σ σ' ε _ _} hX le h h' near => ?_⟩
  rw [mul_assoc, ← modulus_mul _ _ (by positivity)]
  refine (h.dist_le h').trans (le_trans ?_ (mul_le_mul_of_nonneg_right (total S hX.pos γ) (B.modulus_nonneg _)))
  rw [← S.integral_mul_const]
  refine S.integral_mono fun p mem v => ?_
  rw [dist_smul_smul]
  refine mul_le_mul_of_nonneg_left (S.dist_reading_le ((T.reader.fills le _).add_snd fun z => B.toTorus (σ z * _))
    ((T.reader.fills le _).add_snd fun z => B.toTorus (σ' z * _)) fun x => ?_) (NNReal.coe_nonneg _)
  rw [add_sub_add_left_eq_sub, ← map_sub, ← sub_mul]
  refine (B.len_toTorus_le ..).trans ?_
  rw [← mul_assoc]
  exact norm_mul_le_of_le (near _) (T.norm_boundedTrace_le hX mem v)

def slopeBound : ℝ := T.exists_slopeBound.choose

theorem slopeBound_pos : 0 < T.slopeBound := T.exists_slopeBound.choose_spec.1

theorem IsSloped.dist_le {T : Member B W} {σ σ'} {η η' : S.Point (T.Reg n × 𝒮)} (h : T.IsSloped t X γ σ η)
    (h' : T.IsSloped t X γ σ' η') (hX : Beyond W X) (le : t ≤ n) (near : ∀ z, ‖B.radix ^ t * (σ z - σ' z)‖ ≤ ε) :
    dist η η' ≤ T.slopeBound * B.modulus ε := T.exists_slopeBound.choose_spec.2 hX le h h' near

variable (L) in
def multiple (a : 𝓞 B.E) : T.M →+ T.Reg (2 * L) := .mk' (fun x => Submodule.Quotient.mk (algebraMap _ B.Adic a • x)) (by simp)

theorem multiple_apply (a x) : T.multiple L a x = Submodule.Quotient.mk (algebraMap _ B.Adic a • x) := rfl

def lengthUnit (L : ℕ) (X : ℝ) : B.Space := √X ^ T.w • (1 / B.radix ^ L)

theorem lengthUnit_mul (q j : ℕ) : T.lengthUnit L (q ^ j * X) = (√q ^ T.w) ^ j • T.lengthUnit L X := by
  have eq : √((q : ℝ) ^ j) = √q ^ j := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), pow_right_comm, sq_sqrt q.cast_nonneg]
  rw [lengthUnit, lengthUnit, smul_smul, sqrt_mul (by positivity), eq, mul_pow, pow_right_comm]

theorem isSloped_displace {Y : Box S.toPoints (T.Reg (2 * L))} (h : Y.IsBoxAtFrequencyAndSheet T.reader t X γ) (hX : Beyond W X) (le : t ≤ n)
    {ξ : T.Reg n → T.Reg (2 * L)} (eq : ∀ l f, B.read (2 * L) l (ξ f) = B.read n l f) (a : 𝒮 → 𝓞 B.E) (ω : 𝓞 B.E) :
    T.IsSloped t X γ (fun z => B.emb (a z) / B.radix ^ L * (T.lengthUnit L X * B.emb ω))
      (Y.pt (displace ξ fun z => T.multiple L (a z) (algebraMap _ B.Adic ω • T.ρ γ⁻¹ T.vec))) := by
  refine (Box.IsReadingBarycentre.displaced h (fun _ _ => by simpa only [eq] using T.reader.fills le _) _).congr fun p mem v => ?_
  simp only [eq, multiple_apply, B.read_mk, map_smul, T.form_mul, ← (T.trace_spec (hX.isFrob mem v)).1, smul_eq_mul,
    ← map_mul, B.frac_algebraMap]
  congr! 5
  have : (√X : ℂ) ≠ 0 := mod_cast (sqrt_pos.2 hX.pos).ne'
  ext w
  have := B.radix_ne_zero w
  simp [lengthUnit, boundedTrace, two_mul, pow_add]; field_simp

def HasLength (β : S.Pairing) (Y : ℕ → Box S.toPoints (T.Reg (2 * L))) (x : T.M) (c η : ℝ) : Prop :=
  ∀ t ≤ L, ∀ ⦃𝒮 : Type⦄ [Finite 𝒮] [Nonempty 𝒮] (a : 𝒮 → 𝓞 B.E) (ε : ℝ), (∀ z, ‖B.radix ^ t * (B.emb (a z) / B.radix ^ L)‖ ≤ ε) →
    (Y t).moved β (fun z => T.multiple L (a z) x) ≤ c * (T.slopeBound * B.modulus ε) + η

theorem HasLength.mono {T : Member B W} {β : S.Pairing} {Y : ℕ → Box S.toPoints (T.Reg (2 * L))} {x c c' η η'}
    (h : T.HasLength β Y x c η) (le : c ≤ c') (le' : η ≤ η') : T.HasLength β Y x c' η' := fun t ht _ _ _ a ε k =>
  (h t ht a ε k).trans (add_le_add (mul_le_mul_of_nonneg_right le (mul_nonneg T.slopeBound_pos.le (B.modulus_nonneg _))) le')

theorem hasLength_vec (β : S.Pairing) {Y : ℕ → Box S.toPoints (T.Reg (2 * L))} (h : ∀ t, (Y t).IsBoxAtFrequencyAndSheet T.reader t X γ)
    (hX : Beyond W X) (ω : 𝓞 B.E) :
    T.HasLength β Y (algebraMap _ B.Adic ω • T.ρ γ⁻¹ T.vec) (‖T.lengthUnit L X * B.emb ω‖ ^ (1 / 4 : ℝ)) 0 := by
  intro t ht 𝒮 _ _ a ε near
  have le : t ≤ 2 * L := by omega
  have is := T.isSloped_displace (h t) hX le (ξ := id) (fun _ _ => rfl) a
  have := (is ω).dist_le (is 0) hX le (ε := ε * ‖T.lengthUnit L X * B.emb ω‖) fun z => by
    rw [map_zero, mul_zero, mul_zero, sub_zero, ← mul_assoc]; exact norm_mul_le_of_le (near z) le_rfl
  simp only [map_zero, _root_.zero_smul, modulus_mul _ _ (_root_.norm_nonneg _)] at this
  exact ((β.gap_le_dist _ _).trans this).trans_eq (by ring)

theorem hasLength_of_isHighIterateCombination (β : S.Pairing) {Y : ℕ → ℕ → Box S.toPoints (T.Reg (2 * L))} {q H D : ℕ} {φ : Γ} {c η : ℝ} {x : T.M}
    (h : ∀ j t, (Y j t).IsBoxAtFrequencyAndSheet T.reader t (q ^ j * X) (φ ^ j)) (hX : ∀ j, Beyond W (q ^ j * X))
    (congruent : ∀ t ≤ L, ∑ j ∈ Icc H D, 2 * β.dis ((Y H t).pt id) ((Y j t).pt id) ≤ η)
    (late : IsHighIterateCombination (T.ρ φ⁻¹) T.vec (1 / 4) (√q ^ T.w) (T.lengthUnit L X) H D c x) : T.HasLength β (Y H) x c η := by
  obtain ⟨ω, rfl, total⟩ := late
  intro t ht 𝒮 _ _ a ε near
  have := mul_nonneg T.slopeBound_pos.le (B.modulus_nonneg ε)
  simp only [map_sum]
  grw [← Finset.sum_fn, Box.moved_sum_le, ← total, ← congruent t ht, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  grw [(Y H t).moved_le_add (Y j t), ← map_pow, inv_pow, T.hasLength_vec β (h j) (hX j) (ω j) t ht a ε near,
    lengthUnit_mul, smul_mul_assoc, _root_.norm_smul, norm_of_nonneg (by positivity), add_zero]

end Member

end FontaineMazurTheory.Fine
