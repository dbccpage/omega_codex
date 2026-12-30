import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LocalParameters
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.HeckePolynomials
section
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor
namespace CongruenceCancellation
open WeightedShifting
variable {p : ℕ} [Fact p.Prime]
theorem cg_mono {K K' : ℕ} {x y : Ql p} (h : Cg p K x y) (hK : K' ≤ K) : Cg p K' x y :=
  h.trans (pow_le_pow_of_le_one (norm_nonneg _) LocalLiftingRing.norm_l.le hK)
theorem cg_trans {K : ℕ} {x y z : Ql p} (h1 : Cg p K x y) (h2 : Cg p K y z) : Cg p K x z := by
  unfold Cg at *
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
theorem cg_symm {K : ℕ} {x y : Ql p} (h : Cg p K x y) : Cg p K y x := by
  unfold Cg at *; rwa [norm_sub_rev]
theorem cg_refl (K : ℕ) (x : Ql p) : Cg p K x x := by
  unfold Cg; rw [sub_self, norm_zero]; positivity
theorem cg_mul_left {K : ℕ} {x y u : Ql p} (h : Cg p K x y) (hu : ‖u‖ ≤ 1) : Cg p K (u * x) (u * y) := by
  unfold Cg at *
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans h
theorem mkT_congr {E' : Cf p} {K : ℕ} (o o' : OE E') (h : Cg p K o o') : NormFunctor.mkT E' K o = NormFunctor.mkT E' K o' := by
  show Ideal.Quotient.mk _ o = Ideal.Quotient.mk _ o'
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  apply LocalLiftingRing.dvd_of_norm
  · push_cast; exact pow_ne_zero _ LocalLiftingRing.l_ne
  · push_cast; rw [norm_pow]; exact h
theorem truncationReduction_mk {E' : Cf p} {K' K : ℕ} (h : K' ≤ K) (o : OE E') : truncationReduction₂ E' h (NormFunctor.mkT E' K o) = NormFunctor.mkT E' K' o := rfl
theorem truncationReduction_truncationReduction {E' : Cf p} {K K' K'' : ℕ} (h : K' ≤ K) (h' : K'' ≤ K') (z : FramedDeformation.Trc E' K) :
    truncationReduction₂ E' h' (truncationReduction₂ E' h z) = truncationReduction₂ E' (h'.trans h) z := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl
theorem truncationReduction_comp {E' : Cf p} {K K' K'' : ℕ} (h : K' ≤ K) (h' : K'' ≤ K') :
    (truncationReduction₂ E' h').comp (truncationReduction₂ E' h) = truncationReduction₂ E' (h'.trans h) :=
  RingHom.ext fun z => truncationReduction_truncationReduction h h' z
theorem sQ_norm {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) (g : H) : ‖sQ s g‖ ≤ 1 := by
  unfold sQ; rw [PadicAlgCl.norm_extends]; exact PadicInt.norm_le_one _
theorem sQ_mul {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) (g h : H) : sQ s (g * h) = sQ s g * sQ s h := by
  unfold sQ; rw [map_mul, Units.val_mul, PadicInt.coe_mul, map_mul]
theorem sQ_one {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) : sQ s (1 : H) = 1 := by
  unfold sQ; simp
def padicIntRingHom (E' : Cf p) : ℤ_[p] →+* OE E' where
  toFun x := ⟨algebraMap ℚ_[p] (Ql p) x, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨IntermediateField.algebraMap_mem E' _, by
    rw [PadicAlgCl.norm_extends]; exact PadicInt.norm_le_one x⟩⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp
theorem coe_padicIntRingHom (E' : Cf p) (x : ℤ_[p]) : ((padicIntRingHom E' x : OE E') : Ql p) = algebraMap ℚ_[p] (Ql p) (x : ℚ_[p]) := rfl
theorem coe_padicIntRingHom_character {H : Type} [Group H] (E' : Cf p) (s : H →* ℤ_[p]ˣ) (g : H) :
    ((padicIntRingHom E' (s g : ℤ_[p]) : OE E') : Ql p) = sQ s g := rfl
theorem norm_padicIntRingHom_unit (E' : Cf p) (u : ℤ_[p]ˣ) : ‖((padicIntRingHom E' (u : ℤ_[p]) : OE E') : Ql p)‖ = 1 := by
  rw [coe_padicIntRingHom, PadicAlgCl.norm_extends, PadicInt.padic_norm_e_of_padicInt]
  exact PadicInt.isUnit_iff.1 u.isUnit
theorem norm_nat_le_iff (n k : ℕ) : ‖(n : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ k ↔ p ^ k ∣ n := by
  have h1 : (n : Ql p) = algebraMap ℚ_[p] (Ql p) ((n : ℤ) : ℚ_[p]) := by simp
  have h2 : (p : Ql p) = algebraMap ℚ_[p] (Ql p) (p : ℚ_[p]) := by simp
  rw [h1, h2, PadicAlgCl.norm_extends, PadicAlgCl.norm_extends, Padic.norm_p]
  have := Padic.norm_int_le_pow_iff_dvd (p := p) (n : ℤ) k
  rw [show ((p : ℝ)⁻¹) ^ k = (p : ℝ) ^ (-(k : ℤ)) by rw [zpow_neg, zpow_natCast, inv_pow], this]
  exact_mod_cast Int.natCast_dvd_natCast
theorem cancel_fac {E' : Cf p} {K₁ K' L : ℕ} (h : K' ≤ K₁) (hL : K' + L ≤ K₁) (d : OE E')
    (hd : ‖(p : Ql p)‖ ^ L ≤ ‖(d : Ql p)‖) (z : FramedDeformation.Trc E' K₁) (hz : NormFunctor.mkT E' K₁ d * z = 0) : truncationReduction₂ E' h z = 0 := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective z
  change NormFunctor.mkT E' K₁ d * NormFunctor.mkT E' K₁ o = 0 at hz
  rw [← map_mul] at hz
  change Ideal.Quotient.mk _ (d * o) = 0 at hz
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hz
  have hn := LocalLiftingRing.norm_of_dvd hz
  change truncationReduction₂ E' h (NormFunctor.mkT E' K₁ o) = 0
  rw [truncationReduction_mk]
  change Ideal.Quotient.mk _ o = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  apply LocalLiftingRing.dvd_of_norm
  · push_cast; exact pow_ne_zero _ LocalLiftingRing.l_ne
  have hp0 : 0 < ‖(p : Ql p)‖ := norm_pos_iff.2 LocalLiftingRing.l_ne
  push_cast at hn ⊢
  rw [norm_mul, norm_pow] at hn
  rw [norm_pow]
  have h3 : ‖(p : Ql p)‖ ^ K₁ ≤ ‖(p : Ql p)‖ ^ (K' + L) := pow_le_pow_of_le_one (norm_nonneg _) LocalLiftingRing.norm_l.le hL
  rw [pow_add] at h3
  have h4 : ‖(p : Ql p)‖ ^ L * ‖(o : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ L * ‖(p : Ql p)‖ ^ K' := by
    calc ‖(p : Ql p)‖ ^ L * ‖(o : Ql p)‖ ≤ ‖(d : Ql p)‖ * ‖(o : Ql p)‖ :=
          mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      _ ≤ _ := hn.trans (by rw [mul_comm]; exact h3)
  exact le_of_mul_le_mul_left h4 (pow_pos hp0 L)
theorem twisted_identity_of_consecutive {R : Type} [CommRing R] (u : Rˣ) (a b x y : R) (m : ℕ) (j₀ : ℤ)
    (h0 : ((u ^ ((m : ℤ) + 2 * j₀) : Rˣ) : R) * a + b = ((u ^ ((m : ℤ) + 2 * j₀) : Rˣ) : R) * x + y)
    (h1 : ((u ^ ((m : ℤ) + 2 * j₀ + 2) : Rˣ) : R) * a + b = ((u ^ ((m : ℤ) + 2 * j₀ + 2) : Rˣ) : R) * x + y) (j : ℤ) :
    a * ((u ^ ((m : ℤ) + j) : Rˣ) : R) + b * ((u ^ (-j) : Rˣ) : R) =
      x * ((u ^ ((m : ℤ) + j) : Rˣ) : R) + y * ((u ^ (-j) : Rˣ) : R) := by
  set U : ℤ → R := fun z => ((u ^ z : Rˣ) : R) with hU
  have hadd : ∀ z z', U (z + z') = U z * U z' := fun z z' => by simp [hU, zpow_add]
  have hzero : U 0 = 1 := by simp [hU]
  have h2 : U 2 * (a - x) = a - x := by
    have e1 : U ((m : ℤ) + 2 * j₀ + 2) = U ((m : ℤ) + 2 * j₀) * U 2 := hadd _ _
    have e2 : U (-((m : ℤ) + 2 * j₀)) * U ((m : ℤ) + 2 * j₀) = 1 := by rw [← hadd]; simp [hzero]
    have h0' : U ((m : ℤ) + 2 * j₀) * a + b = U ((m : ℤ) + 2 * j₀) * x + y := h0
    have h1' : U ((m : ℤ) + 2 * j₀ + 2) * a + b = U ((m : ℤ) + 2 * j₀ + 2) * x + y := h1
    rw [e1] at h1'
    linear_combination U (-((m : ℤ) + 2 * j₀)) * (h1' - h0') - (U 2 * (a - x) - (a - x)) * e2
  have hr : ∀ r : ℤ, U (2 * r) * (a - x) = a - x := by
    intro r
    induction r using Int.induction_on with
    | zero => simp [hzero]
    | succ r ih => rw [show 2 * ((r : ℤ) + 1) = 2 * r + 2 by ring, hadd, mul_comm (U (2 * r)), mul_assoc, ih, h2]
    | pred r ih =>
      have : U (2 * (-(r : ℤ) - 1)) * U 2 = U (2 * -(r : ℤ)) := by rw [← hadd]; ring_nf
      calc U (2 * (-(r : ℤ) - 1)) * (a - x) = U (2 * (-(r : ℤ) - 1)) * (U 2 * (a - x)) := by rw [h2]
        _ = U (2 * -(r : ℤ)) * (a - x) := by rw [← mul_assoc, this]
        _ = a - x := ih
  have h0' : U ((m : ℤ) + 2 * j₀) * a + b = U ((m : ℤ) + 2 * j₀) * x + y := h0
  have e3 : U ((m : ℤ) + j) = U (-j) * (U ((m : ℤ) + 2 * j₀) * U (2 * (j - j₀))) := by
    rw [← hadd, ← hadd]; congr 1; ring
  show a * U ((m : ℤ) + j) + b * U (-j) = x * U ((m : ℤ) + j) + y * U (-j)
  rw [e3]
  linear_combination U (-j) * h0' + U (-j) * U ((m : ℤ) + 2 * j₀) * hr (j - j₀)
end CongruenceCancellation
end NormFunctor
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor
namespace TwistedGramCongruence
open WeightedShifting CongruenceCancellation
variable {p : ℕ} [Fact p.Prime]
theorem not_cg_nat {n k : ℕ} (hn : ¬ p ^ k ∣ n - 1) : ¬ Cg p k (n : Ql p) 1 := by
  have h1 : 1 ≤ n := by
    by_contra h; apply hn; rw [show n - 1 = 0 by omega]; exact dvd_zero _
  unfold Cg
  rw [show (n : Ql p) - 1 = ((n - 1 : ℕ) : Ql p) by rw [Nat.cast_sub h1]; simp, norm_nat_le_iff]
  exact hn
theorem le_norm_nat {n k : ℕ} (hn : ¬ p ^ k ∣ n - 1) : ‖(p : Ql p)‖ ^ k ≤ ‖(n : Ql p) - 1‖ :=
  le_of_lt (not_le.1 (not_cg_nat hn))
theorem prime_notMem_asIdeal_of_notMem {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)} {w : Pl F} (hS : OkS p S) (hw : w ∉ S) :
    (p : 𝓞 F) ∉ w.asIdeal := fun h => hw (Finset.mem_coe.1 (hS.2 h))
theorem chi_frob {F : Fld} [NumberField F] {χ : G →* ℤ_[p]ˣ} (hχ : IsCyc F χ) {w : Pl F} {P : Ideal Zb} {φ : G}
    (hp : (p : 𝓞 F) ∉ w.asIdeal) (hw : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob F P φ) (k : ℕ) :
    ((χ (φ⁻¹ ^ k) : ℤ_[p]ˣ) : ℤ_[p]) = ((Ideal.absNorm w.asIdeal ^ k : ℕ) : ℤ_[p]) := by
  rw [map_pow, Units.val_pow_eq_pow_val, hχ.frob w P φ hp hw hφ]; push_cast; rfl
theorem sQ_nat {H : Type} [Group H] (s : H →* ℤ_[p]ˣ) (g : H) (n : ℕ) (h : ((s g : ℤ_[p]ˣ) : ℤ_[p]) = (n : ℤ_[p])) :
    sQ s g = (n : Ql p) := by
  unfold sQ; rw [h]; simp
theorem sH_apply {F : Fld} (χ : G →* ℤ_[p]ˣ) (g : ↥(Gal F)) : GaloisTraceStatements.sH F χ g = χ (g : G) ^ 2 := rfl
theorem sQ_sH {F : Fld} (χ : G →* ℤ_[p]ˣ) (g : ↥(Gal F)) : sQ (GaloisTraceStatements.sH F χ) g = sQ χ (g : G) ^ 2 := by
  unfold sQ; rw [sH_apply, Units.val_pow_eq_pow_val, PadicInt.coe_pow, map_pow]
theorem sigma_ex {F : Fld} [NumberField F] {c : ℕ} {χ : G →* ℤ_[p]ˣ} (hχ : IsCyc F χ) (hB : IsLargePrimeExponent F p c 2) :
    ∃ σ : ↥(Gal F), (∀ e : ℕ, 0 < e → GaloisTraceStatements.sH F χ σ ^ e ≠ 1) ∧ ¬ Cg p (c + 1) (sQ (GaloisTraceStatements.sH F χ) σ) 1 ∧
      ¬ Cg p (c + 1) (sQ (GaloisTraceStatements.sH F χ) (σ * σ)) 1 := by
  obtain ⟨w, hp, hw⟩ := hB
  obtain ⟨P, hPm, hPu⟩ := WeilDeligneTheory.exists_over F w
  have := hPm
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
  have hov : TameTaylorWilesSystems.Ov w P := ⟨hPm, hPu⟩
  have h1 := hw 1 one_pos (by norm_num)
  have h2 := hw 2 two_pos le_rfl
  set σ : ↥(Gal F) := ⟨φ⁻¹, inv_mem hφ.1⟩ with hσ
  have hs : ∀ k : ℕ, ((GaloisTraceStatements.sH F χ σ ^ k : ℤ_[p]ˣ) : ℤ_[p]) = ((Ideal.absNorm w.asIdeal ^ (2 * k) : ℕ) : ℤ_[p]) := by
    intro k
    rw [sH_apply, ← pow_mul, ← map_pow]
    have := chi_frob hχ hp hov hφ (2 * k)
    simpa [hσ] using this
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro e he h
    have h3 := hs e
    rw [h, Units.val_one] at h3
    have h4 : Ideal.absNorm w.asIdeal ^ (2 * e) = 1 := by exact_mod_cast h3.symm
    have h5 : Ideal.absNorm w.asIdeal = 1 := (Nat.pow_eq_one.1 h4).resolve_right (by omega)
    apply h1; rw [h5]; simp
  · have := sQ_nat (GaloisTraceStatements.sH F χ) σ _ (by simpa only [pow_one, mul_one] using hs 1)
    rw [this]; exact not_cg_nat h1
  · have := sQ_nat (GaloisTraceStatements.sH F χ) (σ * σ) _ (by rw [map_mul, ← pow_two]; exact hs 2)
    rw [this]; exact not_cg_nat h2
theorem gen_one {F : Fld} {m : ℕ} {R : Rep m (Ol p)} (hR : IsHom (Gal F) R) : AutomorphyLiftingStatement.gen R 1 = 1 := by
  have h := hR 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  have h' : R 1 = 1 := mul_left_cancel (h.symm.trans (mul_one _).symm)
  unfold AutomorphyLiftingStatement.gen; rw [h', map_one]
theorem gen_mul {F : Fld} {m : ℕ} {R : Rep m (Ol p)} (hR : IsHom (Gal F) R) {a b : G} (ha : a ∈ Gal F) (hb : b ∈ Gal F) :
    AutomorphyLiftingStatement.gen R (a * b) = AutomorphyLiftingStatement.gen R a * AutomorphyLiftingStatement.gen R b := by
  unfold AutomorphyLiftingStatement.gen; rw [hR a ha b hb, map_mul]
def integralRepMatrix {F : Fld} {m : ℕ} (E : Cf p) (R : Rep m (Ol p)) (hent : ∀ g ∈ Gal F, ∀ i i', (AutomorphyLiftingStatement.gen R g).val i i' ∈ OE E)
    (g : ↥(Gal F)) : Matrix (Fin m) (Fin m) (OE E) :=
  Matrix.of fun i i' => ⟨(AutomorphyLiftingStatement.gen R g).val i i', hent g g.2 i i'⟩
theorem integralRepMatrix_map_subtype {F : Fld} {m : ℕ} (E : Cf p) (R : Rep m (Ol p)) (hent : ∀ g ∈ Gal F, ∀ i i', (AutomorphyLiftingStatement.gen R g).val i i' ∈ OE E)
    (g : ↥(Gal F)) : (integralRepMatrix E R hent g).map (OE E).subtype = (AutomorphyLiftingStatement.gen R g).val := by
  ext i i'; rfl
theorem integralRepMatrix_mul {F : Fld} {m : ℕ} (E : Cf p) (R : Rep m (Ol p)) (hent : ∀ g ∈ Gal F, ∀ i i', (AutomorphyLiftingStatement.gen R g).val i i' ∈ OE E)
    (hR : IsHom (Gal F) R) (a b : ↥(Gal F)) : integralRepMatrix E R hent (a * b) = integralRepMatrix E R hent a * integralRepMatrix E R hent b := by
  apply Matrix.map_injective (f := (OE E).subtype) Subtype.val_injective
  dsimp only
  rw [Matrix.map_mul, integralRepMatrix_map_subtype, integralRepMatrix_map_subtype, integralRepMatrix_map_subtype]
  change (AutomorphyLiftingStatement.gen R ((a : G) * b)).val = _
  rw [gen_mul hR a.2 b.2, Units.val_mul]
theorem integralRepMatrix_one {F : Fld} {m : ℕ} (E : Cf p) (R : Rep m (Ol p)) (hent : ∀ g ∈ Gal F, ∀ i i', (AutomorphyLiftingStatement.gen R g).val i i' ∈ OE E)
    (hR : IsHom (Gal F) R) : integralRepMatrix E R hent 1 = 1 := by
  apply Matrix.map_injective (f := (OE E).subtype) Subtype.val_injective
  dsimp only
  rw [integralRepMatrix_map_subtype, Matrix.map_one _ (map_zero _) (map_one _)]
  change (AutomorphyLiftingStatement.gen R (1 : G)).val = 1
  rw [gen_one hR, Units.val_one]
def twistedMatrixHom {F : Fld} {m : ℕ} (E : Cf p) (R : Rep m (Ol p)) (χ : G →* ℤ_[p]ˣ) (n : ℤ)
    (hent : ∀ g ∈ Gal F, ∀ i i', (AutomorphyLiftingStatement.gen R g).val i i' ∈ OE E) (hR : IsHom (Gal F) R) :
    ↥(Gal F) →* Matrix (Fin m) (Fin m) (OE E) where
  toFun g := padicIntRingHom E ((χ (g : G) ^ n : ℤ_[p]ˣ) : ℤ_[p]) • integralRepMatrix E R hent g
  map_one' := by simp [integralRepMatrix_one E R hent hR]
  map_mul' a b := by
    rw [integralRepMatrix_mul E R hent hR, smul_mul_smul_comm, ← map_mul, ← Units.val_mul, ← mul_zpow]
    congr 3
    simp
theorem twistedMatrixHom_apply {F : Fld} {m : ℕ} (E : Cf p) (R : Rep m (Ol p)) (χ : G →* ℤ_[p]ˣ) (n : ℤ)
    (hent : ∀ g ∈ Gal F, ∀ i i', (AutomorphyLiftingStatement.gen R g).val i i' ∈ OE E) (hR : IsHom (Gal F) R) (g : ↥(Gal F)) :
    twistedMatrixHom E R χ n hent hR g = padicIntRingHom E ((χ (g : G) ^ n : ℤ_[p]ˣ) : ℤ_[p]) • integralRepMatrix E R hent g := rfl
theorem coe_padicIntRingHom_zpow (E : Cf p) (u : ℤ_[p]ˣ) (n : ℤ) :
    ((padicIntRingHom E ((u ^ n : ℤ_[p]ˣ) : ℤ_[p]) : OE E) : Ql p) = (algebraMap ℚ_[p] (Ql p) ((u : ℤ_[p]) : ℚ_[p])) ^ n := by
  let f : ℤ_[p]ˣ →* (Ql p)ˣ := Units.map ((algebraMap ℚ_[p] (Ql p)).comp PadicInt.Coe.ringHom : ℤ_[p] →* Ql p)
  have h1 : ∀ v : ℤ_[p]ˣ, ((padicIntRingHom E (v : ℤ_[p]) : OE E) : Ql p) = ((f v : (Ql p)ˣ) : Ql p) := fun v => rfl
  rw [h1, map_zpow, Units.val_zpow_eq_zpow_val]
  rfl
theorem twistedMatrixHom_trace {F : Fld} {m : ℕ} (E : Cf p) (R : Rep m (Ol p)) (χ : G →* ℤ_[p]ˣ) (n : ℤ)
    (hent : ∀ g ∈ Gal F, ∀ i i', (AutomorphyLiftingStatement.gen R g).val i i' ∈ OE E) (hR : IsHom (Gal F) R) (g : ↥(Gal F)) :
    (((twistedMatrixHom E R χ n hent hR g).trace : OE E) : Ql p) = sQ χ (g : G) ^ n * (AutomorphyLiftingStatement.gen R g).val.trace := by
  rw [twistedMatrixHom_apply, Matrix.trace_smul, smul_eq_mul, Subring.coe_mul, coe_padicIntRingHom_zpow, ← integralRepMatrix_map_subtype E R hent g]
  congr 1
  simp [Matrix.trace]
theorem twistedMatrixHom_entry {F : Fld} {m : ℕ} (E : Cf p) (R : Rep m (Ol p)) (χ : G →* ℤ_[p]ˣ) (n : ℤ)
    (hent : ∀ g ∈ Gal F, ∀ i i', (AutomorphyLiftingStatement.gen R g).val i i' ∈ OE E) (hR : IsHom (Gal F) R) (g : ↥(Gal F)) (i i' : Fin m) :
    ((twistedMatrixHom E R χ n hent hR g i i' : OE E) : Ql p) = sQ χ (g : G) ^ n * (AutomorphyLiftingStatement.gen R g).val i i' := by
  rw [twistedMatrixHom_apply, Matrix.smul_apply, smul_eq_mul, Subring.coe_mul, coe_padicIntRingHom_zpow]
  rfl
theorem gram_tw {F : Fld} [NumberField F] {m a : ℕ} (E : Cf p) (R : Rep m (Ol p)) {χ : G →* ℤ_[p]ˣ} (n : ℤ)
    (hent : ∀ g ∈ Gal F, ∀ i i', (AutomorphyLiftingStatement.gen R g).val i i' ∈ OE E) (hR : IsHom (Gal F) R) (hχ : IsCyc F χ)
    {g : Fin m × Fin m → G} (hg : RepGramDetValuationLe F R a g) :
    GramDetValuationLe (twistedMatrixHom E R χ n hent hR) a (fun k => ⟨g k, (hg.1 k).1⟩) ∧ ∀ k, GaloisTraceStatements.sH F χ ⟨g k, (hg.1 k).1⟩ = 1 := by
  refine ⟨?_, fun k => by rw [sH_apply]; simp [hχ.inf _ (hg.1 k)]⟩
  unfold GramDetValuationLe
  have h : ∀ k l, (((twistedMatrixHom E R χ n hent hR (⟨g k, (hg.1 k).1⟩ * ⟨g l, (hg.1 l).1⟩)).trace : OE E) : Ql p) =
      (AutomorphyLiftingStatement.gen R (g k * g l)).val.trace := by
    intro k l
    rw [twistedMatrixHom_trace]
    have h1 : χ (g k * g l) = 1 := hχ.inf _ (mul_mem (hg.1 k) (hg.1 l))
    have h2 : sQ χ (g k * g l) = 1 := by unfold sQ; rw [h1]; simp
    change sQ χ (g k * g l) ^ n * _ = _
    rw [h2, one_zpow, one_mul]
    rfl
  simp only [h]
  exact hg.2
end TwistedGramCongruence
end NormFunctor
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor
namespace TruncatedCharacterPowers
open WeightedShifting CongruenceCancellation TwistedGramCongruence
variable {p : ℕ} [Fact p.Prime]
def characterModPrimePow (E' : Cf p) (K : ℕ) (χ : G →* ℤ_[p]ˣ) : G →* (FramedDeformation.Trc E' K)ˣ :=
  (Units.map ((NormFunctor.mkT E' K).comp (padicIntRingHom E')).toMonoidHom).comp χ
theorem characterModPrimePow_zpow (E' : Cf p) (K : ℕ) (χ : G →* ℤ_[p]ˣ) (g : G) (n : ℤ) :
    ((characterModPrimePow E' K χ g ^ n : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K (padicIntRingHom E' ((χ g ^ n : ℤ_[p]ˣ) : ℤ_[p])) := by
  have : characterModPrimePow E' K χ g ^ n = Units.map ((NormFunctor.mkT E' K).comp (padicIntRingHom E')).toMonoidHom (χ g ^ n) := by
    rw [map_zpow]; rfl
  rw [this]; rfl
theorem characterModPrimePow_val (E' : Cf p) (K : ℕ) (χ : G →* ℤ_[p]ˣ) (g : G) :
    ((characterModPrimePow E' K χ g : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K (padicIntRingHom E' (χ g : ℤ_[p])) := rfl
theorem truncationReduction_characterModPrimePow_zpow (E' : Cf p) {K K' : ℕ} (h : K' ≤ K) (χ : G →* ℤ_[p]ˣ) (g : G) (n : ℤ) :
    truncationReduction₂ E' h ((characterModPrimePow E' K χ g ^ n : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) = ((characterModPrimePow E' K' χ g ^ n : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K') := by
  rw [characterModPrimePow_zpow, characterModPrimePow_zpow]; rfl
def twistExtendByOne {F : Fld} {m : ℕ} (E' : Cf p) (K : ℕ) (χ : G →* ℤ_[p]ˣ) (n : ℤ)
    (r : ↥(Gal F) →* Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (g : G) : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K) :=
  if h : g ∈ Gal F then ((characterModPrimePow E' K χ g ^ n : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) • r ⟨g, h⟩ else 1
def matrixTruncationReduction {m K K' : ℕ} (E' : Cf p) (h : K' ≤ K) (f : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (g : G) :
    Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K') := (truncationReduction₂ E' h).mapMatrix (f g)
section
variable {F : Fld} {m : ℕ} {E' : Cf p} {K : ℕ} {χ : G →* ℤ_[p]ˣ} {n : ℤ} {r : ↥(Gal F) →* Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)}
theorem twistExtendByOne_of_mem {g : G} (hg : g ∈ Gal F) :
    twistExtendByOne E' K χ n r g = ((characterModPrimePow E' K χ g ^ n : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) • r ⟨g, hg⟩ := dif_pos hg
theorem isHom_twistExtendByOne : IsHom (Gal F) (twistExtendByOne E' K χ n r) := by
  intro a ha b hb
  rw [twistExtendByOne_of_mem ha, twistExtendByOne_of_mem hb, twistExtendByOne_of_mem (mul_mem ha hb), smul_mul_smul_comm, ← Units.val_mul,
    ← mul_zpow (characterModPrimePow E' K χ a) (characterModPrimePow E' K χ b) n, ← map_mul, ← map_mul r]
  rfl
theorem twistExtendByOne_one : twistExtendByOne E' K χ n r 1 = 1 := by
  rw [twistExtendByOne_of_mem (one_mem _)]
  have : (⟨1, one_mem _⟩ : ↥(Gal F)) = 1 := rfl
  rw [this, map_one, map_one, one_zpow, Units.val_one, one_smul]
theorem isHom_matrixTruncationReduction_twist {K' : ℕ} (h : K' ≤ K) : IsHom (Gal F) (matrixTruncationReduction E' h (twistExtendByOne E' K χ n r)) := by
  intro a ha b hb; unfold matrixTruncationReduction; rw [isHom_twistExtendByOne a ha b hb, map_mul]
theorem matrixTruncationReduction_twist_one {K' : ℕ} (h : K' ≤ K) : matrixTruncationReduction E' h (twistExtendByOne E' K χ n r) 1 = 1 := by
  unfold matrixTruncationReduction; rw [twistExtendByOne_one, map_one]
theorem twistExtendByOne_eq_one {g : G} (hg : g ∈ Gal F) (hχ : Cg p K (sQ χ g) 1) (hr : r ⟨g, hg⟩ = 1) : twistExtendByOne E' K χ n r g = 1 := by
  have hk : characterModPrimePow E' K χ g = 1 := Units.ext (by
    rw [characterModPrimePow_val, Units.val_one, ← map_one (NormFunctor.mkT E' K)]
    apply mkT_congr
    rw [OneMemClass.coe_one]
    exact hχ)
  rw [twistExtendByOne_of_mem hg, hr, hk, one_zpow, Units.val_one, one_smul]
end
theorem inv_one {H : Type} [Group H] {M' : Type} [Monoid M'] {s : H →* ℤ_[p]ˣ} {K : ℕ} {E' : Cf p} {t : ℕ → H → OE E'}
    {r : H →* M'} (hinv : ∀ g g', Cg p K (sQ s g) (sQ s g') → (∀ i ≤ 1, ∀ h, Cg p K (t i (g * h)) (t i (g' * h))) → r g = r g')
    (g : H) (hs : Cg p K (sQ s g) 1) (ht : ∀ i ≤ 1, ∀ h, Cg p K (t i (g * h)) (t i h)) : r g = 1 := by
  have := hinv g 1 (by rwa [sQ_one]) (by simpa using ht)
  rwa [map_one] at this
theorem cg_sq {K : ℕ} {x : Ql p} (h : Cg p K x 1) (hx : ‖x‖ ≤ 1) : Cg p K (x ^ 2) 1 := by
  unfold Cg at *
  rw [show x ^ 2 - 1 = (x + 1) * (x - 1) by ring, norm_mul]
  have : ‖x + 1‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by simp))
  exact (mul_le_of_le_one_left (norm_nonneg _) this).trans h
end TruncatedCharacterPowers
end NormFunctor
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor
namespace CoefficientExtensionNearness
open WeightedShifting CongruenceCancellation TwistedGramCongruence TruncatedCharacterPowers
variable {p : ℕ} [Fact p.Prime]
section
variable {F : Fld} {m : ℕ} {E' : Cf p} {K K₁ K' : ℕ} {χ : G →* ℤ_[p]ˣ} {t : ℕ → ↥(Gal F) → OE E'}
  {r : ↥(Gal F) →* Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K₁)}
theorem smooth_matrixTruncationReduction_twist (hK : K₁ ≤ K) (h : K' ≤ K₁) (n : ℤ)
    (hinv : ∀ g g' : ↥(Gal F), Cg p K (sQ (GaloisTraceStatements.sH F χ) g) (sQ (GaloisTraceStatements.sH F χ) g') →
      (∀ i ≤ 1, ∀ h, Cg p K (t i (g * h)) (t i (g' * h))) → r g = r g')
    (N₁ : Fld) (hN₁ : FiniteDimensional ℚ N₁)
    (ht : ∀ g h : ↥(Gal F), (g : G) ∈ Gal N₁ → ∀ i ≤ 1, Cg p K (t i (g * h)) (t i h))
    (N₂ : Fld) (hN₂ : FiniteDimensional ℚ N₂) (hc : ∀ g ∈ Gal N₂, Cg p K (sQ χ g) 1) :
    LocalLiftingRing.Sm (Gal F) (matrixTruncationReduction E' h (twistExtendByOne E' K₁ χ n r)) := by
  refine ⟨N₁ ⊔ N₂, inferInstance, fun g hg hgN => ?_⟩
  have h1 : g ∈ Gal N₁ := IntermediateField.fixingSubgroup_le (le_sup_left : N₁ ≤ N₁ ⊔ N₂) hgN
  have h2 : g ∈ Gal N₂ := IntermediateField.fixingSubgroup_le (le_sup_right : N₂ ≤ N₁ ⊔ N₂) hgN
  have hr : r ⟨g, hg⟩ = 1 := inv_one hinv ⟨g, hg⟩ (by rw [sQ_sH]; exact cg_sq (hc g h2) (sQ_norm χ g))
    (fun i hi h' => ht ⟨g, hg⟩ h' h1 i hi)
  unfold matrixTruncationReduction
  rw [twistExtendByOne_eq_one hg (cg_mono (hc g h2) hK) hr, map_one]
theorem notP_of {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)} {w : Pl F} {P : Ideal Zb} (hS : OkS p S)
    (hw : w ∉ S) (hov : TameTaylorWilesSystems.Ov w P) : (p : Zb) ∉ P := by
  intro hp
  apply prime_notMem_asIdeal_of_notMem hS hw
  rw [← hov.2, Ideal.under, Ideal.mem_comap, map_natCast]
  exact hp
theorem matrixTruncationReduction_twist_eq_one_on_inertia [NumberField F] [IsCMField F] (hK : K₁ ≤ K) (h : K' ≤ K₁) (n : ℤ) (hχ : IsCyc F χ)
    (hinv : ∀ g g' : ↥(Gal F), Cg p K (sQ (GaloisTraceStatements.sH F χ) g) (sQ (GaloisTraceStatements.sH F χ) g') →
      (∀ i ≤ 1, ∀ h, Cg p K (t i (g * h)) (t i (g' * h))) → r g = r g')
    {S : Finset (Pl F)} (hS : OkS p S) {w : Pl F} {P : Ideal Zb} (hw : w ∉ S) (hov : TameTaylorWilesSystems.Ov w P)
    (ht : ∀ g h : ↥(Gal F), (g : G) ∈ Ine P → ∀ i ≤ 1, Cg p K (t i (g * h)) (t i h)) :
    ∀ g ∈ Ine P ⊓ Gal F, matrixTruncationReduction E' h (twistExtendByOne E' K₁ χ n r) g = 1 := by
  intro g hg
  have h1 : χ g = 1 := hχ.unr P hov.1 (notP_of hS hw hov) g hg.1
  have h2 : sQ χ g = 1 := by unfold sQ; rw [h1]; simp
  have hr : r ⟨g, hg.2⟩ = 1 := inv_one hinv ⟨g, hg.2⟩ (by rw [sQ_sH]; change Cg p K (sQ χ g ^ 2) 1; rw [h2, one_pow]; exact cg_refl _ _)
    (fun i hi h' => ht ⟨g, hg.2⟩ h' hg.1 i hi)
  unfold matrixTruncationReduction
  rw [twistExtendByOne_eq_one hg.2 (by rw [h2]; exact cg_refl _ _) hr, map_one]
theorem near_ext {M₀ : ℕ} (h : K' ≤ K₁) {E : Cf p} (R : Rep m (Ol p)) (n n' : ℤ) (hn : n' = -n)
    (hent : ∀ g ∈ Gal F, ∀ i i', (AutomorphyLiftingStatement.gen R g).val i i' ∈ OE E) (hR : IsHom (Gal F) R)
    (hnear : ∀ g i i', ∃ o : OE E', NormFunctor.mkT E' K₁ o = r g i i' ∧ Cg p M₀ o ((twistedMatrixHom E R χ n hent hR g i i' : OE E) : Ql p)) :
    RepCongruentModPrimePow F M₀ (matrixTruncationReduction E' h (twistExtendByOne E' K₁ χ n' r)) R := by
  intro g hg i i'
  obtain ⟨o, ho, hc⟩ := hnear ⟨g, hg⟩ i i'
  refine ⟨padicIntRingHom E' ((χ g ^ n' : ℤ_[p]ˣ) : ℤ_[p]) * o, ?_, ?_⟩
  · unfold matrixTruncationReduction
    rw [twistExtendByOne_of_mem hg, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, characterModPrimePow_zpow, ← ho,
      ← map_mul, truncationReduction_mk]
  · have hne : sQ χ g ≠ 0 := by
      intro h0
      have := norm_padicIntRingHom_unit E' (χ g)
      rw [coe_padicIntRingHom_character, h0, norm_zero] at this
      exact zero_ne_one this
    have e1 : ((padicIntRingHom E' ((χ g ^ n' : ℤ_[p]ˣ) : ℤ_[p]) : OE E') : Ql p) = sQ χ g ^ n' := coe_padicIntRingHom_zpow E' (χ g) n'
    rw [twistedMatrixHom_entry] at hc
    have := cg_mul_left hc (LocalLiftingRing.nle (padicIntRingHom E' ((χ g ^ n' : ℤ_[p]ˣ) : ℤ_[p])))
    rw [e1] at this
    rw [Subring.coe_mul, e1]
    convert this using 1
    rw [← mul_assoc, ← zpow_add₀ hne, hn, neg_add_cancel, zpow_zero, one_mul]
theorem trip_redM_extT [NumberField F] (h : K' ≤ K₁) (n₁ n₂ : ℤ) (r₂ : ↥(Gal F) →* Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K₁))
    (hs1 : LocalLiftingRing.Sm (Gal F) (matrixTruncationReduction E' h (twistExtendByOne E' K₁ χ n₁ r))) (hs2 : LocalLiftingRing.Sm (Gal F) (matrixTruncationReduction E' h (twistExtendByOne E' K₁ χ n₂ r₂))) :
    Trip F χ (matrixTruncationReduction E' h (twistExtendByOne E' K₁ χ n₁ r)) (matrixTruncationReduction E' h (twistExtendByOne E' K₁ χ n₂ r₂)) (characterModPrimePow E' K' χ) :=
  ⟨⟨isHom_matrixTruncationReduction_twist h, matrixTruncationReduction_twist_one h, hs1⟩, ⟨isHom_matrixTruncationReduction_twist h, matrixTruncationReduction_twist_one h, hs2⟩, fun g => ⟨padicIntRingHom E' (χ g : ℤ_[p]), rfl, rfl⟩⟩
end
end CoefficientExtensionNearness
end NormFunctor
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor
namespace CharacterFrobeniusValues
open WeightedShifting CongruenceCancellation TwistedGramCongruence TruncatedCharacterPowers
variable {p : ℕ} [Fact p.Prime]
theorem core_alg {R : Type} [CommRing R] (U : Rˣ) (z : ℤ) (k : ℕ) (A B Ta Tb : R)
    (h0 : ((U ^ z : Rˣ) : R) * Ta + Tb = B + A)
    (h1 : ((U ^ (z + 2 * k) : Rˣ) : R) * Ta + Tb = B + (U : R) ^ (2 * k) * A) :
    ((U : R) ^ (2 * k) - 1) * (((U ^ (-z) : Rˣ) : R) * A - Ta) = 0 ∧ ((U : R) ^ (2 * k) - 1) * (B - Tb) = 0 := by
  have hVW : ((U ^ (-z) : Rˣ) : R) * ((U ^ z : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  have hX : ((U ^ (z + 2 * k) : Rˣ) : R) = ((U ^ z : Rˣ) : R) * (U : R) ^ (2 * k) := by
    rw [zpow_add, Units.val_mul]
    congr 1
  rw [hX] at h1
  constructor
  · linear_combination (-((U ^ (-z) : Rˣ) : R)) * (h1 - h0) + ((U : R) ^ (2 * k) - 1) * Ta * hVW
  · linear_combination (-((U : R) ^ (2 * k))) * h0 + h1
section
variable {F : Fld} [NumberField F] [IsCMField F] {m : ℕ} {E E' : Cf p} {K K₁ : ℕ} {χ : G →* ℤ_[p]ˣ}
  {t : ℕ → ↥(Gal F) → OE E'} {r r₂ : ↥(Gal F) →* Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K₁)}
theorem kap_frob (hχ : IsCyc F χ) {w : Pl F} {P : Ideal Zb} {φ : G} (hp : (p : 𝓞 F) ∉ w.asIdeal) (hov : TameTaylorWilesSystems.Ov w P)
    (hφ : IsFrob F P φ) (K₂ : ℕ) :
    ((characterModPrimePow E' K₂ χ φ⁻¹ : (FramedDeformation.Trc E' K₂)ˣ) : FramedDeformation.Trc E' K₂) = (Ideal.absNorm w.asIdeal : ℕ) := by
  rw [characterModPrimePow_val]
  have := chi_frob hχ hp hov hφ 1
  rw [pow_one, pow_one] at this
  rw [this, map_natCast, map_natCast]
theorem frob_i {S : Finset (Pl F)} {E₀ : Fld} (hS : OkS p S) (hK : K₁ ≤ K) (hχ : IsCyc F χ)
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (j₀ : ℤ)
    (hA : ∀ i ≤ 2 * m + 1, ∀ g, ∃ o : OE E', (o : Ql p) = sQ (GaloisTraceStatements.sH F χ) g ∧
      NormFunctor.mkT E' K₁ (t i g) = (r₂ g).trace + NormFunctor.mkT E' K₁ o ^ i * (r g).trace)
    (hF : ∀ (w : Pl F) (P : Ideal Zb) (φ : G) (hφ : IsFrob F P φ) (u : (FramedDeformation.Trc E' K)ˣ) (k i : ℕ), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w →
      TameTaylorWilesSystems.Ov w P → (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) → i ≤ 2 * m + 1 →
      NormFunctor.mkT E' K (t i ⟨φ⁻¹ ^ k, pow_mem (inv_mem hφ.1) k⟩) =
        (u ^ ((k : ℤ) * ((m : ℤ) + 2 * j₀ + 2 * i)) : (FramedDeformation.Trc E' K)ˣ) *
          (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)) ^ k).trace +
        (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)) ^ k).trace)
    {w : Pl F} {P : Ideal Zb} {φ : G} (hw : w ∉ S) (hsp : UnitarySimilitudeShimura.SplitE E₀ w) (hov : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob F P φ)
    (k i : ℕ) (hi : i ≤ 2 * m + 1) :
    ((characterModPrimePow E' K₁ χ φ⁻¹ ^ ((k : ℤ) * ((m : ℤ) + 2 * j₀ + 2 * i)) : (FramedDeformation.Trc E' K₁)ˣ) : FramedDeformation.Trc E' K₁) *
        truncationReduction₂ E' hK (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)) ^ k).trace +
      truncationReduction₂ E' hK (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)) ^ k).trace =
    (r₂ ⟨φ⁻¹, inv_mem hφ.1⟩ ^ k).trace +
      ((characterModPrimePow E' K₁ χ φ⁻¹ : (FramedDeformation.Trc E' K₁)ˣ) : FramedDeformation.Trc E' K₁) ^ (2 * k * i) * (r ⟨φ⁻¹, inv_mem hφ.1⟩ ^ k).trace := by
  have hp := prime_notMem_asIdeal_of_notMem hS hw
  have h1 := hF w P φ hφ (characterModPrimePow E' K χ φ⁻¹) k i hw hsp hov (kap_frob hχ hp hov hφ K) hi
  have h2 := congrArg (truncationReduction₂ E' hK) h1
  rw [truncationReduction_mk, map_add, map_mul, truncationReduction_characterModPrimePow_zpow] at h2
  rw [← h2]
  obtain ⟨o, ho, h3⟩ := hA i hi ⟨φ⁻¹ ^ k, pow_mem (inv_mem hφ.1) k⟩
  have hg : (⟨φ⁻¹ ^ k, pow_mem (inv_mem hφ.1) k⟩ : ↥(Gal F)) = ⟨φ⁻¹, inv_mem hφ.1⟩ ^ k := rfl
  rw [h3, hg, map_pow, map_pow]
  congr 2
  have ho' : o = padicIntRingHom E' ((GaloisTraceStatements.sH F χ (⟨φ⁻¹, inv_mem hφ.1⟩ ^ k) : ℤ_[p]ˣ) : ℤ_[p]) := Subtype.ext (by rw [ho]; rfl)
  have hc : (χ ((⟨φ⁻¹, inv_mem hφ.1⟩ ^ k : ↥(Gal F)) : G) ^ 2 : ℤ_[p]ˣ) = χ φ⁻¹ ^ (2 * k) := by
    rw [show (((⟨φ⁻¹, inv_mem hφ.1⟩ : ↥(Gal F)) ^ k : ↥(Gal F)) : G) = φ⁻¹ ^ k from rfl, map_pow, ← pow_mul, mul_comm]
  rw [ho', sH_apply, characterModPrimePow_val, hc, Units.val_pow_eq_pow_val, map_pow, map_pow, ← pow_mul]
end
end CharacterFrobeniusValues
end NormFunctor
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor
namespace FrobeniusPairTraces
open WeightedShifting CongruenceCancellation TwistedGramCongruence TruncatedCharacterPowers CharacterFrobeniusValues
variable {p : ℕ} [Fact p.Prime]
theorem tr_map {R S : Type} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S) (A : Matrix (Fin m) (Fin m) R) :
    (f.mapMatrix A).trace = f A.trace := by
  simp [Matrix.trace, map_sum]
theorem nontrivial_trc_of_pos (E' : Cf p) {K : ℕ} (hK : 0 < K) : Nontrivial (FramedDeformation.Trc E' K) := by
  refine Ideal.Quotient.nontrivial_iff.2 ?_
  rw [Ne, Ideal.span_singleton_eq_top]
  intro hu
  have := (isUnit_pow_iff (by omega)).1 hu
  exact (LocalLiftingRing.unit_iff.1 this) LocalLiftingRing.norm_natCast_coefficientRing_lt_one
section
variable {F : Fld} [NumberField F] [IsCMField F] {m : ℕ} {E E' : Cf p} {K K₁ : ℕ} {χ : G →* ℤ_[p]ˣ}
  {t : ℕ → ↥(Gal F) → OE E'} {r r₂ : ↥(Gal F) →* Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K₁)}
theorem trExtA {φ : G} (hφ : φ⁻¹ ∈ Gal F) (n : ℤ) (k : ℕ) :
    (twistExtendByOne E' K₁ χ (-n) r φ⁻¹ ^ k).trace =
      ((characterModPrimePow E' K₁ χ φ⁻¹ ^ (-((k : ℤ) * n)) : (FramedDeformation.Trc E' K₁)ˣ) : FramedDeformation.Trc E' K₁) * (r ⟨φ⁻¹, hφ⟩ ^ k).trace := by
  rw [twistExtendByOne_of_mem hφ, smul_pow, Matrix.trace_smul, smul_eq_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
  congr 3
  ring
theorem trExtB {φ : G} (hφ : φ⁻¹ ∈ Gal F) (k : ℕ) : (twistExtendByOne E' K₁ χ 0 r₂ φ⁻¹ ^ k).trace = (r₂ ⟨φ⁻¹, hφ⟩ ^ k).trace := by
  rw [twistExtendByOne_of_mem hφ, zpow_zero, Units.val_one, one_smul]
theorem frob_pair {S : Finset (Pl F)} {E₀ : Fld} (hS : OkS p S) (hK : K₁ ≤ K) (hχ : IsCyc F χ)
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (j₀ : ℤ)
    (hA : ∀ i ≤ 2 * m + 1, ∀ g, ∃ o : OE E', (o : Ql p) = sQ (GaloisTraceStatements.sH F χ) g ∧
      NormFunctor.mkT E' K₁ (t i g) = (r₂ g).trace + NormFunctor.mkT E' K₁ o ^ i * (r g).trace)
    (hF : ∀ (w : Pl F) (P : Ideal Zb) (φ : G) (hφ : IsFrob F P φ) (u : (FramedDeformation.Trc E' K)ˣ) (k i : ℕ), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w →
      TameTaylorWilesSystems.Ov w P → (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) → i ≤ 2 * m + 1 →
      NormFunctor.mkT E' K (t i ⟨φ⁻¹ ^ k, pow_mem (inv_mem hφ.1) k⟩) =
        (u ^ ((k : ℤ) * ((m : ℤ) + 2 * j₀ + 2 * i)) : (FramedDeformation.Trc E' K)ˣ) *
          (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)) ^ k).trace +
        (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)) ^ k).trace)
    {w : Pl F} {P : Ideal Zb} {φ : G} (hw : w ∉ S) (hsp : UnitarySimilitudeShimura.SplitE E₀ w) (hov : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob F P φ) (k : ℕ) :
    (((characterModPrimePow E' K₁ χ φ⁻¹ : (FramedDeformation.Trc E' K₁)ˣ) : FramedDeformation.Trc E' K₁) ^ (2 * k) - 1) *
        ((twistExtendByOne E' K₁ χ (-((m : ℤ) + 2 * j₀)) r φ⁻¹ ^ k).trace -
          truncationReduction₂ E' hK (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)) ^ k).trace) = 0 ∧
    (((characterModPrimePow E' K₁ χ φ⁻¹ : (FramedDeformation.Trc E' K₁)ˣ) : FramedDeformation.Trc E' K₁) ^ (2 * k) - 1) *
        ((twistExtendByOne E' K₁ χ 0 r₂ φ⁻¹ ^ k).trace -
          truncationReduction₂ E' hK (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)) ^ k).trace) = 0 := by
  have e0 := frob_i (r := r) (r₂ := r₂) hS hK hχ x j₀ hA hF hw hsp hov hφ k 0 (by omega)
  have e1 := frob_i (r := r) (r₂ := r₂) hS hK hχ x j₀ hA hF hw hsp hov hφ k 1 (by omega)
  simp only [Nat.cast_zero, mul_zero, add_zero, pow_zero, one_mul, Nat.cast_one, mul_one] at e0 e1
  rw [show (k : ℤ) * ((m : ℤ) + 2 * j₀ + 2) = (k : ℤ) * ((m : ℤ) + 2 * j₀) + 2 * (k : ℤ) by ring] at e1
  rw [add_comm ((r₂ _ ^ k).trace)] at e0
  have := core_alg (characterModPrimePow E' K₁ χ φ⁻¹) ((k : ℤ) * ((m : ℤ) + 2 * j₀)) k _ _ _ _ (by rw [e0]; ring) e1
  rw [trExtA (inv_mem hφ.1), trExtB (inv_mem hφ.1)]
  exact this
theorem trace_at_comparison_place {S : Finset (Pl F)} {E₀ : Fld} {c K' : ℕ} (hS : OkS p S) (hK : K₁ ≤ K) (h : K' ≤ K₁) (hK' : K' ≤ K)
    (hc : K' + (c + 1) ≤ K₁) (hm : 0 < m) (hχ : IsCyc F χ) (hT : GaloisTraceStatements.CmpTr)
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (j₀ : ℤ)
    (hA : ∀ i ≤ 2 * m + 1, ∀ g, ∃ o : OE E', (o : Ql p) = sQ (GaloisTraceStatements.sH F χ) g ∧
      NormFunctor.mkT E' K₁ (t i g) = (r₂ g).trace + NormFunctor.mkT E' K₁ o ^ i * (r g).trace)
    (hF : ∀ (w : Pl F) (P : Ideal Zb) (φ : G) (hφ : IsFrob F P φ) (u : (FramedDeformation.Trc E' K)ˣ) (k i : ℕ), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w →
      TameTaylorWilesSystems.Ov w P → (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) → i ≤ 2 * m + 1 →
      NormFunctor.mkT E' K (t i ⟨φ⁻¹ ^ k, pow_mem (inv_mem hφ.1) k⟩) =
        (u ^ ((k : ℤ) * ((m : ℤ) + 2 * j₀ + 2 * i)) : (FramedDeformation.Trc E' K)ˣ) *
          (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)) ^ k).trace +
        (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)) ^ k).trace)
    {w : Pl F} (hw : w ∈ ComparisonPlaces₃ p c E₀ S) {P : Ideal Zb} {φ : G} (hov : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob F P φ) :
    (matrixTruncationReduction E' h (twistExtendByOne E' K₁ χ (-((m : ℤ) + 2 * j₀)) r) φ⁻¹).trace = truncationReduction₂ E' hK' (xv x w true 1) ∧
    (matrixTruncationReduction E' h (twistExtendByOne E' K₁ χ 0 r₂) φ⁻¹).trace = truncationReduction₂ E' hK' (xv x (cP w) false 1) := by
  obtain ⟨hwS, -, hsp, hq⟩ := hw
  have hp := prime_notMem_asIdeal_of_notMem hS hwS
  obtain ⟨h1, h2⟩ := frob_pair (r := r) (r₂ := r₂) hS hK hχ x j₀ hA hF hwS hsp hov hφ 1
  simp only [pow_one] at h1 h2
  have hq1 : ((padicIntRingHom E' (χ φ⁻¹ : ℤ_[p]) : OE E') : Ql p) = (Ideal.absNorm w.asIdeal : Ql p) := by
    rw [coe_padicIntRingHom_character, sQ_nat χ φ⁻¹ (Ideal.absNorm w.asIdeal) (by simpa using chi_frob hχ hp hov hφ 1)]
  have hd : ‖(p : Ql p)‖ ^ (c + 1) ≤ ‖((padicIntRingHom E' (χ φ⁻¹ : ℤ_[p]) ^ 2 - 1 : OE E') : Ql p)‖ := by
    have := le_norm_nat (p := p) (show ¬ p ^ (c + 1) ∣ Ideal.absNorm w.asIdeal ^ 2 - 1 from hq)
    push_cast at this
    push_cast
    rwa [hq1]
  have hmk : NormFunctor.mkT E' K₁ (padicIntRingHom E' (χ φ⁻¹ : ℤ_[p]) ^ 2 - 1) =
      ((characterModPrimePow E' K₁ χ φ⁻¹ : (FramedDeformation.Trc E' K₁)ˣ) : FramedDeformation.Trc E' K₁) ^ (2 * 1) - 1 := by
    rw [map_sub, map_pow, map_one, characterModPrimePow_val]
  have c1 := cancel_fac h (by omega) _ hd _ (by rw [hmk]; exact h1)
  have c2 := cancel_fac h (by omega) _ hd _ (by rw [hmk]; exact h2)
  rw [map_sub, sub_eq_zero, truncationReduction_truncationReduction] at c1 c2
  constructor
  · unfold matrixTruncationReduction; rw [tr_map, c1, hT _ m _ _ hm]
  · unfold matrixTruncationReduction; rw [tr_map, c2, hT _ m _ _ hm]
end
end FrobeniusPairTraces
end NormFunctor
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor
namespace CompanionMatrixCharpoly
open WeightedShifting CongruenceCancellation TwistedGramCongruence TruncatedCharacterPowers CharacterFrobeniusValues FrobeniusPairTraces
variable {p : ℕ} [Fact p.Prime]
theorem companionMatrix_map₃ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) (Q : Polynomial R) :
    companionMatrix₂ m (Q.map f) = f.mapMatrix (companionMatrix₂ m Q) := by
  ext i j
  simp only [companionMatrix₂, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
  split_ifs <;> simp
theorem charpoly_gen {E' : Cf p} {m K K₁ K' L f : ℕ} (hK : K₁ ≤ K) (h : K' ≤ K₁) (hK' : K' ≤ K) (hpos : 0 < K₁)
    (hCf : ∀ (L K K' : ℕ) (hK : K' ≤ K) (E' : Cf p) (Y : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))
      (P : Polynomial (FramedDeformation.Trc E' K)) (d : ℕ → OE E'), K' + L + f ≤ K → P.Monic → P.natDegree = m →
      (∀ k, 1 ≤ k → k ≤ m → ‖(p : Ql p)‖ ^ L ≤ ‖(d k : Ql p)‖) →
      (∀ k, 1 ≤ k → k ≤ m → NormFunctor.mkT E' K (d k) * ((Y ^ k).trace - (companionMatrix₂ m P ^ k).trace) = 0) →
      Y.charpoly.map (truncationReduction₂ E' hK) = P.map (truncationReduction₂ E' hK))
    (hf : K' + L + f ≤ K₁) (Y : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K₁)) (q : ℕ) (tt : ℕ → FramedDeformation.Trc E' K) (ht0 : tt 0 = 1)
    (d : ℕ → OE E') (hd : ∀ k, 1 ≤ k → k ≤ m → ‖(p : Ql p)‖ ^ L ≤ ‖(d k : Ql p)‖)
    (hrel : ∀ k, 1 ≤ k → k ≤ m →
      NormFunctor.mkT E' K₁ (d k) * ((Y ^ k).trace - truncationReduction₂ E' hK (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m q tt) ^ k).trace) = 0) :
    ((truncationReduction₂ E' h).mapMatrix Y).charpoly = (UnitarySimilitudeShimura.hpoly m q tt).map (truncationReduction₂ E' hK') := by
  have := nontrivial_trc_of_pos E' hpos
  have hP : (UnitarySimilitudeShimura.hpoly m q tt).map (truncationReduction₂ E' hK) = UnitarySimilitudeShimura.hpoly m q (truncationReduction₂ E' hK ∘ tt) := UnitarySimilitudeShimura.CC.hpoly_map _ _ _ _
  have h0 : (truncationReduction₂ E' hK ∘ tt) 0 = 1 := by simp [ht0]
  have hc := hCf L K₁ K' h E' Y ((UnitarySimilitudeShimura.hpoly m q tt).map (truncationReduction₂ E' hK)) d hf
    (by rw [hP]; exact NonPolarizableAndCovers.J.HeckePolynomialRootsResultant.hpoly_monic _ _ _ h0) (by rw [hP]; exact NonPolarizableAndCovers.J.HeckePolynomialRootsResultant.hpoly_natDegree _ _ _ h0) hd
    (fun k h1 h2 => by rw [companionMatrix_map₃, ← map_pow, tr_map]; exact hrel k h1 h2)
  rw [RingHom.mapMatrix_apply, Matrix.charpoly_map, hc, Polynomial.map_map, truncationReduction_comp]
theorem truncationReduction_characterModPrimePow (E' : Cf p) {K K' : ℕ} (h : K' ≤ K) (χ : G →* ℤ_[p]ˣ) (g : G) :
    truncationReduction₂ E' h ((characterModPrimePow E' K χ g : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) = ((characterModPrimePow E' K' χ g : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K') := by
  rw [characterModPrimePow_val, characterModPrimePow_val]; rfl
section
variable {F : Fld} [NumberField F] [IsCMField F] {m : ℕ} {E E' : Cf p} {K K₁ : ℕ} {χ : G →* ℤ_[p]ˣ}
  {t : ℕ → ↥(Gal F) → OE E'} {r r₂ : ↥(Gal F) →* Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K₁)}
theorem norm_pow_le_norm_character_pow_sub_one (hχ : IsCyc F χ) {w : Pl F} {P : Ideal Zb} {φ : G} (hp : (p : 𝓞 F) ∉ w.asIdeal) (hov : TameTaylorWilesSystems.Ov w P)
    (hφ : IsFrob F P φ) {L k : ℕ} (hq : ¬ p ^ L ∣ Ideal.absNorm w.asIdeal ^ (2 * k) - 1) :
    ‖(p : Ql p)‖ ^ L ≤ ‖((padicIntRingHom E' (χ φ⁻¹ : ℤ_[p]) ^ (2 * k) - 1 : OE E') : Ql p)‖ := by
  have hq1 : ((padicIntRingHom E' (χ φ⁻¹ : ℤ_[p]) : OE E') : Ql p) = (Ideal.absNorm w.asIdeal : Ql p) := by
    rw [coe_padicIntRingHom_character, sQ_nat χ φ⁻¹ (Ideal.absNorm w.asIdeal) (by simpa using chi_frob hχ hp hov hφ 1)]
  have := le_norm_nat (p := p) hq
  push_cast at this
  push_cast
  rwa [hq1]
theorem mk_character_pow_sub_one {K₂ : ℕ} (g : G) (k : ℕ) :
    NormFunctor.mkT E' K₂ (padicIntRingHom E' (χ g : ℤ_[p]) ^ (2 * k) - 1) = ((characterModPrimePow E' K₂ χ g : (FramedDeformation.Trc E' K₂)ˣ) : FramedDeformation.Trc E' K₂) ^ (2 * k) - 1 := by
  rw [map_sub, map_pow, map_one, characterModPrimePow_val]
end
end CompanionMatrixCharpoly
end NormFunctor
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor
namespace TwistedTraceIdentities
open WeightedShifting CongruenceCancellation TwistedGramCongruence TruncatedCharacterPowers CharacterFrobeniusValues FrobeniusPairTraces CompanionMatrixCharpoly
variable {p : ℕ} [Fact p.Prime]
section
variable {F : Fld} [NumberField F] [IsCMField F] {m : ℕ} {E E' : Cf p} {K K₁ K' : ℕ} {χ : G →* ℤ_[p]ˣ}
  {t : ℕ → ↥(Gal F) → OE E'} {r r₂ : ↥(Gal F) →* Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K₁)}
  {S : Finset (Pl F)} {E₀ : Fld} {x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K} {j₀ : ℤ}
theorem charpoly_both {c f : ℕ} (hS : OkS p S) (hK : K₁ ≤ K) (h : K' ≤ K₁) (hK' : K' ≤ K) (hχ : IsCyc F χ)
    (hf : K' + (c + m + 1) + f ≤ K₁)
    (hCf : ∀ (L K K' : ℕ) (hK : K' ≤ K) (E' : Cf p) (Y : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))
      (P : Polynomial (FramedDeformation.Trc E' K)) (d : ℕ → OE E'), K' + L + f ≤ K → P.Monic → P.natDegree = m →
      (∀ k, 1 ≤ k → k ≤ m → ‖(p : Ql p)‖ ^ L ≤ ‖(d k : Ql p)‖) →
      (∀ k, 1 ≤ k → k ≤ m → NormFunctor.mkT E' K (d k) * ((Y ^ k).trace - (companionMatrix₂ m P ^ k).trace) = 0) →
      Y.charpoly.map (truncationReduction₂ E' hK) = P.map (truncationReduction₂ E' hK))
    (hA : ∀ i ≤ 2 * m + 1, ∀ g, ∃ o : OE E', (o : Ql p) = sQ (GaloisTraceStatements.sH F χ) g ∧
      NormFunctor.mkT E' K₁ (t i g) = (r₂ g).trace + NormFunctor.mkT E' K₁ o ^ i * (r g).trace)
    (hF : ∀ (w : Pl F) (P : Ideal Zb) (φ : G) (hφ : IsFrob F P φ) (u : (FramedDeformation.Trc E' K)ˣ) (k i : ℕ), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w →
      TameTaylorWilesSystems.Ov w P → (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) → i ≤ 2 * m + 1 →
      NormFunctor.mkT E' K (t i ⟨φ⁻¹ ^ k, pow_mem (inv_mem hφ.1) k⟩) =
        (u ^ ((k : ℤ) * ((m : ℤ) + 2 * j₀ + 2 * i)) : (FramedDeformation.Trc E' K)ˣ) *
          (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)) ^ k).trace +
        (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)) ^ k).trace)
    {w : Pl F} {P : Ideal Zb} {φ : G} (hw : w ∉ S) (hsp : UnitarySimilitudeShimura.SplitE E₀ w) (hov : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob F P φ)
    (hq : ∀ k : ℕ, 0 < k → k ≤ m → ¬ p ^ (c + m + 1) ∣ Ideal.absNorm w.asIdeal ^ (2 * k) - 1) :
    (matrixTruncationReduction E' h (twistExtendByOne E' K₁ χ (-((m : ℤ) + 2 * j₀)) r) φ⁻¹).charpoly =
        (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)).map (truncationReduction₂ E' hK') ∧
      (matrixTruncationReduction E' h (twistExtendByOne E' K₁ χ 0 r₂) φ⁻¹).charpoly =
        (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)).map (truncationReduction₂ E' hK') := by
  have hp := prime_notMem_asIdeal_of_notMem hS hw
  have hpos : 0 < K₁ := by omega
  have hd : ∀ k, 1 ≤ k → k ≤ m → ‖(p : Ql p)‖ ^ (c + m + 1) ≤
      ‖((padicIntRingHom E' (χ φ⁻¹ : ℤ_[p]) ^ (2 * k) - 1 : OE E') : Ql p)‖ :=
    fun k h1 h2 => norm_pow_le_norm_character_pow_sub_one hχ hp hov hφ (hq k (by omega) h2)
  have hpair := fun k => frob_pair (r := r) (r₂ := r₂) hS hK hχ x j₀ hA hF hw hsp hov hφ k
  unfold matrixTruncationReduction
  constructor
  · exact charpoly_gen hK h hK' hpos hCf hf (twistExtendByOne E' K₁ χ (-((m : ℤ) + 2 * j₀)) r φ⁻¹) (Ideal.absNorm w.asIdeal) (xv x w true)
      (by simp [xv]) (fun k => padicIntRingHom E' (χ φ⁻¹ : ℤ_[p]) ^ (2 * k) - 1) hd
      (fun k h1 h2 => by rw [mk_character_pow_sub_one]; exact (hpair k).1)
  · exact charpoly_gen hK h hK' hpos hCf hf (twistExtendByOne E' K₁ χ 0 r₂ φ⁻¹) (Ideal.absNorm w.asIdeal) (xv x (cP w) false)
      (by simp [xv]) (fun k => padicIntRingHom E' (χ φ⁻¹ : ℤ_[p]) ^ (2 * k) - 1) hd
      (fun k h1 h2 => by rw [mk_character_pow_sub_one]; exact (hpair k).2)
theorem twisted_trace_identity_all (hS : OkS p S) (hK : K₁ ≤ K) (h : K' ≤ K₁) (hK' : K' ≤ K) (hm : 0 < m) (hχ : IsCyc F χ)
    (hT : GaloisTraceStatements.CmpTr)
    (hA : ∀ i ≤ 2 * m + 1, ∀ g, ∃ o : OE E', (o : Ql p) = sQ (GaloisTraceStatements.sH F χ) g ∧
      NormFunctor.mkT E' K₁ (t i g) = (r₂ g).trace + NormFunctor.mkT E' K₁ o ^ i * (r g).trace)
    (hF : ∀ (w : Pl F) (P : Ideal Zb) (φ : G) (hφ : IsFrob F P φ) (u : (FramedDeformation.Trc E' K)ˣ) (k i : ℕ), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w →
      TameTaylorWilesSystems.Ov w P → (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) → i ≤ 2 * m + 1 →
      NormFunctor.mkT E' K (t i ⟨φ⁻¹ ^ k, pow_mem (inv_mem hφ.1) k⟩) =
        (u ^ ((k : ℤ) * ((m : ℤ) + 2 * j₀ + 2 * i)) : (FramedDeformation.Trc E' K)ˣ) *
          (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)) ^ k).trace +
        (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)) ^ k).trace) (j : ℤ) :
    TrId E₀ S (fun w => truncationReduction₂ E' hK' (xv x w true 1)) (fun w => truncationReduction₂ E' hK' (xv x (cP w) false 1))
      (matrixTruncationReduction E' h (twistExtendByOne E' K₁ χ (-((m : ℤ) + 2 * j₀)) r)) (matrixTruncationReduction E' h (twistExtendByOne E' K₁ χ 0 r₂)) (characterModPrimePow E' K' χ) j := by
  intro w P φ hw hsp hov hφ
  have hφ' : φ⁻¹ ∈ Gal F := inv_mem hφ.1
  have e0 := frob_i (r := r) (r₂ := r₂) hS hK hχ x j₀ hA hF hw hsp hov hφ 1 0 (by omega)
  have e1 := frob_i (r := r) (r₂ := r₂) hS hK hχ x j₀ hA hF hw hsp hov hφ 1 1 (by omega)
  rw [show ((1 : ℕ) : ℤ) * ((m : ℤ) + 2 * j₀ + 2 * ((0 : ℕ) : ℤ)) = (m : ℤ) + 2 * j₀ by push_cast; ring] at e0
  rw [show ((1 : ℕ) : ℤ) * ((m : ℤ) + 2 * j₀ + 2 * ((1 : ℕ) : ℤ)) = (m : ℤ) + 2 * j₀ + 2 by push_cast; ring] at e1
  simp only [pow_one, mul_zero, pow_zero, one_mul, mul_one] at e0 e1
  replace e0 := congrArg (truncationReduction₂ E' h) e0
  replace e1 := congrArg (truncationReduction₂ E' h) e1
  simp only [map_add, map_mul, map_pow, truncationReduction_characterModPrimePow_zpow, truncationReduction_characterModPrimePow, truncationReduction_truncationReduction, hT _ m _ _ hm] at e0 e1
  have trr : (matrixTruncationReduction E' h (twistExtendByOne E' K₁ χ (-((m : ℤ) + 2 * j₀)) r) φ⁻¹).trace =
      ((characterModPrimePow E' K' χ φ⁻¹ ^ (-((m : ℤ) + 2 * j₀)) : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K') * truncationReduction₂ E' h (r ⟨φ⁻¹, hφ'⟩).trace := by
    unfold matrixTruncationReduction; rw [tr_map, twistExtendByOne_of_mem hφ', Matrix.trace_smul, smul_eq_mul, map_mul, truncationReduction_characterModPrimePow_zpow]
  have trr₂ : (matrixTruncationReduction E' h (twistExtendByOne E' K₁ χ 0 r₂) φ⁻¹).trace = truncationReduction₂ E' h (r₂ ⟨φ⁻¹, hφ'⟩).trace := by
    unfold matrixTruncationReduction; rw [tr_map, twistExtendByOne_of_mem hφ', zpow_zero, Units.val_one, one_smul]
  set u := characterModPrimePow E' K' χ φ⁻¹
  have hinv : ((u ^ ((m : ℤ) + 2 * j₀) : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K') *
      ((u ^ (-((m : ℤ) + 2 * j₀)) : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K') = 1 := by
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  have hinv2 : ((u ^ ((m : ℤ) + 2 * j₀ + 2) : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K') *
      ((u ^ (-((m : ℤ) + 2 * j₀)) : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K') = (u : FramedDeformation.Trc E' K') ^ 2 := by
    rw [← Units.val_mul, ← zpow_add, show (m : ℤ) + 2 * j₀ + 2 + -((m : ℤ) + 2 * j₀) = ((2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, Units.val_pow_eq_pow_val]
  refine twisted_identity_of_consecutive u _ _ _ _ m j₀ ?_ ?_ j
  · rw [trr, trr₂]
    linear_combination e0 - truncationReduction₂ E' h (r ⟨φ⁻¹, hφ'⟩).trace * hinv
  · rw [trr, trr₂]
    linear_combination e1 - truncationReduction₂ E' h (r ⟨φ⁻¹, hφ'⟩).trace * hinv2
end
end TwistedTraceIdentities
end NormFunctor
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
theorem glue_holds : WeightedShifting.GaloisTraceStatements.Glue := by
  intro hG hR hC hT p _ m a₀ hm
  obtain ⟨e, hRe⟩ := hR p m a₀ hm
  obtain ⟨f, hCf⟩ := hC p m
  refine ⟨e, ?_⟩
  intro F _ _ ι E₀ E R' R₂ g₁ g₂ χ c j₀ hB hBig hE hχ hR1 hR2 hEnt hG1 hG2 M K' heM
  have hent1 : ∀ g ∈ Gal F, ∀ i i', (AutomorphyLiftingStatement.gen R' g).val i i' ∈ OE E := fun g hg i i' => (hEnt g hg i i').1
  have hent2 : ∀ g ∈ Gal F, ∀ i i', (AutomorphyLiftingStatement.gen R₂ g).val i i' ∈ OE E := fun g hg i i' => (hEnt g hg i i').2
  obtain ⟨σ, hσ1, hσ2, hσ3⟩ := NormFunctor.TwistedGramCongruence.sigma_ex hχ hBig
  obtain ⟨hGA1, hs1⟩ := NormFunctor.TwistedGramCongruence.gram_tw E R' ((m : ℤ) + 2 * j₀) hent1 hR1.1 hχ hG1
  obtain ⟨hGA2, hs2⟩ := NormFunctor.TwistedGramCongruence.gram_tw E R₂ 0 hent2 hR2.1 hχ hG2
  obtain ⟨K₀, hK₀⟩ := hRe ↥(Gal F) c E (GaloisTraceStatements.sH F χ) σ (NormFunctor.TwistedGramCongruence.twistedMatrixHom E R' χ ((m : ℤ) + 2 * j₀) hent1 hR1.1)
    (NormFunctor.TwistedGramCongruence.twistedMatrixHom E R₂ χ 0 hent2 hR2.1) _ _ hσ1 hσ2 hσ3 (fun k => ⟨hs1 k, hs2 k⟩) hGA1 hGA2 M (K' + (c + m + 1) + f) heM
  refine ⟨max K₀ (K' + (c + m + 1) + f), ?_⟩
  intro K hK hK0 S E' hEE x J hJ Xf hS hx hU hKill hN1 hN2
  have hK₁ : K' + (c + m + 1) + f ≤ K := le_of_max_le_right hK0
  have h : K' ≤ K' + (c + m + 1) + f := by omega
  obtain ⟨t, ht1, ht2, ht3, ht4, ⟨N₁, hN₁, ht5⟩, ht6⟩ :=
    hG m F p ι E₀ E R' R₂ χ c j₀ M K S E' hEE x J hJ Xf hm hB hE hχ hR1 hR2 hEnt hS hx hU hKill hN1 hN2
  obtain ⟨r, r₂, hA, hnr, hnr₂, hinv⟩ := hK₀ K (le_of_max_le_left hK0) E' hEE t ht1 ht2 (fun g hg => by
      obtain ⟨α, β, h1, h2, h3⟩ := ht3 g hg
      refine ⟨α, β, ?_, ?_, h3⟩
      · rw [NormFunctor.TwistedGramCongruence.twistedMatrixHom_trace]; exact h1
      · rw [NormFunctor.TwistedGramCongruence.twistedMatrixHom_trace, zpow_zero, one_mul]; exact h2)
  have hinv1 := fun g g' h1 h2 => (hinv g g' h1 h2).1
  have hinv2 := fun g g' h1 h2 => (hinv g g' h1 h2).2
  obtain ⟨N₂, hN₂, hc⟩ := hχ.lc K
  refine ⟨NormFunctor.TruncatedCharacterPowers.matrixTruncationReduction E' h (NormFunctor.TruncatedCharacterPowers.twistExtendByOne E' _ χ (-((m : ℤ) + 2 * j₀)) r), NormFunctor.TruncatedCharacterPowers.matrixTruncationReduction E' h (NormFunctor.TruncatedCharacterPowers.twistExtendByOne E' _ χ 0 r₂),
    NormFunctor.TruncatedCharacterPowers.characterModPrimePow E' K' χ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact NormFunctor.CoefficientExtensionNearness.trip_redM_extT h _ _ r₂ (NormFunctor.CoefficientExtensionNearness.smooth_matrixTruncationReduction_twist hK₁ h _ hinv1 N₁ hN₁ ht5 N₂ hN₂ hc)
      (NormFunctor.CoefficientExtensionNearness.smooth_matrixTruncationReduction_twist hK₁ h _ hinv2 N₁ hN₁ ht5 N₂ hN₂ hc)
  · exact fun j => NormFunctor.TwistedTraceIdentities.twisted_trace_identity_all hS hK₁ h hK hm hχ hT hA ht6 j
  · intro w P hw hov g hg
    exact ⟨NormFunctor.CoefficientExtensionNearness.matrixTruncationReduction_twist_eq_one_on_inertia hK₁ h _ hχ hinv1 hS hw hov (ht4 w P hw hov) g hg,
      NormFunctor.CoefficientExtensionNearness.matrixTruncationReduction_twist_eq_one_on_inertia hK₁ h _ hχ hinv2 hS hw hov (ht4 w P hw hov) g hg⟩
  · exact NormFunctor.CoefficientExtensionNearness.near_ext h R' ((m : ℤ) + 2 * j₀) _ rfl hent1 hR1.1 hnr
  · exact NormFunctor.CoefficientExtensionNearness.near_ext h R₂ 0 0 neg_zero.symm hent2 hR2.1 hnr₂
  · intro w hw P φ hov hφ
    exact ⟨NormFunctor.FrobeniusPairTraces.trace_at_comparison_place hS hK₁ h hK (by omega) hm hχ hT x j₀ hA ht6 hw hov hφ,
      fun hq => NormFunctor.TwistedTraceIdentities.charpoly_both hS hK₁ h hK hχ le_rfl hCf hA ht6 hw.1 hw.2.2.1 hov hφ hq⟩
end WeightedShifting
end
end
