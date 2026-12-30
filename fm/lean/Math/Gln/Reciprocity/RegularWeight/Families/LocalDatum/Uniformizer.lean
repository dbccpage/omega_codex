import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.PositiveTorus
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.IwahoriMonoid
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
section

noncomputable section
namespace ChangeOfWeight.LoLb

section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K] (Ov : ValuationSubring K) {d : ℕ}
  (bs : Module.Basis (Fin d) ℚ_[p] K) (hint : ∀ x, x ∈ Ov ↔ ∀ i, ‖bs.repr x i‖ ≤ 1) (ϖ : Kˣ)
  (hm : (ϖ : K) ∈ Ov ∧ ((ϖ⁻¹ : Kˣ) : K) ∉ Ov)
  (hf : ∀ x : Kˣ, ∃ (k : ℤ) (u : Kˣ), (u : K) ∈ Ov ∧ ((u⁻¹ : Kˣ) : K) ∈ Ov ∧ x = ϖ ^ k * u)

theorem p_ne : (p : K) ≠ 0 := by
  have h0 : algebraMap ℚ_[p] K (p : ℚ_[p]) ≠ 0 :=
    (map_ne_zero _).2 (by exact_mod_cast hp.out.ne_zero)
  simpa using h0

include hint hf in
theorem p_fac : ∃ (a : ℕ) (w : Ovˣ), 0 < a ∧ (p : Ov) = uniformizerInteger Ov ϖ hm ^ a * w := by
  obtain ⟨a, w, hw⟩ := exists_eq_uniformizer_pow_mul_unit Ov ϖ hm hf (p : Ov) (by simpa using p_ne (p := p) (K := K))
  refine ⟨a, w, Nat.pos_of_ne_zero fun ha => ?_, hw⟩
  subst ha
  rw [pow_zero, one_mul] at hw
  apply inv_p_not_mem₂ Ov bs hint
  have h1 : ((p : Ov) : K) = ((w : Ov) : K) := congrArg _ hw
  have h2 : ((p : K))⁻¹ = (((w⁻¹ : Ovˣ) : Ov) : K) := by
    have h3 : ((w : Ov) : K) * (((w⁻¹ : Ovˣ) : Ov) : K) = 1 := by
      exact congrArg (fun z : Ov => (z : K)) (Units.mul_inv w)
    rw [← h1] at h3
    push_cast at h3
    exact (eq_inv_of_mul_eq_one_right h3).symm
  rw [h2]
  exact ((w⁻¹ : Ovˣ) : Ov).2

include hint hf in
theorem res_pi (M : ℕ) : ∃ (T : Type) (_ : Finite T) (r : Ov → T), ∀ x y, r x = r y →
    uniformizerInteger Ov ϖ hm ^ M ∣ x - y := by
  obtain ⟨T, hT, r, hr⟩ := res_p Ov bs hint M
  obtain ⟨a, w, ha, hpw⟩ := p_fac Ov bs hint ϖ hm hf
  refine ⟨T, hT, r, fun x y hxy => ?_⟩
  obtain ⟨z, hz⟩ := hr x y hxy
  have h1 : x - y = (p : Ov) ^ M * z := Subtype.ext (by simpa using hz)
  rw [h1, hpw, mul_pow, ← pow_mul]
  refine Dvd.dvd.mul_right (Dvd.dvd.mul_right (pow_dvd_pow _ ?_) _) _
  exact Nat.le_mul_of_pos_left M ha
end

end ChangeOfWeight.LoLb
end
end
section

noncomputable section
open Matrix

namespace ChangeOfWeight.LoLb

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (LC : Classicality.LocalDataAtPrime p O E)

variable (O E) in
abbrev imageSubring : Subring E := (algebraMap O E).range

def equivRangeRing (hi : Function.Injective (algebraMap O E)) : O ≃+* imageSubring O E :=
  RingEquiv.ofBijective (algebraMap O E).rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

theorem equivRangeRing_val (hi : Function.Injective (algebraMap O E)) (x : O) : ((equivRangeRing hi x : imageSubring O E) : E) = algebraMap O E x :=
  rfl

def placeComponentHom (v : LC.V) : (∀ v, LC.Ov v) →+* LC.K v :=
  (LC.Ov v).subtype.comp (Pi.evalRingHom (fun v => LC.Ov v) v)

def integralEmbeddingHom (e : LC.Emb) : (∀ v, LC.Ov v) →+* imageSubring O E :=
  ((LC.τ e).toRingHom.comp (placeComponentHom LC (LC.pl e))).codRestrict _ (fun x => LC.τint e _ (x (LC.pl e)).2)

theorem coe_integralEmbeddingHom (e : LC.Emb) (x : ∀ v, LC.Ov v) : ((integralEmbeddingHom LC e x : imageSubring O E) : E) = LC.τ e (x (LC.pl e)) := rfl

abbrev localBaseOfDatum (m : ℕ) : LocalDataAtP (imageSubring O E) where
  m := m
  Op := ∀ v, LC.Ov v
  ϖp := fun v => ⟨LC.ϖ v, (LC.mem v).1⟩
  Emb := LC.Emb
  de := Classical.decEq _
  τ := integralEmbeddingHom LC

theorem localBaseOfDatum_m (m : ℕ) : (localBaseOfDatum LC m).m = m := rfl

def gImg {m : ℕ} (g : (localBaseOfDatum LC m).IntegralMatrix₂) (v : LC.V) : Matrix (Fin m) (Fin m) (LC.K v) := (placeComponentHom LC v).mapMatrix g

theorem gImg_mul {m : ℕ} (g h : (localBaseOfDatum LC m).IntegralMatrix₂) (v : LC.V) : gImg LC (g * h) v = gImg LC g v * gImg LC h v :=
  map_mul _ g h

theorem gImg_one {m : ℕ} (v : LC.V) : gImg LC (1 : (localBaseOfDatum LC m).IntegralMatrix₂) v = 1 := map_one _

theorem uniformizer_ne_zero₁₂ (v : LC.V) : (LC.ϖ v : LC.K v) ≠ 0 := (LC.ϖ v).ne_zero

theorem comp_ne {m : ℕ} {x : (localBaseOfDatum LC m).Op} {k : ℕ} (h : x ∣ (localBaseOfDatum LC m).ϖp ^ k) (v : LC.V) :
    ((x v : LC.Ov v) : LC.K v) ≠ 0 := by
  intro h0
  obtain ⟨c, hc⟩ := h
  have h1 := congrArg (fun y : (localBaseOfDatum LC m).Op => ((y v : LC.Ov v) : LC.K v)) hc
  simp only [Pi.pow_apply, Pi.mul_apply] at h1
  change ((⟨LC.ϖ v, (LC.mem v).1⟩ : LC.Ov v) ^ k : LC.K v) = ((x v * c v : LC.Ov v) : LC.K v) at h1
  rw [MulMemClass.coe_mul, h0, zero_mul] at h1
  exact pow_ne_zero k (uniformizer_ne_zero₁₂ LC v) h1

theorem isUnit_gImg_of_mem_Dl {m : ℕ} (g : (localBaseOfDatum LC m).IntegralMatrix₂) (hg : g ∈ (localBaseOfDatum LC m).IwahoriTorusMonoid) (v : LC.V) : IsUnit (gImg LC g v) := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    rw [Matrix.isUnit_iff_isUnit_det]
    rcases hx with hx | ⟨d, k, -, hk, rfl⟩
    · rw [gImg, ← RingHom.map_det]
      exact hx.1.map _
    · rw [gImg, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _), Matrix.det_diagonal]
      refine isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      exact comp_ne LC (hk i) v
  | one => rw [gImg_one]; exact isUnit_one
  | mul x y _ _ hx hy => rw [gImg_mul]; exact hx.mul hy
end

end ChangeOfWeight.LoLb
end
end
section

noncomputable section
open Matrix

namespace ChangeOfWeight.LoLb

def diagonalUnitsGL {K : Type} [Field K] (Ov : ValuationSubring K) {m : ℕ} (w : Fin m → Ovˣ) : GL (Fin m) K :=
  ⟨diagonal fun i => ((w i : Ov) : K), diagonal fun i => ((((w i)⁻¹ : Ovˣ) : Ov) : K),
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
       exact congrArg (fun z : Ov => (z : K)) (Units.mul_inv (w i)),
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
       exact congrArg (fun z : Ov => (z : K)) (Units.inv_mul (w i))⟩

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (LC : Classicality.LocalDataAtPrime p O E) {m : ℕ}

def toProdGL (δ : (localBaseOfDatum LC m).IwahoriTorusMonoid) : LC.G m := fun v => (isUnit_gImg_of_mem_Dl LC δ.1 δ.2 v).unit

theorem coe_toProdGL (δ : (localBaseOfDatum LC m).IwahoriTorusMonoid) (v : LC.V) :
    ((toProdGL LC δ v : GL (Fin m) (LC.K v)) : Matrix (Fin m) (Fin m) (LC.K v)) = gImg LC δ.1 v := rfl

theorem toProdGL_one : toProdGL LC (1 : (localBaseOfDatum LC m).IwahoriTorusMonoid) = 1 := by
  funext v
  apply Units.ext
  rw [coe_toProdGL]
  exact gImg_one LC v

theorem toProdGL_mul (δ δ' : (localBaseOfDatum LC m).IwahoriTorusMonoid) : toProdGL LC (δ * δ') = toProdGL LC δ * toProdGL LC δ' := by
  funext v
  apply Units.ext
  rw [Pi.mul_apply, Units.val_mul, coe_toProdGL, coe_toProdGL, coe_toProdGL]
  exact gImg_mul LC _ _ v

theorem toProdGL_mem_iwahori {g : (localBaseOfDatum LC m).IntegralMatrix₂} (hg : g ∈ (localBaseOfDatum LC m).IwahoriSet₂) (hd : g ∈ (localBaseOfDatum LC m).IwahoriTorusMonoid) :
    toProdGL LC ⟨g, hd⟩ ∈ LC.SemilocalIwahoriSubgroup m := by
  refine Subgroup.subset_closure (fun v i j => ⟨(g i j v).2, ?_, fun hij => ?_⟩)
  · have hinv : (((toProdGL LC ⟨g, hd⟩ v)⁻¹ : GL (Fin m) (LC.K v)) : Matrix (Fin m) (Fin m) (LC.K v)) =
        gImg LC g⁻¹ v := by
      apply Units.inv_eq_of_mul_eq_one_right
      rw [coe_toProdGL, ← gImg_mul, Matrix.mul_nonsing_inv _ hg.1, gImg_one]
    rw [hinv]
    exact ((g⁻¹ i j) v).2
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hg.2 i j hij)
    have h1 : (toProdGL LC ⟨g, hd⟩ v).val i j = ((c v : LC.Ov v) : LC.K v) * (LC.ϖ v : LC.K v) := by
      change ((g i j v : LC.Ov v) : LC.K v) = _
      rw [← hc]
      rfl
    rw [h1, Units.val_inv_eq_inv_val, mul_assoc, mul_inv_cancel₀ (uniformizer_ne_zero₁₂ LC v), mul_one]
    exact (c v).2

theorem toProdGL_diagonal_mem_Dl {d : Fin m → (localBaseOfDatum LC m).Op} {k : ℕ} (hdd : ∀ i j : Fin m, i ≤ j → d j ∣ d i)
    (hk : ∀ i, d i ∣ (localBaseOfDatum LC m).ϖp ^ k) (hd : diagonal d ∈ (localBaseOfDatum LC m).IwahoriTorusMonoid) :
    toProdGL LC ⟨diagonal d, hd⟩ ∈ LC.IwahoriDominantMonoid m := by
  have hf : ∀ v i, ∃ (a : ℕ) (w : (LC.Ov v)ˣ), d i v = uniformizerInteger (LC.Ov v) (LC.ϖ v) (LC.mem v) ^ a * w :=
    fun v i => exists_eq_uniformizer_pow_mul_unit _ _ _ (LC.fac v) _ (comp_ne LC (hk i) v)
  choose a w hw using hf
  have hanti : ∀ v, Antitone (fun i => (a v i : ℤ)) := by
    intro v i j hij
    have h1 : d j v ∣ d i v := by
      obtain ⟨c, hc⟩ := hdd i j hij
      exact ⟨c v, by rw [hc]; rfl⟩
    rw [hw v i, hw v j] at h1
    show (a v j : ℤ) ≤ a v i
    exact_mod_cast exp_le _ _ _ (w v j) (w v i) h1
  let Dw : LC.G m := fun v => diagonalUnitsGL (LC.Ov v) (w v)
  have hDw : Dw ∈ LC.SemilocalIwahoriSubgroup m := by
    refine Subgroup.subset_closure (fun v i j => ⟨?_, ?_, fun hij => ?_⟩)
    · change (diagonal fun i => ((w v i : LC.Ov v) : LC.K v)) i j ∈ LC.Ov v
      rw [diagonal_apply]; split_ifs
      · exact (w v i : LC.Ov v).2
      · exact zero_mem _
    · change (diagonal fun i => ((((w v i)⁻¹ : (LC.Ov v)ˣ) : LC.Ov v) : LC.K v)) i j ∈ LC.Ov v
      rw [diagonal_apply]; split_ifs
      · exact (((w v i)⁻¹ : (LC.Ov v)ˣ) : LC.Ov v).2
      · exact zero_mem _
    · change (diagonal fun i => ((w v i : LC.Ov v) : LC.K v)) i j * _ ∈ LC.Ov v
      rw [diagonal_apply_ne _ (ne_of_lt hij).symm, zero_mul]
      exact zero_mem _
  have heq : toProdGL LC ⟨diagonal d, hd⟩ = LC.tor (fun v i => (a v i : ℤ)) * Dw := by
    funext v
    apply Units.ext
    rw [coe_toProdGL, Pi.mul_apply, Units.val_mul]
    show (placeComponentHom LC v).mapMatrix (diagonal d) =
      diagonal (fun i => ((LC.ϖ v ^ ((a v i : ℕ) : ℤ) : (LC.K v)ˣ) : LC.K v)) *
        diagonal (fun i => ((w v i : LC.Ov v) : LC.K v))
    rw [RingHom.mapMatrix_apply, diagonal_map (map_zero _), diagonal_mul_diagonal]
    congr 1
    funext i
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    change ((d i v : LC.Ov v) : LC.K v) = _
    rw [hw v i]
    rfl
  rw [heq]
  exact (LC.IwahoriDominantMonoid m).mul_mem (le_sup_right (a := (LC.SemilocalIwahoriSubgroup m).toSubmonoid) (Submonoid.subset_closure ⟨_, hanti, rfl⟩))
    (le_sup_left (b := LC.Tp m) hDw)
end

end ChangeOfWeight.LoLb
end
end
