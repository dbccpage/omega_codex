import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.WeilGroupDegree
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.WeilGroupDegree
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.MonodromyScaling
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup

set_option maxHeartbeats 200000

noncomputable section

open NumberField

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {p r : ℕ} [Fact p.Prime] {x : WeilDeligneTheory.Pt} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl p}

namespace WeilGroupComparison

variable {g : PadicHodge.Γ p} {a b c d : ℕ}

theorem deg_of_mem (along : PadicHodge.Ind e x.P) (k : ∀ z : CharactersWithLocalConditions.Zb, (PadicHodge.res e g • z) ^ p ^ b - z ^ p ^ a ∈ x.P) :
    PadicHodge.Deg g a b := fun y hy => by
  obtain ⟨z, hz⟩ := LocalGlobalCompatibility.exists_near x.max along hy
  have le := LarsenPink.norm_j e z
  have u : ‖g y - g (e z)‖ < 1 := by rwa [← map_sub, PadicHodge.norm_gal]
  have v : ‖g (e z) ^ p ^ b - e z ^ p ^ a‖ < 1 := by
    have := (along _).1 (k z)
    rwa [show (((PadicHodge.res e g • z) ^ p ^ b - z ^ p ^ a : CharactersWithLocalConditions.Zb) : CharactersWithLocalConditions.Qb) = PadicHodge.res e g z ^ p ^ b - (z : CharactersWithLocalConditions.Qb) ^ p ^ a from
      (map_sub (algebraMap CharactersWithLocalConditions.Zb CharactersWithLocalConditions.Qb) _ _).trans
        (congrArg₂ (· - ·) (map_pow (algebraMap CharactersWithLocalConditions.Zb CharactersWithLocalConditions.Qb) _ _) (map_pow (algebraMap CharactersWithLocalConditions.Zb CharactersWithLocalConditions.Qb) _ _)),
      map_sub, map_pow, map_pow, PadicHodge.res_spec] at this
  exact PadicPowerNormBounds.sub_lt (LocalGlobalCompatibility.norm_pow_sub_lt ((PadicHodge.norm_gal g y).trans_le hy) ((PadicHodge.norm_gal g _).trans_le le) u _)
    (PadicPowerNormBounds.sub_lt v (LocalGlobalCompatibility.norm_pow_sub_lt le hy ((norm_sub_rev _ _).trans_lt hz) _))

theorem le_of_deg_one (along : PadicHodge.Ind e x.P) (h : PadicHodge.Deg (1 : PadicHodge.Γ p) a b) : b ≤ a := by
  refine not_lt.1 fun lt => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  obtain ⟨z, hz⟩ := WeilDeligneTheory.exists_pow_sub_self_eq_one (Nat.one_lt_pow (show j ≠ 0 by omega) (Fact.out : p.Prime).one_lt)
  have u := h _ (LarsenPink.norm_j e z)
  rw [AlgEquiv.one_apply, norm_sub_rev] at u
  have v := x.P.neg_mem (LocalGlobalCompatibility.sub_mem_of_norm (x := x) along u)
  rw [neg_sub, hz] at v
  exact x.max.ne_top ((Ideal.eq_top_iff_one _).2 v)

theorem deg_unique (along : PadicHodge.Ind e x.P) (h : PadicHodge.Deg g a b) (k : PadicHodge.Deg g c d) : (c : ℤ) - d = (a : ℤ) - b := by
  have u := deg_mul h (deg_inv k)
  have v := deg_mul k (deg_inv h)
  rw [mul_inv_cancel] at u v
  have := le_of_deg_one along u
  have := le_of_deg_one along v
  omega

theorem mem_of_deg (along : PadicHodge.Ind e x.P) (fixes : PadicHodge.res e g ∈ CharactersWithLocalConditions.Gal x.k) (h : PadicHodge.Deg g a b) : PadicHodge.res e g ∈ x.W := by
  rcases le_total a b with le | le <;> obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  · have := LocalGlobalCompatibility.isFrobeniusPow_of_deg (x := x) along h
    rw [← LocalGlobalCompatibility.res_eq] at this
    exact LocalGlobalCompatibility.mem_weil along fixes this
  · have := LocalGlobalCompatibility.isFrobeniusPow_of_deg (x := x) along (deg_inv h)
    rw [← LocalGlobalCompatibility.res_eq, map_inv] at this
    exact inv_mem_iff.1 (LocalGlobalCompatibility.mem_weil along (inv_mem fixes) this)

theorem exists_deg (along : PadicHodge.Ind e x.P) {f : ℕ} (eq : x.q = p ^ f) (mem : PadicHodge.res e g ∈ x.W) :
    ∃ a b : ℕ, WeilDeligneTheory.deg x.k x.P (PadicHodge.res e g) = (a : ℤ) - b ∧ PadicHodge.Deg g (f * a) (f * b) := by
  have := x.max
  obtain ⟨-, a, b, deg, k⟩ := WeilDeligneTheory.isDeg_deg (k := x.k) (P := x.P) mem
  refine ⟨a, b, deg, deg_of_mem along fun z => ?_⟩
  rw [pow_mul p f a, pow_mul p f b, ← eq]
  exact k z

end WeilGroupComparison

open WeilGroupComparison

theorem exists_weil (along : PadicHodge.Ind e x.P) : ∃ f : ℕ, 0 < f ∧ x.q = p ^ f ∧
    (∀ (g : PadicHodge.Γ p) (a b : ℕ), PadicHodge.res e g ∈ CharactersWithLocalConditions.Gal x.k → PadicHodge.Deg g a b →
      PadicHodge.res e g ∈ x.W ∧ (f : ℤ) * WeilDeligneTheory.deg x.k x.P (PadicHodge.res e g) = (a : ℤ) - b) ∧
    ∀ w ∈ x.W, ∃ (g : PadicHodge.Γ p) (a b : ℕ), PadicHodge.res e g = w ∧ PadicHodge.Deg g a b := by
  have := x.max
  obtain ⟨f, -, eq⟩ := FontaineMazurTheory.Automorphy.CMFields.WeilGroup.exists_q_eq_pow x (LocalGlobalCompatibility.ell_mem (x := x) along)
  have eq : x.q = p ^ f := eq
  refine ⟨f, Nat.pos_of_ne_zero fun zero => ?_, eq, fun g a b fixes h => ?_, fun w mem => ?_⟩
  · have lt : 1 < x.q := WeilDeligneTheory.one_lt_residueCard₁₃ x.k x.P
    rw [eq, zero, pow_zero] at lt
    exact lt_irrefl _ lt
  · have mem := mem_of_deg along fixes h
    obtain ⟨c, d, deg, k⟩ := exists_deg along eq mem
    refine ⟨mem, ?_⟩
    rw [deg, ← deg_unique along h k]
    push_cast
    ring
  · have dec : w ∈ CharactersWithLocalConditions.Dec x.P := WeilDeligneTheory.loc_Dec (WeilDeligneTheory.weilGroup_le_loc (k := x.k) (P := x.P) mem)
    rw [← (PadicHodge.trans p).range x.P e along] at dec
    obtain ⟨g, rfl⟩ := dec
    obtain ⟨a, b, -, k⟩ := exists_deg along eq mem
    exact ⟨g, _, _, rfl, k⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
