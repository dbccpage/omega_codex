import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.WeilDeligneStatement
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner

open NumberField Matrix FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local

namespace ReciprocityAllWeights.LocalGlobalCompatibility

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {e e' : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} {P : Ideal CharactersWithLocalConditions.Zb}

theorem exists_scale [P.IsMaximal] (V : WeilDeligneTheory.WeilDeligneRep₂ F P (PadicAlgCl ℓ) r) {c : PadicAlgCl ℓ} (ne : c ≠ 0) :
    ∃ Y : GL (Fin r) (PadicAlgCl ℓ), Y.val * V.N = c • (V.N * Y.val) ∧ ∀ w, Y.val * V.ρ w = V.ρ w * Y.val := by
  obtain ⟨z, deg, central⟩ := WeilDeligneTheory.central V.smooth
  obtain ⟨Y, a, b⟩ := WeilDeligneTheory.scale_Mat ((Group.isUnit z).map V.ρ) (Units.mk0 _ (zpow_ne_zero (WeilDeligneTheory.deg F P z) (WeilDeligneTheory.residueCard_cast_ne_zero₆ (k := F) (P := P)))) (Units.mk0 c ne)
    (fun n h => by
      have := congrArg Units.val h
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← _root_.zpow_mul] at this
      exact (mul_eq_zero.1 (WeilDeligneTheory.eq_zero_of_qq_zpow_eq_one this)).resolve_left deg) (V.rel z)
  exact ⟨Y, a, fun w => b _ (central w)⟩

variable (e) in
theorem res_eq (g : PadicHodge.Γ ℓ) : PadicHodge.res e g = Periods.restrict e g :=
  AlgEquiv.ext fun x => e.injective ((PadicHodge.res_spec e g x).trans (Periods.restrict_apply e g x).symm)

theorem localRep_val {g : PadicHodge.Γ ℓ} (mem : PadicHodge.res e g ∈ CharactersWithLocalConditions.Gal F) : (localRep R e g).val = matrixOf R (PadicHodge.res e g) := by
  obtain ⟨s, hs⟩ : ∃ s : Gal(CharactersWithLocalConditions.Qb/F), s.restrictScalars ℚ = PadicHodge.res e g := ⟨{ (PadicHodge.res e g).toRingEquiv with commutes' := mem }, rfl⟩
  rw [localRep, matrixOf, ← hs, (AlgEquiv.restrictScalars_injective ℚ).extend_apply, (AlgEquiv.restrictScalars_injective ℚ).extend_apply]

theorem norm_add_lt {a b : PadicAlgCl ℓ} (c : ‖a‖ < 1) (d : ‖b‖ < 1) : ‖a + b‖ < 1 := (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt c d)

theorem norm_pow_sub_lt {a b : PadicAlgCl ℓ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) (n : ℕ) : ‖a ^ n - b ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n + 1) - b ^ (n + 1) = (a - b) * a ^ n + (a ^ n - b ^ n) * b by ring]
    refine norm_add_lt ?_ ?_ <;> rw [norm_mul]
    · exact (mul_le_of_le_one_right (norm_nonneg _) (norm_pow a n ▸ pow_le_one₀ (norm_nonneg a) ha)).trans_lt h
    · exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt ih

theorem exists_near (max : P.IsMaximal) (h : PadicHodge.Ind e P) {x : PadicAlgCl ℓ} (hx : ‖x‖ ≤ 1) : ∃ z : CharactersWithLocalConditions.Zb, ‖x - e z‖ < 1 := by
  rcases hx.lt_or_eq with hx | hx
  · exact ⟨0, by simpa using hx⟩
  obtain ⟨y, hy, -⟩ := LarsenPink.dense e x one_pos
  have one : ‖e y‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x) (y := -(x - e y)) (by rw [norm_neg, hx]; exact hy.ne')
    rw [norm_neg, hx, max_eq_left hy.le] at this
    simpa using this
  obtain ⟨B, C, hB, eq⟩ := LarsenPink.frac max h one
  obtain ⟨D, c, mem, inv⟩ := max.exists_inv hB
  have inv' : e D * e B + e c = 1 := by simpa using congrArg (e.comp (algebraMap CharactersWithLocalConditions.Zb CharactersWithLocalConditions.Qb)) inv
  have eq' : e y * e B = e C := by rw [← map_mul, eq]
  have prod : e (D * C : CharactersWithLocalConditions.Zb) = e D * e C := map_mul (e.comp (algebraMap CharactersWithLocalConditions.Zb CharactersWithLocalConditions.Qb)) D C
  refine ⟨D * C, ?_⟩
  rw [show x - e (D * C : CharactersWithLocalConditions.Zb) = x - e y + e y * e c by rw [prod]; linear_combination (-e y) * inv' + e D * eq']
  exact norm_add_lt hy (by rw [norm_mul, one, one_mul]; exact (h c).1 mem)

theorem deg_of_frobenius (max : P.IsMaximal) (h : PadicHodge.Ind e P) {g : PadicHodge.Γ ℓ} {j : ℕ} (k : ∀ z : CharactersWithLocalConditions.Zb, (PadicHodge.res e g)⁻¹ • z - z ^ ℓ ^ j ∈ P) :
    PadicHodge.Deg g 0 j := fun x hx => by
  have le := (PadicHodge.norm_gal g x).trans_le hx
  obtain ⟨z, hz⟩ := exists_near max h le
  have a := norm_pow_sub_lt le (LarsenPink.norm_j e z) hz (ℓ ^ j)
  have b : ‖g⁻¹ (e z) - e z ^ ℓ ^ j‖ < 1 := by
    have := (h _).1 (k z)
    rwa [show (((PadicHodge.res e g)⁻¹ • z - z ^ ℓ ^ j : CharactersWithLocalConditions.Zb) : CharactersWithLocalConditions.Qb) = (PadicHodge.res e g)⁻¹ z - (z : CharactersWithLocalConditions.Qb) ^ ℓ ^ j from
      (map_sub (algebraMap CharactersWithLocalConditions.Zb CharactersWithLocalConditions.Qb) _ _).trans (congrArg₂ (· - ·) rfl (map_pow (algebraMap CharactersWithLocalConditions.Zb CharactersWithLocalConditions.Qb) _ _)),
      map_sub, map_pow, ← map_inv, PadicHodge.res_spec] at this
  have c : ‖x - g⁻¹ (e z)‖ < 1 := by
    rw [← PadicHodge.norm_gal g⁻¹, map_sub] at hz
    rwa [show g⁻¹ (g x) = x from g.symm_apply_apply x] at hz
  have := norm_add_lt a ((norm_neg _).trans_lt (norm_add_lt b c))
  rwa [show g x ^ ℓ ^ j - e z ^ ℓ ^ j + -(g⁻¹ (e z) - e z ^ ℓ ^ j + (x - g⁻¹ (e z))) = g x ^ ℓ ^ j - x ^ ℓ ^ 0 by ring] at this

theorem IsFontaineWeilDeligneAt.move {V : WeilDeligneTheory.WeilDeligneRep₂ F P (PadicAlgCl ℓ) r} (hV : IsFontaineWeilDeligneAt R e V) (max : P.IsMaximal) (h : PadicHodge.Ind e P) (h' : PadicHodge.Ind e' P) : IsFontaineWeilDeligneAt R e' V := by
  obtain ⟨γ, eq⟩ := LarsenPink.exists_gal max h h'
  have := ((PadicHodge.local_admissibility_laws ℓ).res r ((CharactersWithLocalConditions.Gal F).comap (PadicHodge.res e)) ((CharactersWithLocalConditions.Gal F).comap (PadicHodge.res e')) (localRep R e) (localRep R e') 1 γ
    (F.fixingSubgroup_isOpen.preimage (LarsenPink.res_cont e')) (fun g m => by rwa [Subgroup.mem_comap, LarsenPink.res_conj eq] at m)
    fun g _ => by rw [localRep, localRep, LarsenPink.res_conj eq, inv_one, one_mul, mul_one]).2.2.2.2 _ _ hV
  simpa only [IsFontaineWeilDeligneAt, LarsenPink.res_conj eq] using this

end ReciprocityAllWeights.LocalGlobalCompatibility
