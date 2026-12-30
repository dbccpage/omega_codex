import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.Steps
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.EmbeddingIndependence
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedAwayFromEll

set_option autoImplicit false

noncomputable section

open NumberField Matrix FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll ReciprocityAllWeights.LocalGlobalCompatibility
open scoped Pointwise

namespace MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime

namespace ConjugatePrimes

theorem acts {B Γ : Type} [CommRing B] [Group Γ] [MulSemiringAction Γ B] {P : Ideal B} {s g : Γ} {n : ℕ} :
    (∀ z : B, g • z - z ^ n ∈ s • P) ↔ ∀ z : B, (s⁻¹ * g * s) • z - z ^ n ∈ P := by
  refine ⟨fun h z => ?_, fun h z => Ideal.mem_pointwise_smul_iff_inv_smul_mem.2 ?_⟩
  · have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 (h (s • z))
    rwa [smul_sub, smul_pow', inv_smul_smul, ← mul_smul, ← mul_smul] at this
  · have := h (s⁻¹ • z)
    rwa [mul_smul, smul_inv_smul, mul_smul, ← smul_pow', ← smul_sub] at this

section

variable {E : Type} [Field E] {n : ℕ} (T : GL (Fin n) E)

def cj : WeilDeligneTheory.Mat n E →+* WeilDeligneTheory.Mat n E := MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct T)

theorem matrixConjRingHom_apply (A : WeilDeligneTheory.Mat n E) : cj T A = T.val * A * T⁻¹.val := rfl

theorem matrixConjRingHom_smul (c : E) (A : WeilDeligneTheory.Mat n E) : cj T (c • A) = c • cj T A := by rw [matrixConjRingHom_apply, matrixConjRingHom_apply, mul_smul_comm, smul_mul_assoc]

theorem matrixConjRingHom_one (A : WeilDeligneTheory.Mat n E) : cj 1 A = A := by simp [matrixConjRingHom_apply]

theorem cj_inv_cj₃ (A : WeilDeligneTheory.Mat n E) : cj T⁻¹ (cj T A) = A := by
  rw [matrixConjRingHom_apply, matrixConjRingHom_apply, inv_inv, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, Units.inv_mul_cancel_right]

end

section

variable {ℓ r : ℕ} [Fact ℓ.Prime] {M M' : PeriodRingTheory.GalK ℚ_[ℓ] → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {T : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)}

theorem swap {g} (h : M' g * T = T * M g) (j d) :
    weilAction M' j g (weilAction (fun _ => T) 0 1 d) = weilAction (fun _ => T) 0 1 (weilAction M j g d) := funext fun a => by
  have e (X Y : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) (u : Fin r → PeriodRing ℓ) : ∑ b, X a b • ∑ c, Y b c • u c = ∑ c, (X * Y) a c • u c := by
    simp only [Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, mul_smul]
    exact Finset.sum_comm
  simp only [weilAction_apply, weil_zero, act_one, AlgHom.one_apply, map_sum, map_smul, e, h]

theorem map_le {H ι} (h : ∀ g ∈ H, M' g * T = T * M g) : (weilDeligne M H ι).map (weilAction (fun _ => T) 0 1) ≤ weilDeligne M' H ι :=
  (Submodule.map_span_le ..).2 fun d k => Submodule.subset_span ⟨fun g hg => by rw [swap (h g hg), k.1 g hg], fun c hc => by
    rw [← map_smul _ (ι c), ← k.2 c hc, action_smul, act_one, AlgHom.one_apply]⟩

end

variable {x : WeilDeligneTheory.Pt} {s : CharactersWithLocalConditions.G} (hs : s ∈ CharactersWithLocalConditions.Gal x.k)
include hs

def back : WeilDeligneTheory.WW x.k (s • x.P) →* x.W where
  toFun w := ⟨s⁻¹ * w * s, (WeilDeligneTheory.weil.conj x s w hs).1.1 w.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

theorem mem_inertia {g : CharactersWithLocalConditions.G} : g ∈ WeilDeligneTheory.LocalInertiaGroup x.k (s • x.P) ↔ s⁻¹ * g * s ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P := by
  have := acts (P := x.P) (s := s) (g := g) (n := 1)
  simp only [pow_one] at this
  exact and_congr this ((mul_mem_cancel_right hs).trans (mul_mem_cancel_left (inv_mem hs))).symm

variable (max : (s • x.P).IsMaximal) (ov : (s • x.P).under (𝓞 x.k) = x.v.asIdeal)

def pull {E : Type} [Field E] {n : ℕ} (T : GL (Fin n) E) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E n) : WeilDeligneTheory.WeilDeligneRep₂ x.k (s • x.P) E n where
  ρ := (cj T).toMonoidHom.comp (V.ρ.comp (back hs))
  N := cj T V.N
  smooth := by
    obtain ⟨N, fin, h⟩ := V.smooth
    refine ⟨N.map s.toAlgHom, (IntermediateField.equivMap N s.toAlgHom).toLinearEquiv.finiteDimensional, fun g i m => ?_⟩
    refine (congrArg (cj T) (h (back hs g) ((mem_inertia hs).1 i) fun a => ?_)).trans (map_one _)
    exact s.symm_apply_eq.2 (m ⟨s a, a, a.2, rfl⟩)
  nil := V.nil.map _
  rel w := by
    have size : GaloisComparison.qq x.k (s • x.P) = GaloisComparison.qq x.k x.P :=
      (WeilDeligneTheory.weil.phi ⟨x.k, x.fd, x.v, _, max, ov⟩).2.2.2.trans (WeilDeligneTheory.weil.phi x).2.2.2.symm
    change cj T (V.ρ (back hs w)) * _ = _ • (_ * cj T (V.ρ (back hs w)))
    rw [← map_mul, ← map_mul, V.rel, matrixConjRingHom_smul, size, (WeilDeligneTheory.weil.conj x s w hs).2]
    rfl

variable {ℓ r : ℕ} [Fact ℓ.Prime] {M : CharactersWithLocalConditions.G → WeilDeligneTheory.Mat r (PadicAlgCl ℓ)} {T : GL (Fin r) (PadicAlgCl ℓ)} {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r}
  (hM : ∀ g ∈ CharactersWithLocalConditions.Gal x.k, M g = cj T (M (s⁻¹ * g * s)))
include hM

theorem isWD_pull (h : WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P M V) : WeilDeligneTheory.IsAttachedWeilDeligne x.k (s • x.P) M (pull hs max ov T V) := by
  obtain ⟨F, t, frob, ⟨add, cont, a, ha, ne⟩, eq⟩ := h
  have mem : F⁻¹ ∈ x.W := Subgroup.subset_closure frob
  have conj := WeilDeligneTheory.weil.conj x s (s * F * s⁻¹)⁻¹ hs
  rw [show s⁻¹ * (s * F * s⁻¹)⁻¹ * s = F⁻¹ by group] at conj
  have e : s⁻¹ * (s * a * s⁻¹) * s = a := by group
  refine ⟨s * F * s⁻¹, fun g => t (s⁻¹ * g * s),
    (WeilDeligneTheory.weil.ker ⟨x.k, x.fd, x.v, _, max, ov⟩ _ (conj.1.2 mem)).2.1 (conj.2.trans ((WeilDeligneTheory.weil.ker x _ mem).2.2 frob)),
    ⟨fun a ha b hb => .trans (congrArg t (by group)) (add _ ((mem_inertia hs).1 ha) _ ((mem_inertia hs).1 hb)),
      cont.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn fun g => (mem_inertia hs).1,
      s * a * s⁻¹, (mem_inertia hs).2 (e.symm ▸ ha), fun k => ne ((congrArg t e).symm.trans k)⟩, fun m σ hσ w hw => ?_⟩
  have := eq m _ ((mem_inertia hs).1 hσ) (back hs w) (show s⁻¹ * w * s = _ by rw [hw, conj_zpow]; group)
  refine (hM _ ((WeilDeligneTheory.weil.le ⟨x.k, x.fd, x.v, _, max, ov⟩).2 w.2).2).trans ((congrArg (cj T) this).trans ?_)
  rw [map_mul, (V.nil.smul _).map_exp, matrixConjRingHom_smul]
  rfl

theorem isFontaine (h : IsFontaine x M V) : IsFontaine ⟨x.k, x.fd, x.v, s • x.P, max, ov⟩ M (pull hs max ov 1 V) := by
  obtain ⟨e, H, ι, b, h⟩ := h
  obtain ⟨e', he⟩ : ∃ e' : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, ∀ z, e' z = e (s⁻¹ z) := ⟨e.comp (s⁻¹ : CharactersWithLocalConditions.G).toRingEquiv.toRingHom, fun _ => rfl⟩
  have moved (g) : s⁻¹ * Periods.restrict e' g * s = Periods.restrict e g := AlgEquiv.ext fun z => e.injective <| by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← he, Periods.restrict_apply, Periods.restrict_apply, he, ← AlgEquiv.mul_apply s⁻¹, inv_mul_cancel,
      AlgEquiv.one_apply]
  have mem {g} (k : Periods.restrict e g ∈ CharactersWithLocalConditions.Gal x.k) : Periods.restrict e' g ∈ CharactersWithLocalConditions.Gal x.k := by
    rw [← moved] at k
    exact (mul_mem_cancel_left (inv_mem hs)).1 ((mul_mem_cancel_right hs).1 k)
  have comm {g} (k : Periods.restrict e' g ∈ CharactersWithLocalConditions.Gal x.k) : M (Periods.restrict e' g) * T.val = T.val * M (Periods.restrict e g) := by
    rw [hM _ k, moved, matrixConjRingHom_apply, Units.inv_mul_cancel_right]
  have one (X : GL (Fin r) (PadicAlgCl ℓ)) (d) : weilAction (fun _ => X⁻¹.val) 0 1 (weilAction (fun _ => X.val) 0 1 d) = d := by
    rw [action_action, Units.inv_mul, mul_one, action_one]
  refine ⟨e', H, ι, weilAction (fun _ => T.val) 0 1 ∘ₗ b, fun z => ?_, fun g k => mem (h.le g k),
    (Function.LeftInverse.injective (one T)).comp h.injective, ?_, fun y => ?_, fun φ g j eq deg y => ?_⟩
  · rw [he]
    exact Ideal.mem_pointwise_smul_iff_inv_smul_mem.trans (h.mem_iff _)
  · rw [LinearMap.range_comp, h.range_eq]
    refine (map_le fun g k => comm (mem (h.le g k))).antisymm fun d k => ⟨_, map_le (T := T⁻¹.val) (fun g k => ?_) ⟨d, k, rfl⟩, one T⁻¹ d⟩
    rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, comm (mem (h.le g k)), Units.inv_mul_cancel_left]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, monodromy_action, h.monodromy_eq, ← matrixConjRingHom_one V.N]
    rfl
  · have k : Periods.restrict e' g ∈ CharactersWithLocalConditions.Gal x.k := eq.symm ▸ ((WeilDeligneTheory.weil.le ⟨x.k, x.fd, x.v, _, max, ov⟩).2 φ.2).2
    have inv : (back hs φ).val⁻¹ = s⁻¹ * φ.val⁻¹ * s := by
      change (s⁻¹ * φ.val * s)⁻¹ = _
      group
    rw [LinearMap.comp_apply, LinearMap.comp_apply, swap (M := fun g => M (Periods.restrict e g)) (comm k),
      h.action_eq (back hs φ) g j (by rw [← moved, eq]; rfl) (by rw [inv]; exact acts.1 deg), ← matrixConjRingHom_one (V.ρ _)]
    rfl

omit hs hM in
theorem exists_at {R : Gal(CharactersWithLocalConditions.Qb/x.k) →* GL (Fin r) (PadicAlgCl ℓ)} {P : Ideal CharactersWithLocalConditions.Zb} (max : P.IsMaximal) (ov : P.under (𝓞 x.k) = x.v.asIdeal)
    (h : IsWeilDeligneAt R x V) : ∃ V' T, IsWeilDeligneAt R ⟨x.k, x.fd, x.v, P, max, ov⟩ V' ∧ V'.N = cj T V.N ∧
      ∀ Φ : x.W, ∃ Φ' : WeilDeligneTheory.WW x.k P, WeilDeligneTheory.deg x.k P Φ' = WeilDeligneTheory.deg x.k x.P Φ ∧ V'.ρ Φ' = cj T (V.ρ Φ) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ CharactersWithLocalConditions.Gal x.k, P = s • x.P := ⟨_, WeilDeligneTheory.weil.mv x ⟨x.k, x.fd, x.v, P, max, ov⟩ le_rfl ov⟩
  obtain ⟨γ, rfl⟩ := exists_restrict hs
  have hM (g) (k : g ∈ CharactersWithLocalConditions.Gal x.k) : matrixOf R g = cj (R γ) (matrixOf R ((γ.restrictScalars ℚ)⁻¹ * g * γ.restrictScalars ℚ)) := by
    obtain ⟨a, rfl⟩ := exists_restrict k
    refine .trans ?_ (congrArg (cj (R γ)) (matrixOf_restrict (γ⁻¹ * a * γ)).symm)
    rw [matrixOf_restrict, matrixConjRingHom_apply, ← map_inv, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, show γ * (γ⁻¹ * a * γ) * γ⁻¹ = a by group]
  generalize γ.restrictScalars ℚ = s at *
  have each (T) (Φ : x.W) : ∃ Φ' : WeilDeligneTheory.WW x.k (s • x.P), WeilDeligneTheory.deg x.k (s • x.P) Φ' = WeilDeligneTheory.deg x.k x.P Φ ∧ (pull hs max ov T V).ρ Φ' = cj T (V.ρ Φ) := by
    have e : s⁻¹ * (s * Φ * s⁻¹) * s = Φ := by group
    have conj := WeilDeligneTheory.weil.conj x s (s * Φ * s⁻¹) hs
    rw [e] at conj
    exact ⟨⟨_, conj.1.2 Φ.2⟩, conj.2, congrArg (fun w => cj T (V.ρ w)) (Subtype.ext e)⟩
  obtain ⟨k, h⟩ | ⟨k, h⟩ := h
  · exact ⟨_, _, .inl ⟨k, isWD_pull hs max ov hM h⟩, rfl, each _⟩
  · exact ⟨_, _, .inr ⟨k, isFontaine hs max ov hM h⟩, rfl, each _⟩

end ConjugatePrimes

theorem st_move : St_move := by
  rintro F _ ℓ _ r R C conj h x rfl
  refine ⟨?_, ⟨⟨_, (WeilDeligneTheory.weil.phi x).1⟩, (WeilDeligneTheory.weil.phi x).2.1⟩, fun V hV Φ deg => ?_⟩
  · obtain ⟨V, hV⟩ := (h x.v).1
    obtain ⟨V', -, k, -⟩ := ConjugatePrimes.exists_at (x := WeilDeligneTheory.ptV x.k x.v) (R := R) x.max x.ov hV
    exact ⟨V', k⟩
  · obtain ⟨V', T, k, N, each⟩ := ConjugatePrimes.exists_at (x := x) (WeilDeligneTheory.ptV x.k x.v).max (WeilDeligneTheory.ptV x.k x.v).ov hV
    obtain ⟨Φ', same, eq⟩ := each Φ
    rw [← ConjugatePrimes.cj_inv_cj₃ T (V.ρ Φ), ← ConjugatePrimes.cj_inv_cj₃ T V.N, ← eq, ← N]
    exact conj T⁻¹ _ _ _ ((h x.v).2 V' k Φ' (same.trans deg))

end MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime
