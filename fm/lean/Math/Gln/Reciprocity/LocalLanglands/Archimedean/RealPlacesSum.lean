import Gln.Reciprocity.LocalLanglands.Archimedean.Temperedness

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory.Inf
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI twI cf)
variable {k : Fld} [NumberField k]

def tR (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (s : ℝ) : ℂ :=
  (φ.map fun a => a.1.elim (fun c => (-1) ^ c.1.toNat * exp (s * (2 * (a.2 + c.2 * I)))) fun _ => 0).sum
theorem characterOnNontrivialCoset_eq (A : Isob k) (w : RP k) (u : ℂˣ) (s : ℝ) (hs : ‖(u : ℂ)‖ = Real.exp s) : characterOnNontrivialCoset A w.1.embedding u = tR (realParameter A w) s := by
  obtain ⟨h, e⟩ := mk_w w
  rw [characterOnNontrivialCoset, dif_pos h, e, hs]
  simp only [norm_cpow, tR]
theorem tR_cont (φ) : Continuous (tR φ) := by
  refine continuous_multiset_sum _ fun a _ => ?_
  rcases a with ⟨c | c, x⟩
  · simp only [Sum.elim_inl]; fun_prop
  · exact continuous_const
theorem tR_tenP₂ (φ) (e : Bool) (t s : ℝ) : tR (tenP (l := locR) φ {(.inl (e, t), 0)}) s = tR φ s * ((-1) ^ e.toNat * exp (s * (2 * (t * I)))) := by
  simp only [tR, tenP, Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_right]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  rcases a with ⟨⟨b, c⟩ | c, x⟩
  · have : exp (s * (2 * (x + (c + t) * I))) = exp (s * (2 * (x + c * I))) * exp (s * (2 * (t * I))) := by rw [← exp_add]; congr 1; ring
    cases b <;> cases e <;> simp [locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition, this]
  · simp [locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition]
theorem restrict_tensor₃ (φ e) (t x : ℝ) : restrictRealParameterToComplex (tenP (l := locR) φ {(.inl (e, t), x)}) = (restrictRealParameterToComplex φ).map fun a => (a.1, a.2 + (x + t * I)) := by
  simp only [restrictRealParameterToComplex, tenP, Multiset.bind_assoc, Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  rcases a with ⟨c | c, x⟩
  · simp [locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition]; ring
  · simp only [locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition, Multiset.singleton_bind, Multiset.map_singleton, Multiset.insert_eq_cons, Multiset.map_cons]
    congr 2 <;> (push_cast; ring_nf)
theorem dR1 (w : RP k) (z : ℝˣ) : adelicDet (jR w (GeneralLinearGroup.scalar (Fin 1) z)) = ((Pi.mulSingle w z, 1), 1) := by
  refine Prod.ext (Prod.ext (funext fun v => ?_) (by simp [adelicDet, jR]; rfl)) (by simp [adelicDet, jR])
  by_cases e : v = w
  · subst e; simp [adelicDet, jR]
  · simp [adelicDet, jR, e]
theorem chR_eq_chR_bodd (e : ℕ) (u : ℂ) (y : ℝˣ) : chR e u y = chR (e.bodd.toNat) u y := by
  have : ((SignType.sign (y : ℝ) : ℝ) : ℂ) ^ 2 = 1 := by
    rcases lt_or_gt_of_ne y.ne_zero with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]
  unfold chR
  conv_lhs => rw [← Nat.bodd_add_div2 e, pow_add, pow_mul, this, one_pow, mul_one]
theorem rec_tw (T : TateG) (χ : Hecke k) (h : UH χ) : ∃ (e : RP k → Bool) (t : RP k → ℝ), ∀ (A : Isob k) w,
    realParameter (twI χ A) w = tenP (l := locR) (realParameter A w) {(.inl (e w, t w), 0)} := by
  obtain ⟨e, t, l, r, a, -⟩ := (T k χ h).1
  refine ⟨fun w => (e w).bodd, t, fun A w => ?_⟩
  have : tenP (l := locR) (realParameter A w) {(.inl ((e w).bodd, t w), 0)} = A.bind fun π => tenP (l := locR) (π.f.parR w) {(.inl ((e w).bodd, t w), 0)} :=
    Multiset.bind_assoc
  rw [this, realParameter, twI, Multiset.bind_map]
  refine Multiset.bind_congr fun π _ => ((LocalCoefficients.locInf k _ π.f).1 w).2.2.2.1 χ _ _ _ fun y => ?_
  rw [dR1, ← chR_eq_chR_bodd, ofReal_zero, zero_add]
  exact a w y

theorem pair (s : ℝ) (a v : ℂ) : exp ((Real.pi * (a + v).re + 2 * s * (a + v).im : ℝ) * I) +
    exp ((Real.pi * (a + 1 + v).re + 2 * s * (a + 1 + v).im : ℝ) * I) = 0 := by
  have : ((Real.pi * (a + 1 + v).re + 2 * s * (a + 1 + v).im : ℝ) : ℂ) * I = (Real.pi * (a + v).re + 2 * s * (a + v).im : ℝ) * I + Real.pi * I := by
    simp; ring
  rw [this, exp_add, exp_pi_mul_I]; ring
theorem shifts_sum {A : Isob k} (T : TemperedInf A) (s : ℝ) :
    ((shifts A).map fun y => exp ((Real.pi * y.re + 2 * s * y.im : ℝ) * I)).sum = ∑ w, tR (realParameter A w) s := by
  let g : Multiset ℂ →+ ℂ := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun y : ℂ => exp ((Real.pi * y.re + 2 * s * y.im : ℝ) * I))
  have hg : ∀ μ, g μ = (μ.map fun y => exp ((Real.pi * y.re + 2 * s * y.im : ℝ) * I)).sum := fun _ => rfl
  rw [← hg, shifts, map_add, map_sum, map_sum, Finset.sum_eq_zero (s := (Finset.univ : Finset (CP k))), add_zero]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [hg, Multiset.map_bind, Multiset.sum_bind, tR]
    refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
    have z := T.1 w a ha
    rcases a with ⟨⟨b, c⟩ | c, x⟩
    · obtain rfl : x = 0 := z
      simp only [Sum.elim_inl, Multiset.map_singleton, Multiset.sum_singleton]
      rw [← exp_pi_mul_I, ← exp_nat_mul, ← exp_add]
      congr 1; simp; ring
    · simp only [Sum.elim_inr, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton]
      exact pair _ _ _
  · intro w _
    rw [hg, Multiset.map_bind, Multiset.sum_bind]
    refine Multiset.sum_eq_zero fun y hy => ?_
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hy
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton]
    exact pair _ _ _

theorem real_X {D} (B : Base D) {x} {w : RP k} (h : D.emb (inc k) x = w.1.embedding) : D.H (inc k) (x⁻¹ * D.j * x) := by
  rw [B.weil.real, h]; exact InfinitePlace.isReal_iff.1 w.2
theorem sum_real (loc : St_local) (dv : LocalLanglandsTheory.Div) {D} (B : Base D) (X : RP k → D.Z) (hX : ∀ w, D.emb (inc k) (X w) = w.1.embedding)
    (A : Isob k) {n} (ρ : D.Z → LocalLanglandsTheory.Mat n) (h : IsAttachedParameter A D ρ) (u : ℂˣ) (s : ℝ) (hs : ‖(u : ℂ)‖ = Real.exp s) :
    ∑ w, (ρ ((X w)⁻¹ * (D.j * D.ι u) * X w)).trace = ∑ w, tR (realParameter A w) s := by
  obtain ⟨b, μ, T, C, η, Λ, f, sg, c, z⟩ := (B.laws k (inc k)).equation n ρ h.2.1
  have E : Eqn A b μ T C η Λ := ⟨c, fun e => by have := z 0 (by rw [e]; rfl); norm_num at this, fun v => (f v).1, fun v hv =>
    (B.factor B.repsAll B.circle B.seg B.bridge B.chars B.prerequisites₃ D B.weil k n ρ v _ h.2.1 (f v)).1 _
      ((((loc B.chars B.bridge B.prerequisites₃ k).2 A h.1).2 v).2.2.2.2 hv).1 ((B.lawsA k).good n ρ A h v hv)⟩
  have t := tempered B A h.1
  let e := (Fintype.equivFin (RP k)).symm
  rw [← shifts_sum t, ← (dv k A b μ T C η Λ h.1 t E).1, ← sg _ (fun i => X (e i)) (fun i => real_X B (hX _)) ?_ u s hs]
  · exact (e.sum_comp fun w => (ρ ((X w)⁻¹ * (D.j * D.ι u) * X w)).trace).symm
  · intro y hy
    rw [B.weil.real] at hy
    let w : RP k := ⟨InfinitePlace.mk (D.emb (inc k) y), InfinitePlace.isReal_mk_iff.2 hy⟩
    refine ⟨e.symm w, ?_, fun i hi => ?_⟩
    · show D.H (inc k) _
      rw [B.weil.embEq, hX, e.apply_symm_apply]
      exact InfinitePlace.embedding_mk_eq_of_isReal hy
    · beta_reduce at hi
      rw [B.weil.embEq, hX] at hi
      rw [e.eq_symm_apply]
      refine Subtype.ext ?_
      show _ = InfinitePlace.mk _
      rw [← hi, InfinitePlace.mk_embedding]

end LocalLanglandsTheory.Inf
