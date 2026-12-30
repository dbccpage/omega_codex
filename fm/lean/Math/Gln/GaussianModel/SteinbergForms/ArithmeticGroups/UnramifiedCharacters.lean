import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.FullAdeles
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LatticeLevels
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LocalCommutators
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Lattice.HaarMeasure

namespace SteinbergForms

open NumberField GaussianFoundations.Ideles Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise NNReal

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Place F)}

section
variable {A : Type*} [CommMonoid A] (χ : (Alg B (Away S))ˣ →* A) (l : ∀ h ∈ Adelic.level B S 1, χ h = 1)
include l

private theorem at_prime {v} (h : v ∉ S) {a : (Alg B (v.adicCompletion F))ˣ} (e : reducedNorm₂ a.1 = 1) : χ (Addr.unitAt v h a) = 1 := by
  have q : ∀ᶠ b in 𝓝 (1 : (Alg B (v.adicCompletion F))ˣ), (Addr.unitAt v h b).1 - 1 ∈ Adelic.lattice B S 1 :=
    ((Continuous.tendsto' (f := fun b : (Alg B (v.adicCompletion F))ˣ => ‖Alg.coords (b.1 - 1)‖) (by fun_prop) 1 0 (by simp)).eventually_le_const one_pos).mono
      fun b k => by rwa [Addr.val_unitAt, add_sub_cancel_left, Addr.single_mem_lattice, Nat.cast_one, norm_one]
  obtain ⟨b, k, c⟩ := mem_closure_iff_nhds.1 (Alg.mem_closure_commutator e) _ <|
    (continuous_inv.mul_const a).tendsto' a 1 (by simp) (q.and ((continuous_inv.tendsto' _ _ inv_one).eventually q))
  rw [← mul_inv_cancel_left b a, map_mul, map_mul, l (Addr.unitAt v h (b⁻¹ * a)) k, mul_one]
  exact SteinbergRankThree.Haar.eq_one_of_commutator (χ.comp (Addr.unitAt v h)) c

omit l in
theorem Addr.unitAt_mem {v} (h : v ∉ S) {a : (Alg B (v.adicCompletion F))ˣ} (e : reducedNorm₂ a.1 = 1) : unitAt v h a ∈ NormOneGroup B (Away S) :=
  closure_minimal (fun _ c => SteinbergRankThree.Haar.eq_one_of_commutator (unitReducedNorm.comp (unitAt v h)) c) (isClosed_G.preimage (continuous_unitAt h))
    (Alg.mem_closure_commutator e)

private theorem of_finite (T : Finset (Place F)) {h : (Alg B (Away S))ˣ} (m : h ∈ NormOneGroup B (Away S)) (r : Adelic.realUnit S • h.1 = Adelic.realUnit S • 1)
    (k : ∀ v ∉ T, ∀ n, ‖Alg.coords (Addr.fin v n h.1 - 1)‖ ≤ 1 ∧ ‖Alg.coords (Addr.fin v n h⁻¹.1 - 1)‖ ≤ 1) : χ h = 1 := by
  induction T using Finset.cons_induction generalizing h with
  | empty =>
    have r' := congrArg (h⁻¹.1 * ·) r
    simp only [mul_smul_comm, h.inv_mul, mul_one] at r'
    refine l h ⟨⟨Addr.mem_finite.2 ?_, Addr.mem_multiples_iff_fin.2 fun v n => ?_⟩, Addr.mem_finite.2 ?_, Addr.mem_multiples_iff_fin.2 fun v n => ?_⟩
    · rw [smul_sub, r, sub_self]
    · simpa only [map_sub, map_one, Nat.cast_one, norm_one] using (k v (by simp) n).1
    · rw [smul_sub, r', sub_self]
    · simpa only [map_sub, map_one, Nat.cast_one, norm_one] using (k v (by simp) n).2
  | cons w T _ ih =>
    by_cases n : w ∈ S
    · exact ih m r fun v s o => k v (by simp [s, (ne_of_mem_of_not_mem n o).symm]) o
    let a := (Units.map (Addr.fin w n).toMonoidHom h)⁻¹
    have c : reducedNorm₂ a.1 = 1 := (Addr.reducedNorm_finiteComponent n h⁻¹.1).trans (by rw [mem_G.1 (inv_mem m), map_one])
    have := ih (h := Addr.unitAt w n a * h) (mul_mem (Addr.unitAt_mem n c) m)
      (by rw [Units.val_mul, ← smul_mul_assoc, Addr.realUnit_smul_unitAt, smul_mul_assoc, one_mul, r]) fun v s n' => by
        simp only [mul_inv_rev, ← map_inv, Units.val_mul, map_mul]
        obtain rfl | e := eq_or_ne v w
        · rw [Addr.fin_unitAt, Addr.fin_unitAt, show a.1 * Addr.fin v n' h.1 = 1 from a.mul_inv, show Addr.fin v n' h⁻¹.1 * a⁻¹.1 = 1 from a.mul_inv]
          simp
        · rw [Addr.fin_unitAt_ne _ _ e, Addr.fin_unitAt_ne _ _ e, one_mul, mul_one]
          exact k v (by simp [s, e]) n'
    rwa [map_mul, at_prime χ l n c, one_mul] at this

theorem G.char_eq_one (g : NormOneGroup B (Away S)) : χ g = 1 := by
  classical
  have e : (χ.comp (NormOneGroup B _).subtype).comp (NormOneGroup.real B S) = 1 := MonoidHom.pi_ext fun w m =>
    congrArg Units.val (SLn.map_eq_one (((χ.comp (NormOneGroup B _).subtype).comp (NormOneGroup.real B S)).comp (.mulSingle (fun _ => SL(n, ℂ)) w)).toHomUnits m)
  obtain ⟨m, g, r, rfl⟩ : ∃ m h, realPart h = 1 ∧ NormOneGroup.real B S m * h = g := ⟨realPart g, _, by simp, mul_inv_cancel_left ..⟩
  rw [Subgroup.coe_mul, map_mul, show χ (NormOneGroup.real B S m) = 1 from DFunLike.congr_fun e m, one_mul]
  have f := eventually_cofinite.1 ((Addr.eventually_integral (g.1.1 - 1)).and (Addr.eventually_integral (g.1⁻¹.1 - 1)))
  refine of_finite χ l f.toFinset g.2 ?_ fun v s n => ?_
  · rw [← sub_eq_zero, ← smul_sub, ← Addr.mem_finite, ← realMat_eq_zero, map_sub, map_one, sub_eq_zero]
    exact funext fun w => congrArg Subtype.val (congrFun r w)
  · have := not_not.1 (f.mem_toFinset.not.1 s)
    simpa only [map_sub, map_one] using And.intro (this.1 n) (this.2 n)

theorem char_central_unitReducedNorm (h : (Alg B (Away S))ˣ) : χ (central (unitReducedNorm h)) = χ h ^ n := by
  have e : unitReducedNorm (central (B := B) (unitReducedNorm h)) = unitReducedNorm h ^ n := Units.ext (by simp)
  rw [← mul_inv_cancel_left (h ^ n) (central _), map_mul, G.char_eq_one χ l ⟨_ * _, show unitReducedNorm _ = 1 by simp [e]⟩, mul_one, map_pow]

end

theorem Away.addHaar_smul (z : (Away S)ˣ) (s : Set (Away S)) : Measure.addHaar (z • s) = .ofReal (inorm (idele z)) * Measure.addHaar s := by
  let N := (proj S).toAddMonoidHom.ker
  have : LocallyCompactSpace N := (isClosed_eq continuous_proj continuous_const).locallyCompactSpace
  have : SecondCountableTopology N := IsEmbedding.subtypeVal.secondCountableTopology
  have k (x : Away S) (y : N) : adele x * y = 0 := by rw [← mul_one x, map_mul, mul_assoc, ← adele_proj, show proj S y = 0 from y.2]; simp
  have q (y : N) : proj S y = 0 := y.2
  let t : Away S × N ≃ₜ+ Adele F := addEquivOfBijective ((adele (S := S)).toAddMonoidHom.coprod N.subtype) (continuous_adele.fst'.add continuous_subtype_val.snd')
    ⟨by rintro ⟨x, y⟩ ⟨x', y'⟩ (e : adele x + y = adele x' + y'); obtain rfl : x = x' := (by simpa [q] using congrArg (proj S) e); simpa using e,
      fun x => ⟨(proj S x, ⟨x - adele (proj S x), by simp [N]⟩), add_sub_cancel ..⟩⟩
  let μ := ((Measure.addHaar (G := Away S)).prod (.addHaar (G := N))).map t.toHomeomorph
  have : μ.IsAddHaarMeasure := t.toAddEquiv.isAddHaarMeasure_map _ t.continuous t.symm.continuous
  refine SteinbergRankThree.Haar.cancel (.addHaar (G := N)) fun C => ?_
  have d : distribHaarChar (Adele F) (idele z) = (inorm (idele z)).toNNReal :=
    distribHaarChar_eq_of_measure_smul_eq_mul (μ := volume) (s := domain F) (by simp) (by simp) (volume_smul ..)
  have := distribHaarChar_mul μ (idele z) (t.toHomeomorph '' s ×ˢ C)
  have i : idele z • t.toHomeomorph '' s ×ˢ C = t.toHomeomorph '' (z • s) ×ˢ (id '' C) := by
    rw [← Set.image_smul, ← Set.image_smul, ← Set.prodMap_image_prod, Set.image_image, Set.image_image]
    refine Set.image_congr fun ⟨x, y⟩ _ => show (adele z.1 + (1 - adele (1 : Away S))) * (adele x + y) = adele (z.1 * x) + y from ?_
    have := congrArg adele (one_mul x)
    rw [map_mul] at this ⊢
    linear_combination k z y - k 1 y - this
  simp only [μ, d, i, t.toHomeomorph.measurableEmbedding.map_apply, t.toHomeomorph.preimage_image, Measure.prod_prod, Set.image_id, ← mul_assoc] at this
  exact this.symm

noncomputable instance : MeasureSpace (Alg B (Away S)) := ⟨.addHaar⟩

instance : (volume : Measure (Alg B (Away S))).IsAddHaarMeasure := inferInstanceAs (Measure.addHaar (G := Alg B (Away S))).IsAddHaarMeasure

theorem Addr.volume_smul (z : (Away S)ˣ) (s : Set (Alg B (Away S))) : volume ((z.1 • ·) '' s) = .ofReal (inorm (Away.idele z) ^ (n * n)) * volume s := by
  let c := Alg.coords (B := B) (R := Away S)
  obtain ⟨K, k, m⟩ := exists_compact_mem_nhds (0 : Away S)
  have d : distribHaarChar (Fin (n ^ 2) → Away S) z = (inorm (Away.idele z) ^ (n * n)).toNNReal := by
    refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := .pi fun _ => .addHaar) (s := Set.univ.pi fun _ => K)
      (by simp [(Measure.measure_pos_of_mem_nhds .addHaar m).ne']) (by simp [k.measure_ne_top]) ?_
    rw [Set.smul_set_univ_pi, ← ENNReal.ofReal, ENNReal.ofReal_pow (inorm_pos _).le]
    simp [Away.addHaar_smul, mul_pow, sq]
  have : (volume.map c.toHomeomorph).IsAddHaarMeasure := c.toAddEquiv.isAddHaarMeasure_map _ c.continuous c.symm.continuous
  have := distribHaarChar_mul (volume.map c.toHomeomorph) z (c.toHomeomorph '' s)
  rw [show z • c.toHomeomorph '' s = c.toHomeomorph '' ((z.1 • ·) '' s) by simp [← Set.image_smul, Set.image_image, Units.smul_def]] at this
  simp only [d, c.toHomeomorph.measurableEmbedding.map_apply, c.toHomeomorph.preimage_image] at this
  exact this.symm

end SteinbergForms
