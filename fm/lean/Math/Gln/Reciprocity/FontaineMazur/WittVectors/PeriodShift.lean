import Gln.Reciprocity.FontaineMazur.WittVectors.TeichmullerSums

noncomputable section

open NumberField Function Discrete CatZeroCone EuclideanCone ModP DigitProfile Filter Topology
  Module LatticeBox FiltrationCone LocalFrame ResiduePoint
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Witt

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {P : ResiduePoint (𝓞 F)} {ν δ : ℝ≥0} {L L' : ℕ}
  {α β : Type} {Z : SampleSpace → β} {V : SampleSpace → ℤ} {B : LocalPairing A P}

theorem deep_mono {ν' : ℝ≥0} (le : ν ≤ ν') : deep P ν L δ ≤ deep P ν' L δ :=
  AddSubgroup.closure_mono <| Set.image_mono fun s h ne => (h ne).trans <| by
    have : (0 : ℝ) ≤ P.ideal.ord (s : F) := mod_cast P.ideal.ord_algebraMap_nonneg s
    gcongr

theorem red_stack_diag (hν : 0 < ν) (hV : UniformMod one (P.p ^ L) V Z) :
    P.red (stack A P.p ν (diag F L V)) = P.red (info A (coordMod one (P.p ^ L) ∘ V)) :=
  (stack_diag A hν hV).2 ▸ (isWindowSum P L hν).reducedDigitPoint_digitPoint (Φ := frame A P) hV

theorem inner_red_info {E : SampleSpace → α} (h : Uniform (pair E Z)) : ⟪P.red (info A E), P.red (info A Z)⟫ = 0 := by
  rw [P.red_info h.fst, P.red_info h.snd, Ultralimit.isConeEmbedding_ofConst.map_inner]
  exact h.independent.inner_eq_zero (dependsOnVar_info h.fst.isLocal) (dependsOnVar_info h.snd.isLocal)

variable (A) in
theorem samePairing_info (hν : 0 < ν) (hV : UniformMod one (P.p ^ L) V Z) (hδ : δ ≠ 0)
    (mem : (P.p ^ L : Fin L → 𝓞 F) ∈ deep P ν L δ) :
    (P.scaledPairing A hδ).SamePairing (stack A P.p ν (diag F L V)) (info A (coordMod one (P.p ^ L) ∘ V)) := by
  have box := (uniformMod_boxRep one hV.uniform hV.independent).unconditional
  have agree := (negligible A hν hδ (hV.isLocal.comp fun n => boxDiv one (P.p ^ L) n • _) fun o => zsmul_mem mem _).agree box
  have reads : stack A P.p ν (diag F L (boxRep one ∘ coordMod one (P.p ^ L) ∘ V)) = _ :=
    (stack_diag A hν box).2.trans ((isWindowSum P L hν).digitPoint_eq_info (C := integerSplittingHoms F) one hV.uniform)
  rw [← reads]
  convert agree.same using 2
  funext o j
  simpa [diag, mul_comm] using congrArg (Int.cast (R := 𝓞 F)) (boxRep_add_smul_boxDiv one (P.p ^ L) (V o)).symm

theorem IsInverse.eliminate_part {ν' : ℝ≥0} {X R : SampleSpace → Fin L → 𝓞 F} {T : SampleSpace → Fin L' → 𝓞 F} {i n : A}
    (inv : IsInverse P Z i n) (h : Full A P.p ν X) (h' : Full A P.p ν' T) (same : P.red (stack A P.p ν' T) = P.red i)
    (apart : ⟪P.red (stack A P.p ν X), P.red i⟫ ≤ 0) (e : Fin L → Fin L') (he : ∀ j : Fin L, win P.p ν j = win P.p ν' (e j))
    (eq : X + (fun o => T o ∘ e) = R) (on_Z : R.FactorsThrough Z) :
    stack A P.p ν R = stack A P.p ν X ∔ stack A P.p ν' T ∔ n ∧ P.PreservesInner (stack A P.p ν X) (stack A P.p ν' T) ∧
      P.PreservesInner (stack A P.p ν X ∔ stack A P.p ν' T) n := by
  rw [← same] at apart
  have acute {X : SampleSpace → Fin L → 𝓞 F} (hX : IsLocal X) : 0 ≤ ⟪stack A P.p ν X, stack A P.p ν' T⟫ :=
    h'.inner_digitPoint_nonneg (FiltrationCone.dependsOnVar_digitPoint.isFinitelySupported hX)
  have sum : stack A P.p ν R ∔ stack A P.p ν' T = stack A P.p ν X ∔ stack A P.p ν' T := eq ▸
    h.digitPoint_add_coneAdd_of_absorbsTranslation (h'.absorbsTranslation.comp (.funLeft _ _ e)
      (by simp +contextual [Pi.single_apply, he])) (h'.isLocal.comp (· ∘ e)) ((P.inner_le_inner_red ..).trans apart)
  have opposite := same ▸ inv.opposite
  have line := isOpposite_of_red opposite
  have splits : Splits (stack A P.p ν' T) n (stack A P.p ν R) := (line.inner_add_inner_nonpos _).antisymm
    (add_nonneg (acute (eq ▸ h.isLocal.add (h'.isLocal.comp (· ∘ e))))
      (inv.acute _ (FiltrationCone.dependsOnVar_digitPoint.mono on_Z)))
  rw [← sum]
  exact ⟨(splits.coneAdd_coneAdd_eq_self line).symm, apart.trans (acute h.isLocal),
    preservesInner_of_splits opposite.symm (splits.coneAdd line line.splits_left).symm⟩

theorem samePairing_shift (hν : 0 < ν) (hV : UniformMod one (P.p ^ L) V) (hδ : δ ≠ 0)
    (mem : (P.p ^ L : Fin L → 𝓞 F) ∈ deep P ν L δ) {T : SampleSpace → Fin (L + 1) → 𝓞 F} (hT : Negligible ν T B) :
    (P.scaledPairing A hδ).SamePairing (stack A P.p (P.p * ν) (diag F L V + fun o => T o ∘ Fin.succ))
      (stack A P.p ν (diag F L V + fun o => T o ∘ Fin.castSucc)) := by
  have le : ν ≤ P.p * ν := le_mul_of_one_le_left zero_le (Nat.one_le_cast.2 P.prime.out.pos)
  have hν' := hν.trans_le le
  obtain ⟨E, hE, fresh⟩ := (hV.isLocal.prodMk hT.isLocal).exists_uniform_independent (Unit → ZMod (P.p ^ (L + 1)))
  have hW := uniformMod_boxRep one hE fresh
  have hY : UniformMod one (P.p ^ L) (V - boxRep one ∘ E) (boxRep one ∘ E) :=
    (hV.of_independent (fresh.of_pair_left.comp_left _).symm).sub .rfl
  generalize boxRep one ∘ E = W at hW hY
  have big := hT.agree hW.unconditional
  obtain ⟨n, inv⟩ := exists_inverse A hν hW
  have part {μ : ℝ≥0} (hμ : 0 < μ) (e he) := inv.eliminate_part (R := diag F L V + fun o => T o ∘ e)
    (stack_diag A hμ hY).1 big.left big.same.red_eq
    (by
      rw [red_stack_diag hμ hY, red_stack_diag hν hW]
      exact (inner_red_info (uniform_pair_iff.2 ⟨hY.uniform, hW.uniform, (hY.independent.symm.comp_left _).symm⟩)).le)
    e he (by funext o j; simp [diag]; ring) fun _ _ eq => by
      simp only [Prod.ext_iff] at eq
      funext j
      simp [diag, eq]
  obtain ⟨eq, first, second⟩ := part hν' Fin.succ fun j => by simp [win, pow_succ, mul_assoc]
  obtain ⟨eq', first', second'⟩ := part hν Fin.castSucc fun _ => rfl
  rw [eq, eq']
  exact .coneAdd (.coneAdd (fun y => (samePairing_info A hν' hY hδ (deep_mono le mem) y).trans
    (samePairing_info A hν hY hδ mem y).symm) first first') second second'

end FontaineMazurTheory.Witt
