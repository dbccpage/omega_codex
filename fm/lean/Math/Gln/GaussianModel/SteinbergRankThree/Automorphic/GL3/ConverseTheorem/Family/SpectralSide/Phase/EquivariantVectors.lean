import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Phase.Whittaker
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Phase.SplitPrime
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Sublattices
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Spherical
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.LFunctionHypotheses

noncomputable section
namespace AutomorphicGLn.Family.Spectral.Phase
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] {n p₀ q : ℕ} {ψ : AddChar (Adele k) Circle}
  [IsImaginaryQuadratic k] {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)} {σ : F.Form}
  {T : Finset (Option (Place k))} {𝒲 : Option (Place k) → Submodule ℂ (G k n → ℂ)} {W : Option (Place k) → G k n → ℂ}
  {φ Φ f : G k n → ℂ} {a : G k n} {v : Option (Place k)}
open scoped Pointwise

omit [IsImaginaryQuadratic k] in
theorem exists_hecke_eq_sum (v : Place k) (j : ℕ) :
    ∃ s : Finset (G k n), (∀ a ∈ s, a ∈ SubgroupAtPlaces k n {some v}) ∧ ∀ φ, hecke v j φ = ∑ a ∈ s, right a φ := by
  classical
  obtain ⟨R, hR, -⟩ := exists_isReps (n := n) (v := v) (j := j)
  let K := Cong k n {v} 0
  have fin : ((· • congruence n {v} 0) '' {a ∈ atPlaces n {some v} | HasOrder a v j}).Finite := by
    refine (R.finite_toSet.image fun b => transp b • congruence n {v} 0).subset ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, e⟩ := (hR.unique (transp a) ⟨transp_mem_At ha.1, ha.2.transp⟩).exists
    exact ⟨b, hb, (leftCoset_eq_iff K).2 (by simpa [transp_mul, transp_inv] using transp_mem_Cong e)⟩
  have rep (C) (hC : C ∈ fin.toFinset) :
      Classical.epsilon (· ∈ C) ∈ SubgroupAtPlaces k n {some v} ∧ Classical.epsilon (· ∈ C) • congruence n {v} 0 = C := by
    obtain ⟨a, ha, rfl⟩ := fin.mem_toFinset.1 hC
    have : a⁻¹ * _ ∈ K := (mem_leftCoset_iff a).1 (Classical.epsilon_spec (p := (· ∈ a • congruence n {v} 0)) ⟨_, 1, K.one_mem, rfl⟩)
    exact ⟨by simpa using (SubgroupAtPlaces k n {some v}).mul_mem ha.1 (mem_Cong_single.1 this).1, ((leftCoset_eq_iff K).2 this).symm⟩
  refine ⟨fin.toFinset.image fun C => Classical.epsilon (· ∈ C), Finset.forall_mem_image.2 fun C hC => (rep C hC).1,
    fun φ => funext fun g => ?_⟩
  rw [Finset.sum_apply, Finset.sum_image]
  · exact finsum_mem_eq_finite_toFinset_sum _ fin
  · exact fun C hC C' hC' e => (rep C hC).2.symm.trans ((congrArg (fun a : G k n => a • congruence n {v} 0) e).trans (rep C' hC').2)

variable (p₀ q ψ F V σ T 𝒲) in
structure Setting : Prop where
  char : IsChar p₀ ψ
  three_le : 3 ≤ n
  meaning : Meaning F V n σ
  cusp : ∀ φ ∈ V n σ, φ ∈ cusp k n
  model : IsModel F V ψ T σ 𝒲
  outside : IsUnramifiedOutside ψ T
  level (v : Place k) : some v ∉ T ∨ bar v = v → ¬below v ∣ p₀ ^ 2 * q

omit [IsImaginaryQuadratic k] in
theorem isUnramChar (hψ : IsChar p₀ ψ) {v : Place k} (hv : ¬below v ∣ p₀) : IsUnramChar v ψ := fun x h0 h => by
  have e (y : Adele k) : x * y = singleAt v (x.2 v * y.2 v) := adele_ext (by simp [h0]) fun w => by
    rcases eq_or_ne w v with rfl | ne
    · simp
    · simp [ne, h w ne]
  have := hψ.local (x.2 v)
  rw [val_natCast_eq_one_iff.2 hv] at this
  simp only [Divides, Nat.cast_zero, neg_zero, WithZero.exp_zero, this, e]
  exact ⟨fun h y => h _, fun h b hb => by simpa using h (singleAt v b) (by simpa using hb)⟩

namespace Setting
variable (S : Setting p₀ q ψ F V σ T 𝒲)
include S
open Classical

def graph : Submodule ℂ ((G k n → ℂ) × (G k n → ℂ)) where
  carrier := {x | x.1 ∈ V n σ ∧ HasWhittaker ψ T x.1 x.2}
  zero_mem' := ⟨zero_mem _, fun _ _ _ => rfl, fun g _ => congrFun whittaker_zero g⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun a ha g => congrArg₂ (· + ·) (h.2.1 a ha g) (h'.2.1 a ha g), fun g hg =>
    (congrFun (whittaker_add S.char (S.cusp _ h.1) (S.cusp _ h'.1)) g).trans (congrArg₂ (· + ·) (h.2.2 hg) (h'.2.2 hg))⟩
  smul_mem' c x h := ⟨Submodule.smul_mem _ c h.1, fun a ha g => congrArg (c * ·) (h.2.1 a ha g), fun g hg =>
    (congrFun (whittaker_smul (φ := x.1) c) g).trans (congrArg (c * ·) (h.2.2 hg))⟩

theorem right_mem (h : (φ, Φ) ∈ S.graph) (hv : v ∈ T) (ha : a ∈ SubgroupAtPlaces k n {v}) : (right a φ, right a Φ) ∈ S.graph := by
  have ha : a ∈ SubgroupAtPlaces k n T := At_mono (by simpa using hv) ha
  refine ⟨(S.meaning.stable φ h.1).1 a, fun b hb g => ?_, fun g hg => ?_⟩
  · have : Commute a b := commute_of_At (Set.disjoint_right.2 (by rintro _ ⟨w, hw, rfl⟩; exact hw)) ha hb.1
    simpa only [right, mul_assoc, this.eq] using h.2.1 b hb (g * a)
  · exact (congrFun (whittaker_right a) g).trans (h.2.2 ((SubgroupAtPlaces k n T).mul_mem hg ha))

theorem eq_zero (h : (φ, 0) ∈ S.graph) : φ = 0 := by
  by_contra ne
  obtain ⟨t, pos, e⟩ := petersson_self_pos (by have := S.three_le; omega) (S.cusp φ h.1) ne
  obtain ⟨c, -, hc⟩ := S.model.inner
  have mem : (0 : Option (Place k) → G k n → ℂ) ∈ Set.pi T (𝒲 ·) := fun v _ => (𝒲 v).zero_mem
  have w : HasWhittaker ψ T φ (∏ v ∈ T, (0 : Option (Place k) → G k n → ℂ) v) := by
    rw [Finset.prod_eq_zero S.outside.infinite rfl]
    exact h.2
  rw [hc 0 mem 0 mem φ h.1 φ h.1 w w, Finset.prod_eq_zero S.outside.infinite (by simp), mul_zero] at e
  exact pos.ne (mod_cast e)

theorem unique {φ'} (h : (φ, Φ) ∈ S.graph) (h' : (φ', Φ) ∈ S.graph) : φ = φ' :=
  sub_eq_zero.1 (S.eq_zero (by simpa using sub_mem h h'))

omit [IsImaginaryQuadratic k] in
theorem loc : ∀ v ∈ T, ∀ W ∈ 𝒲 v, IsLocal v W := fun v hv W hW => (S.model.mem v hv W hW).2.1

theorem exists_rest (hW : ∀ v ∈ T, W v ∈ 𝒲 v) (hv : v ∈ T) (hf : f ∈ 𝒲 v) : ∃ φ, (φ, f * ∏ w ∈ T.erase v, W w) ∈ S.graph ∧
    (∫ g, f g * conj (f g) ∂innerMeasure v = 0 → petersson φ φ = 0) := by
  have mem : Function.update W v f ∈ Set.pi T (𝒲 ·) := fun w hw => by
    rcases eq_or_ne w v with rfl | ne
    · simpa using hf
    · simpa [ne] using hW w hw
  obtain ⟨φ, hφ, w⟩ := S.model.pure _ mem
  obtain ⟨c, -, hc⟩ := S.model.inner
  refine ⟨φ, ⟨hφ, by rwa [Finset.prod_update_of_mem hv, ← Finset.erase_eq] at w⟩, fun z => ?_⟩
  rw [hc _ mem _ mem φ hφ φ hφ w w, Finset.prod_eq_zero hv (by simpa using z), mul_zero]

theorem definite (hW : ∀ v ∈ T, W v ∈ 𝒲 v) (ne : ∀ v ∈ T, W v ≠ 0) (hv : v ∈ T) (hf : f ∈ 𝒲 v)
    (z : ∫ g, f g * conj (f g) ∂innerMeasure v = 0) : f = 0 := by
  obtain ⟨φ, h, e⟩ := S.exists_rest hW hv hf
  obtain rfl : φ = 0 := by
    by_contra ne
    obtain ⟨t, pos, e'⟩ := petersson_self_pos (by have := S.three_le; omega) (S.cusp φ h.1) ne
    exact pos.ne (mod_cast (e z).symm.trans e')
  exact eq_zero_of_mul_rest (fun w hw => S.loc w hw _ (hW w hw)) ne hv (S.loc v hv f hf) (by simpa using h.2.2)

omit [IsImaginaryQuadratic k] in
theorem fixed {U : Set (Place k)} {U'} (h : φ ∈ eqv ψ p₀ q U') (hU : ∀ v ∈ U, some v ∉ T ∨ bar v = v) (sub : some '' U ⊆ U') :
    Fixed (congruence n U 0) φ := fun a ha g => by
  obtain ⟨mem, one⟩ := mem_iwahori_of_mem_principalCongruenceAdelic S.char S.three_le (Cong_le_principalCongruenceAdelic (fun v hv => S.level v (hU v hv)) ha)
  rw [h a mem (At_mono sub ha.1), one, one_mul]

theorem eqv_of_rest (hW : ∀ v ∈ T, W v ∈ 𝒲 v) (hv : v ∈ T) (hf : f ∈ eqv ψ p₀ q {v})
    (h : (φ, f * ∏ w ∈ T.erase v, W w) ∈ S.graph) : φ ∈ eqv ψ p₀ q {v} := fun a ha hA => by
  have r := S.right_mem h hv hA
  rw [right_mul_rest (fun w hw => S.loc w hw _ (hW w hw)) hA,
    show right a f = affine ψ p₀ a • f from funext (hf a ha hA), smul_mul_assoc] at r
  exact congrFun (S.unique r (S.graph.smul_mem (affine ψ p₀ a) h))

theorem eqv_of_pure (hW : ∀ v ∈ T, W v ∈ 𝒲 v ⊓ eqv ψ p₀ q {v}) (h : (φ, ∏ v ∈ T, W v) ∈ S.graph) : φ ∈ eqv ψ p₀ q .univ := by
  have (T' : Finset _) (sub : T' ⊆ T) : φ ∈ eqv ψ p₀ q {v | v ∈ T → v ∈ T'} := by
    induction T' using Finset.induction_on with
    | empty =>
      intro a ha hA g
      have : a ∈ Cong k n {v | some v ∉ T} 0 := mem_Cong_zero.2 ⟨fun w hw => by
        cases w
        exacts [(mem_iwahori_iff.1 ha).1, hA _ (by simpa using hw)], fun v _ => ha.1.2.1 v⟩
      rw [(mem_iwahori_of_mem_principalCongruenceAdelic S.char S.three_le (Cong_le_principalCongruenceAdelic (fun v hv => S.level v (.inl hv)) this)).2, one_mul]
      exact h.2.1 a this g
    | insert v T' _ ih =>
      obtain ⟨hv, sub⟩ := Finset.insert_subset_iff.1 sub
      intro a ha hA g
      have e := S.eqv_of_rest (φ := φ) (fun v hv => (hW v hv).1) hv (hW v hv).2 (by rwa [Finset.mul_prod_erase _ _ hv])
      rw [← part_mul_part_compl {v} a, affine_mul S.char S.three_le (part_mem_iwahori _ ha) (part_mem_iwahori _ ha),
        ← mul_assoc, ih sub _ (part_mem_iwahori _ ha), e _ (part_mem_iwahori _ ha) (part_mem_At _ _)]
      · ring
      intro w hw
      by_cases e : w = v
      · exact agree_part_one (by simpa using e) a
      · exact (agree_part (S := {v}ᶜ) e a).trans (hA w (by simpa [e] using hw))
  exact fun a ha _ => this T le_rfl a ha fun _ h => (h id).elim

theorem isSpherical (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hW : ∀ v ∈ T, W v ∈ 𝒲 v) (ne : ∀ v ∈ T, W v ≠ 0) (rank : F.rank σ = n) {v : Place k}
    (hv : some v ∈ T) (hb : bar v = v) (hf : f ∈ 𝒲 (some v) ⊓ eqv ψ p₀ q {some v}) : IsSpherical v ψ (F.α σ v) f where
  char := isUnramChar S.char fun h => S.level v (.inr hb) ((h.pow two_ne_zero).mul_right q)
  left := (S.model.mem _ hv f hf.1).2.2.2
  fixed := S.fixed hf.2 (by simp [hb]) (by simp)
  isLocal := S.loc _ hv f hf.1
  card := (hF.card_α σ v).trans rank
  eigen j := by
    obtain ⟨φ, h, -⟩ := S.exists_rest hW hv hf.1
    obtain ⟨s, mem, hs⟩ := exists_hecke_eq_sum (n := n) v j
    have loc (w) (hw : w ∈ T) := S.loc w hw _ (hW w hw)
    have eig := S.meaning.hecke v j φ h.1 (S.fixed (S.eqv_of_rest hW hv hf.2 h) (by simp [hb]) (by simp))
    have z : (0, (hecke v j f - heckeValue n v j (F.α σ v) • f) * ∏ w ∈ T.erase (some v), W w) ∈ S.graph := by
      convert sub_mem (sum_mem fun a ha => S.right_mem h hv (mem a ha)) (S.graph.smul_mem (heckeValue n v j (F.α σ v)) h)
        using 1
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub, Prod.fst_sum, ← hs, eig, Prod.smul_fst, sub_self]
      · simp only [Prod.snd_sub, Prod.snd_sum, Prod.smul_snd, sub_mul, hs, Finset.sum_mul, smul_mul_assoc, sub_left_inj]
        exact Finset.sum_congr rfl fun a ha => (right_mul_rest loc (mem a ha)).symm
    refine sub_eq_zero.1 (eq_zero_of_mul_rest loc ne hv (S.loc _ hv _ ?_) (by simpa using z.2.2))
    exact sub_mem (hs f ▸ sum_mem fun a _ => (S.model.mem _ hv f hf.1).2.2.1 a) (Submodule.smul_mem _ _ hf.1)

theorem exists_sum (hφ : φ ∈ V n σ) (he : φ ∈ eqv ψ p₀ q .univ) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (W : Fin m → Option (Place k) → G k n → ℂ) (χ : Fin m → G k n → ℂ),
      (∀ i, ∀ v ∈ T, W i v ∈ 𝒲 v ⊓ eqv ψ p₀ q {v}) ∧ (∀ i, (χ i, ∏ v ∈ T, W i v) ∈ S.graph) ∧ φ = ∑ i, c i • χ i := by
  obtain ⟨Φ, mem, w⟩ := S.model.span φ hφ (S.fixed he (fun _ => .inl) (by simp))
  have e (g) : Φ g = whittaker ψ φ (part (T : Set (Option (Place k))) g) := by
    rw [w.2 (part_mem_At _ g)]
    obtain ⟨m, c, W, hW, rfl⟩ := exists_sum_of_mem_products mem
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.prod_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (Finset.prod_congr rfl fun v hv =>
      (local_part (S.loc v hv _ (hW i v hv)) (Finset.mem_coe.2 hv) g).symm)
  obtain ⟨m, c, W, hW, rfl⟩ := exists_sum_of_mem_products <| mem_products (E := fun v => eqv ψ p₀ q {v}) S.loc mem
    fun v hv g a ha hA x => by
      have hT : a ∈ SubgroupAtPlaces k n T := At_mono (by simpa using hv) hA
      rw [slice_apply, slice_apply, map_mul, mem_At_iff_part.1 hA, ← mul_assoc, e, e, map_mul, mem_At_iff_part.1 hT]
      exact whittaker_mem_eqv he a ha (mem_At_univ a) _
  choose χ h using fun i => S.model.pure (W i) fun v hv => (hW i v hv).1
  refine ⟨m, c, W, χ, hW, h, S.unique (Φ := ∑ i, c i • ∏ v ∈ T, W i v) ⟨hφ, w⟩ ?_⟩
  convert S.graph.sum_mem (t := .univ) fun i _ => S.graph.smul_mem (c i) (x := (χ i, ∏ v ∈ T, W i v)) (h i) using 1
  simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

end Setting

end AutomorphicGLn.Family.Spectral.Phase
