import Gln.Reciprocity.FontaineMazur.Boxes.Defs
import Gln.Reciprocity.FontaineMazur.Boxes.Digits.Levels
import Gln.Reciprocity.FontaineMazur.Boxes.Tight.Defs

noncomputable section

open Function Finset Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Boxes

namespace Tight

section Energy

variable (M : Model) {V : Type} [AddCommGroup V] [Finite V] {C : ∀ p, M.Place p → AddSubgroup V}
  {A A' : AddSubgroup V} {w b X τ ε : ℝ}

theorem logIndex_anti (le : A' ≤ A) : logIndex A ≤ logIndex A' := by
  simpa only [logRange_mk] using logRange_mono (mk_factorsThrough le)

omit [Finite V] in
theorem logIndex_nonneg (A : AddSubgroup V) : 0 ≤ logIndex A := log_natCast_nonneg _

variable (hb : 0 < b) (hX : 0 < X)
include hb hX

theorem energy_piece {J : ∀ p, M.Place p → Prop} [∀ p v, Decidable (J p v)] (le : A' ≤ A)
    (near : |(M.integral (window w X) fun p v => if J p v then 1 else 0) - τ| ≤ ε)
    (avoids : ∀ p v, J p v → ∀ x ∈ A, x ∈ C p v → x ∈ A')
    (covers : ∀ p v, ¬J p v → ∀ x ∈ A, ∃ y ∈ C p v, x - y ∈ A') :
    M.energy C w b X τ A' - ε ^ 2 * logIndex A' ≤ M.energy C w b X τ A - ε ^ 2 * logIndex A := by
  have sup (p v) : C p v ⊔ A' ⊔ A = C p v ⊔ A := by rw [sup_assoc, sup_of_le_right le]
  have inf (p v) : (C p v ⊔ A') ⊓ A = if J p v then A' else A := by
    split_ifs with j
    · rw [sup_comm, sup_inf_assoc_of_le _ le]
      exact sup_of_le_left fun x hx => avoids p v j x hx.2 hx.1
    · refine inf_of_le_right fun x hx => ?_
      obtain ⟨y, hy, mem⟩ := covers p v j x hx
      simpa using AddSubgroup.add_mem_sup hy mem
  have mass (p v) : logIndex (C p v ⊔ A') =
      logIndex (C p v ⊔ A) + (if J p v then 1 else 0) * (logIndex A' - logIndex A) := by
    have := congrArg M.mass (M.infoMod_coneAdd (C p v ⊔ A') A).1
    simp only [Points.mass_coneAdd, Points.mass_infoMod, sup, inf] at this
    split_ifs at this ⊢ <;> linarith
  have := M.norm_sq_le_of_inf_eq le inf (M.isBarycentre _ w hb hX) (M.isBarycentre _ w hb hX)
  simp only [Model.energy, sup, mass, Model.integral_add, Model.integral_mul_const] at this ⊢
  linarith [mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 near).1 (abs_le.1 near).2)
    (sub_nonneg.2 (logIndex_anti le))]

theorem dist_sq_le_of_energy {τ : ℝ≥0} (hw : w ≤ 1) (hτ : τ ≤ 1) (le : ∀ p v, A' ≤ C p v)
    (h : M.energy C w b X τ A' - ε ^ 2 * logIndex A' ≤ M.energy C w b X τ A - ε ^ 2 * logIndex A) :
    dist (M.barycentre (fun p v => M.infoMod (C p v)) w b X) (τ • M.whole V) ^ 2 ≤
      17 * logIndex A + (log (Nat.card V) - logIndex A') + ε ^ 2 * log (Nat.card V) := by
  have top := (M.isBarycentre (fun p v => M.infoMod (C p v ⊔ A)) w hb hX).norm_le (c := ‖M.infoMod A‖)
    fun p _ v => le_of_sq_le_sq (by simpa only [M.norm_infoMod_sq] using logIndex_anti le_sup_right)
      (EuclideanCone.norm_nonneg _)
  replace top := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (top.trans
    (mul_le_mul_of_nonneg_right (Window.weight_le_four hw hX) (EuclideanCone.norm_nonneg _))) 2
  rw [mul_pow, M.norm_infoMod_sq] at top
  have sq : (τ : ℝ) ^ 2 ≤ 1 := pow_le_one₀ τ.2 hτ
  have bot : logIndex A' ≤ log (Nat.card V) := logRange_mk A' ▸ logRange_le_log_card _
  have nonneg : 0 ≤ M.integral (window w X) fun p v => logIndex (C p v ⊔ A) :=
    M.integral_nonneg fun _ _ _ => logIndex_nonneg _
  simp only [Model.energy, sup_of_le_left (le _ _)] at h
  rw [dist_sq_eq, EuclideanCone.norm_smul, mul_pow, M.norm_whole_sq, EuclideanCone.inner_smul_right,
    M.inner_whole, (M.isBarycentre _ w hb hX).mass_eq]
  simp only [Points.mass_infoMod]
  linarith [mul_nonneg τ.coe_nonneg nonneg, mul_le_of_le_one_left (logIndex_nonneg A) sq,
    mul_le_of_le_one_left (sub_nonneg.2 bot) sq, mul_nonneg (sq_nonneg ε) (logIndex_nonneg A),
    mul_le_mul_of_nonneg_left bot (sq_nonneg ε)]

end Energy

variable {B : Base} {N ι : Type} [AddCommGroup N] [Module B.Adic N]

def divisible (l : ι → N →ₗ[B.Adic] B.Adic) (t j : ℕ) (s : Finset ι) : AddSubgroup (B.Level N t) where
  carrier := {x | ∃ f, Submodule.Quotient.mk f = x ∧ (∀ i, B.gen ^ j ∣ l i f) ∧ ∀ i ∈ s, B.gen ^ (j + 1) ∣ l i f}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl, h⟩ ⟨f', rfl, h'⟩
    exact ⟨f + f', rfl, fun i => by simpa using (h.1 i).add (h'.1 i), fun i hi => by
      simpa using (h.2 i hi).add (h'.2 i hi)⟩
  neg_mem' := by
    rintro _ ⟨f, rfl, h⟩
    exact ⟨-f, rfl, by simpa using h⟩

variable [Module.Free B.Adic N] [Module.Finite B.Adic N] [Fintype ι] [DecidableEq ι]
  {l : ι → N →ₗ[B.Adic] B.Adic}

theorem exists_inverse (b : Module.Basis ι B.Adic N) (h : LinearIndependent B.Adic l) :
    ∃ (e : ℕ) (ψ : (ι → B.Adic) →ₗ[B.Adic] N), (∀ z i, l i (ψ z) = B.gen ^ e * z i) ∧
      ∀ f, (ψ fun i => l i f) = B.gen ^ e • f := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix ι ι B.Adic, ∀ f, (fun i => l i f) = A.mulVec (b.equivFun f) :=
    ⟨LinearMap.toMatrix' (LinearMap.pi l ∘ₗ b.equivFun.symm.toLinearMap), fun f => by
      rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      rfl⟩
  have ne : A.det ≠ 0 := fun zero => by
    obtain ⟨v, ne, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 zero
    refine ne (funext (Fintype.linearIndependent_iff.1 h v (LinearMap.ext fun f => ?_)))
    have := Matrix.dotProduct_mulVec v A (b.equivFun f)
    rw [← hA, hv] at this
    simpa [dotProduct] using this
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible B.Adic
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible ne hu
  have dvd : u ∣ B.gen := Ideal.mem_span_singleton.1 (hu.maximalIdeal_eq ▸ B.not_isUnit_gen)
  obtain ⟨c, hc⟩ := he.dvd.trans (pow_dvd_pow_of_dvd dvd e)
  refine ⟨e, b.equivFun.symm.toLinearMap ∘ₗ (c • A.adjugate).mulVecLin, fun z i => ?_, fun f => ?_⟩
  · rw [congrFun (hA _) i, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
      mul_comm c, ← hc, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  · rw [hA, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.smul_mul,
      Matrix.adjugate_mul, smul_smul, mul_comm c, ← hc, Matrix.smul_mulVec, Matrix.one_mulVec, map_smul,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem exists_dist_sq_le (basis : Module.Basis ι B.Adic N) (h : LinearIndependent B.Adic l) :
    ∃ c : ℝ, ∀ (M : Model) {t : ℕ} {w b X ε : ℝ} {τ : ℝ≥0}, w ≤ 1 → τ ≤ 1 → 0 < b → 0 < X →
    ∀ (J : ι → ∀ p, M.Place p → Prop) [∀ i p v, Decidable (J i p v)]
    (form : ∀ p, M.Place p → N →ₗ[B.Adic] B.Adic), (∀ p v, Surjective (form p v)) →
    (∀ i p v, J i p v → ∃ μ : ι → B.Adic, form p v = l i + B.gen • ∑ k, μ k • l k) →
    (∀ i, |(M.integral (window w X) fun p v => if J i p v then 1 else 0) - τ| ≤ ε) →
    dist (M.barycentre (fun p v => M.infoMod (if ∃ i, J i p v then (B.read t (form p v)).ker else ⊤)) w b X)
      (τ • M.whole _) ^ 2 ≤ c + ε ^ 2 * log (Nat.card (B.Level N t)) := by
  obtain ⟨e, ψ, right, left⟩ := exists_inverse basis h
  refine ⟨18 * log (Nat.card (B.Level N e)), fun M t w b X ε τ hw hτ hb hX J _ form onto near mean => ?_⟩
  let C (p v) := if ∃ i, J i p v then (B.read t (form p v)).ker else ⊤
  have memC (p v) (f : N) : Submodule.Quotient.mk f ∈ C p v ↔ (∃ i, J i p v) → B.gen ^ t ∣ form p v f := by
    dsimp only [C]
    split_ifs with h <;> simp only [h] <;> simp [B.frac_eq_zero]
  have close {i p v j f} (marked : J i p v) (h : ∀ k, B.gen ^ j ∣ l k f) :
      B.gen ^ (j + 1) ∣ form p v f - l i f := by
    obtain ⟨μ, hμ⟩ := near i p v marked
    simpa [hμ, pow_succ'] using mul_dvd_mul_left B.gen (dvd_sum (s := univ) fun k _ => (h k).mul_left (μ k))
  have succ (j : ℕ) := pow_dvd_pow B.gen j.le_succ
  let E (A : AddSubgroup (B.Level N t)) := M.energy C w b X τ A - ε ^ 2 * logIndex A
  have piece {j} (lo : e ≤ j) (hi : j < t) (s i) : E (divisible l t j (insert i s)) ≤ E (divisible l t j s) := by
    refine energy_piece M hb hX (fun x ⟨f, eq, h, h'⟩ => ⟨f, eq, h, fun k hk => h' k (mem_insert_of_mem hk)⟩)
      (mean i) ?_ ?_
    · rintro p v marked _ ⟨f, rfl, h, h'⟩ mem
      exact ⟨f, rfl, h, (forall_mem_insert ..).2 ⟨(dvd_iff_dvd_of_dvd_sub (close marked h)).1
        ((pow_dvd_pow _ hi).trans ((memC ..).1 mem ⟨i, marked⟩)), h'⟩⟩
    rintro p v other _ ⟨f, rfl, h, h'⟩
    by_cases marked : ∃ k, J k p v
    swap
    · exact ⟨_, (memC p v f).2 (absurd · marked), by simp⟩
    obtain ⟨k, marked⟩ := marked
    obtain ⟨y, hy⟩ : ∃ y, ∀ k, l k y = if k = i then l i f else 0 := by
      obtain ⟨c, hc⟩ := (pow_dvd_pow _ lo).trans (h i)
      exact ⟨ψ (Pi.single i c), fun k => by simp [right, Pi.single_apply, hc]⟩
    have low (k) : B.gen ^ j ∣ l k y := by rw [hy]; split_ifs <;> simp [h]
    have high := close marked low
    rw [hy, if_neg (by rintro rfl; exact other marked), sub_zero] at high
    obtain ⟨u, hu⟩ := onto p v 1
    refine ⟨Submodule.Quotient.mk (y - form p v y • u), (memC ..).2 fun _ => by simp [hu],
      f - (y - form p v y • u), rfl, fun k => ?_, fun k hk => ?_⟩ <;>
      rw [← sub_add, map_add, map_sub, map_smul]
    · exact ((h k).sub (low k)).add (((succ j).trans high).mul_right _)
    · refine .add ?_ (high.mul_right _)
      obtain rfl | ne := eq_or_ne k i
      · simp [hy]
      · simpa [hy, ne] using h' k (mem_of_mem_insert_of_ne hk ne)
  have chain (j) (lo : e ≤ j) (hi : j ≤ max e t) : E (divisible l t j ∅) ≤ E (divisible l t e ∅) := by
    induction j, lo using Nat.le_induction with
    | base => rfl
    | succ j lo ih =>
      have next : divisible l t (j + 1) ∅ = divisible l t j univ := AddSubgroup.ext fun x =>
        exists_congr fun f => and_congr_right' (by simpa using fun (h : ∀ _, _) i => (succ j).trans (h i))
      rw [next]
      induction (univ : Finset ι) using Finset.induction with
      | empty => exact ih (by omega)
      | insert i s _ ih => exact (piece lo (by omega) s i).trans ih
  have deep := pow_dvd_pow B.gen (le_max_right e t)
  have top : logIndex (divisible l t e ∅) ≤ log (Nat.card (B.Level N e)) := by
    refine log_le_log (mod_cast Nat.card_pos) (Nat.cast_le.2 (Nat.card_le_card_of_surjective
      (fun x : B.Level N e => QuotientAddGroup.mk (Submodule.Quotient.mk x.out)) ?_))
    rintro ⟨⟨f⟩⟩
    obtain ⟨f', hf⟩ := (B.mk_eq_zero (n := e) (f := (Submodule.Quotient.mk f : B.Level N e).out - f)).1
      (by rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_out, sub_self])
    exact ⟨Submodule.Quotient.mk f, QuotientAddGroup.eq_iff_sub_mem.2 ⟨B.gen ^ e • f', by rw [hf]; rfl, by simp⟩⟩
  have bot : log (Nat.card (B.Level N t)) - logIndex (divisible l t (max e t) ∅) ≤
      log (Nat.card (B.Level N e)) := by
    simp only [B.log_card_level]
    obtain le | le := le_total t e
    · exact (sub_le_self _ (logIndex_nonneg _)).trans (by have := B.unit_pos; gcongr)
    have : logRange (fun x : B.Level N t => B.gen ^ e • x) ≤ logIndex (divisible l t (max e t) ∅) := by
      refine (logRange_mono fun x y eq => ?_).trans_eq (logRange_mk _)
      obtain ⟨f, hf, h, -⟩ := QuotientAddGroup.eq_iff_sub_mem.1 eq
      choose z hz using fun i => deep.trans (h i)
      rw [← sub_eq_zero, ← smul_sub, ← hf, ← Submodule.Quotient.mk_smul, B.mk_eq_zero, ← left]
      exact ⟨ψ z, by rw [← map_smul, funext hz]; rfl⟩
    rw [B.logRange_pow_smul N le] at this
    linarith
  refine (dist_sq_le_of_energy M hb hX hw hτ ?_ (chain _ (le_max_left ..) le_rfl)).trans (by linarith)
  rintro p v _ ⟨f, rfl, h, -⟩
  exact (memC ..).2 fun ⟨i, marked⟩ =>
    deep.trans ((dvd_iff_dvd_of_dvd_sub ((succ _).trans (close marked h))).2 (h i))

theorem large (a : ℝ) : ∀ᶠ C : ℕ in Filter.atTop, a ≤ C := tendsto_natCast_atTop_atTop.eventually_ge_atTop a

end Tight

namespace AdicRep.Reader

variable {Γ : Type} [Group Γ] {B : Base} {L : AdicRep Γ B} {R : L.Reader} {g : Fin L.rank → Γ}

theorem IsBasis.form_of_mem (h : R.IsBasis g) {i x} (mem : (g i)⁻¹ * x ∈ L.coarse) :
    ∃ μ : Fin L.rank → B.Adic, R.form x = R.form (g i) + B.gen • ∑ j, μ j • R.form (g j) := by
  simpa only [inv_mul_cancel_right] using h.near i _ (L.normal.mem_comm mem)

theorem IsBasis.classes_injective (h : R.IsBasis g) : Injective fun i => (g i : Γ ⧸ L.coarse) := fun i k eq => by
  obtain ⟨μ, hμ⟩ := h.form_of_mem (QuotientGroup.eq.1 eq)
  have := h.independent.fintypeLinearCombination_injective (a₁ := Pi.single k 1)
    (a₂ := Pi.single i 1 + B.gen • μ) (by
      rw [map_add, map_smul, Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single,
        one_smul, one_smul]
      exact hμ)
  by_contra ne
  exact B.not_isUnit_gen (isUnit_of_dvd_one ⟨μ k, by simpa [Ne.symm ne] using congrFun this k⟩)

theorem IsBalanced.total_eq (hR : R.IsBalanced) : R.total = L.rank := by
  classical
  obtain ⟨g, h⟩ := hR
  have := Fintype.ofFinite (Γ ⧸ L.coarse)
  have eq (c : Γ ⧸ L.coarse) : (R.weight c.out : ℝ) =
      if c ∈ univ.image fun i => (g i : Γ ⧸ L.coarse) then (L.coarse.index : ℝ) else 0 := by
    simp [h.weight_eq, ← QuotientGroup.eq, apply_ite NNReal.toReal]
  simp only [total, eq, finsum_eq_sum_of_fintype, Fintype.sum_ite_mem, sum_const,
    card_image_of_injective _ h.classes_injective]
  simp [L.finiteIndex.index_ne_zero]

theorem IsBalanced.dist_whole_le (hR : R.IsBalanced) (W : FrobeniusSetting Γ) : ∃ C : ℝ, ∀ S : W.Stage,
    S.level ≤ L.coarse → ∀ {t : ℕ} {X : ℝ}, ((t : ℝ) + 2) ^ W.chebotarev L.coarse ≤ X →
    ∀ {γ : Γ} {w : ℝ≥0} {D η}, w ≤ 1 → S.IsBarycentre (window w X) D
      (fun _ v => R.weight (γ⁻¹ * S.frob v) • S.info (B.read t (R.form (γ⁻¹ * S.frob v)))) η →
    dist η (w • S.whole _) ≤ C := by
  classical
  obtain ⟨g, h⟩ := hR
  obtain ⟨c, key⟩ := Tight.exists_dist_sq_le (ι := Fin L.rank) (Module.finBasis B.Adic L.M) h.independent
  refine ⟨L.coarse.index * √(c + L.rank * B.unit), fun S fine t X far γ w D η hw hη => ?_⟩
  have index := L.finiteIndex.index_ne_zero.pos
  have hX : 0 < X := lt_of_lt_of_le (by positivity) far
  have hb : 0 < L.coarse.index * D / X := by have := hη.pos; positivity
  have near := key S.toModel (t := t) (w := w) (ε := (t + 2)⁻¹) (τ := w / L.coarse.index) hw
    (div_le_one_of_le₀ (hw.trans (mod_cast index)) (by positivity)) hb hX
    (fun i _ v => (g i)⁻¹ * (γ⁻¹ * S.frob v) ∈ L.coarse) (fun _ v => R.form (γ⁻¹ * S.frob v))
    (fun _ _ => R.surjective _) (fun _ _ _ => h.form_of_mem) fun i => by
      simpa [mul_assoc] using S.equidistributed L.coarse fine (γ * g i) (by simp) far w.coe_nonneg
  have small : ((t : ℝ) + 2)⁻¹ ^ 2 * log (Nat.card (L.Reg t)) ≤ L.rank * B.unit := by
    rw [B.log_card_level, inv_pow, inv_mul_le_iff₀ (by positivity), ← rank]
    have := B.unit_pos
    linarith [show 0 ≤ ((t : ℝ) ^ 2 + 3 * t + 4) * (L.rank * B.unit) by positivity]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le (near.trans (by linarith)))
    L.coarse.index.cast_nonneg)
  refine .trans ?_ (dist_smul_smul (L.coarse.index : ℝ≥0) _ _)
  rw [smul_smul, mul_div_cancel₀ _ (by positivity)]
  congr 1
  rw [show D = L.coarse.index * D / X * X / (L.coarse.index : ℝ≥0) by push_cast; field_simp] at hη
  refine hη.unique (((S.isBarycentre _ _ hb hX).smul (by positivity)).congr fun p _ v => ?_)
  rw [h.weight_eq]
  split_ifs
  · exact congrArg _ (S.info_congr fun x y => by simp [QuotientAddGroup.eq_iff_sub_mem, sub_eq_zero])
  · rw [Points.infoMod, S.info_of_forall_eq fun _ _ => QuotientAddGroup.eq.2 (AddSubgroup.mem_top _)]
    simp [EuclideanCone.zero_smul]

end AdicRep.Reader

end FontaineMazurTheory.Boxes
