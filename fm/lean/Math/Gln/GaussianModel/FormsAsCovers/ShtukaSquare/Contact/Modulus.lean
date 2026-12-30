import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Involution

noncomputable section

namespace FormsAsCovers.Blur.Contact

open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far 𝔸 Matrix MeasureTheory
open Grand.Sht (flow act)

variable {k L : Lin} [World L] [Arith L] {n : ℕ} {ι κ : Type} [Finite ι] [Finite κ] {θ θ' : Pos} {c ε : ℝ}

def bulk (ψ : ContinuousProfile n) : ℝ := volume.real (tsupport ψ)

@[simp] theorem bulk_nonneg (ψ : ContinuousProfile n) : 0 ≤ bulk ψ := measureReal_nonneg

theorem bulk_smul (h : c ≠ 0) (ψ : ContinuousProfile n) : bulk (c • ψ) = bulk ψ := by unfold bulk tsupport; congr 2; ext; simp [h]

@[simp] theorem bulk_shift (u) (ψ : ContinuousProfile n) : bulk (ψ.shift u) = bulk ψ := by
  have : tsupport (ψ.shift u) = (· + u) ⁻¹' tsupport ψ := tsupport_comp_eq_preimage ψ (Homeomorph.addRight u)
  rw [bulk, this, Measure.real, measure_preimage_add_right]; rfl

theorem bulk_move (g : GL (Fin n) 𝔸) (ψ : ContinuousProfile n) : bulk (ψ.move g) = absDet g * bulk ψ := by
  have : tsupport (ψ.move g) = (g⁻¹.1 *ᵥ ·) ⁻¹' tsupport ψ := tsupport_comp_eq_preimage ψ (𝔸.mulEquiv g⁻¹).toHomeomorph
  rw [bulk, this, Measure.real, ← Measure.map_apply (by fun_prop) (isClosed_tsupport _).measurableSet, map_mulVec_volume]; simp [bulk, Measure.real, (absDet_pos g).le]

def reach (P : Layout Pos (Cond n)) : ℝ := ∑ s, bulk (P.label s).1 / P.kind (P.frame s)

theorem reach_nonneg (P : Layout Pos (Cond n)) : 0 ≤ reach P := Finset.sum_nonneg fun _ _ => div_nonneg (bulk_nonneg _) (Subtype.prop _ : (0 : ℝ) < _).le
theorem reach_sum (P Q : Layout Pos (Cond n)) : reach (P.sum Q) = reach P + reach Q := Fintype.sum_sum_type _

theorem reach_act (e : FarFormula L n ι) (g : GL (Fin n) 𝔸) : reach (e.act g).toLayout = reach e.toLayout :=
  Finset.sum_congr rfl fun _ _ => by simp [bulk_move, mul_div_mul_left, (absDet_pos g).ne']

theorem reach_scale (e : FarFormula L n ι) (ξ : ℝ) : ξ.exp * reach (e.scale ξ).toLayout = reach e.toLayout := by
  rw [reach, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [bulk_smul, ← mul_div_assoc, mul_div_mul_left]

variable [HasField n] (X Y : (Sht (matrices L) n).Sub ι)

def halfModulus₂ (θ : Pos) (X : (Sht (matrices L) n).Sub ι) : ℝ := ⨅ e : FarFormula L n ι, (Sht.gap X e + θ * reach e.toLayout)

instance instNonemptyFarFormula : Nonempty (FarFormula L n ι) := ⟨.const ⊤⟩

theorem halfModulus_le_gap_add (e : FarFormula L n ι) : halfModulus₂ θ X ≤ Sht.gap X e + θ * reach e.toLayout :=
  ciInf_le ⟨0, Set.forall_mem_range.2 fun e => add_nonneg (Sht.gap_nonneg X e) (mul_nonneg θ.2.le (reach_nonneg _))⟩ e

variable {X} in
theorem le_modulus (h : ∀ e : FarFormula L n ι, c ≤ Sht.gap X e + θ * reach e.toLayout) : c ≤ halfModulus₂ θ X := le_ciInf h

theorem modulus_nonneg₂ : 0 ≤ halfModulus₂ θ X := le_modulus fun e => add_nonneg (Sht.gap_nonneg X e) (mul_nonneg θ.2.le (reach_nonneg _))

theorem modulus_mono₂ (l : θ ≤ θ') : halfModulus₂ θ X ≤ halfModulus₂ θ' X := le_modulus fun e => by grw [halfModulus_le_gap_add X e, mul_le_mul_of_nonneg_right (show θ.1 ≤ θ' from l) (reach_nonneg _)]

theorem modulus_le_dist_add : halfModulus₂ θ X ≤ dist X Y + halfModulus₂ θ Y := sub_le_iff_le_add'.1 <| le_modulus fun e => by
  have : Sht.gap X e ≤ dist X Y + Sht.gap Y e := (Sht.incl _ n).dist_eq X Y ▸ e.gap_le_dist ..
  linarith [halfModulus_le_gap_add (θ := θ) X e]

theorem modulus_inf_le : halfModulus₂ θ (X ⊓ Y) ≤ halfModulus₂ θ X + halfModulus₂ θ Y := sub_le_iff_le_add.1 <| le_modulus fun e => sub_le_comm.1 <| le_modulus fun f => by
  have : Sht.gap (X ⊓ Y) (e.inf f) ≤ Sht.gap X e + Sht.gap Y f := by rw [Sht.gap, Hom.map_inf]; exact e.gap_inf_le ..
  have r : reach (e.inf f).toLayout = _ := reach_sum e.toLayout f.toLayout
  linarith [r ▸ halfModulus_le_gap_add (θ := θ) (X ⊓ Y) (e.inf f)]

theorem modulus_map_le (f : Mat ι κ) : halfModulus₂ θ (X.map f) ≤ halfModulus₂ θ X := le_modulus fun e => (halfModulus_le_gap_add _ (e.map f)).trans <|
  add_le_add (by rw [Sht.gap, Hom.map_map]; exact e.gap_map_le ..) le_rfl

theorem modulus_comap_le (f : Mat κ ι) : halfModulus₂ θ (X.comap f) ≤ halfModulus₂ θ X := le_modulus fun e => (halfModulus_le_gap_add _ (e.comap f)).trans <|
  add_le_add (by rw [Sht.gap, Hom.map_comap]; exact e.gap_comap_le ..) le_rfl

@[simp] theorem modulus_perm₂ (g) : halfModulus₂ θ (perm g X) = halfModulus₂ θ X := by
  have h g (X : (Sht (matrices L) n).Sub ι) : halfModulus₂ θ (perm g X) ≤ halfModulus₂ θ X := le_modulus fun e => (halfModulus_le_gap_add _ (e.move g)).trans <|
    add_le_add (by rw [Sht.gap, SitedFieldEmbedding.map_perm]; exact (e.gap_move ..).le) le_rfl
  exact (h g X).antisymm (by simpa [← perm_mul, perm_one] using h g⁻¹ (perm g X))

@[simp] theorem modulus_const (C : (Const L).Sub ι) : halfModulus₂ θ (Sht.const (matrices L) n C) = 0 :=
  le_antisymm ((halfModulus_le_gap_add _ (.const C)).trans (by simp [Sht.gap, reach])) (modulus_nonneg₂ _)

@[simp] theorem modulus_act₂ (g : GL (Fin n) 𝔸) : halfModulus₂ θ (act _ g X) = halfModulus₂ θ X := by
  have h g (X : (Sht (matrices L) n).Sub ι) : halfModulus₂ θ (act _ g X) ≤ halfModulus₂ θ X := by
    by_cases m : g ∈ linearGL n
    · exact le_modulus fun e => (halfModulus_le_gap_add _ (e.act g)).trans (by rw [Sht.gap_act _ m, reach_act])
    · rw [Sht.act_of_notMem m]; rfl
  exact (h g X).antisymm (by simpa using h g⁻¹ (act _ g X))

theorem modulus_flow₂ (ξ : ℝ) : halfModulus₂ (.exp ξ * θ) (flow _ n ξ X) = halfModulus₂ θ X := by
  have h θ ξ (X : (Sht (matrices L) n).Sub ι) : halfModulus₂ (.exp ξ * θ) (flow _ n ξ X) ≤ halfModulus₂ θ X :=
    le_modulus fun e => (halfModulus_le_gap_add _ (e.scale ξ)).trans_eq (by rw [Sht.gap_flow, ← reach_scale e ξ, Positive.val_mul, Pos.exp_coe]; ring)
  refine (h θ ξ X).antisymm (le_of_eq_of_le ?_ (h _ (-ξ) _))
  congr 1
  exacts [Subtype.ext (by simp [Real.exp_neg]), by simp [Sht.flow_flow]]

def shallow : Filter Pos := comap Subtype.val (𝓝 0)

instance : shallow.NeBot := mem_closure_iff_comap_neBot.1 (show (0 : ℝ) ∈ closure (Set.Ioi 0) by simp)

theorem tendsto_shallow : Tendsto Subtype.val shallow (𝓝 0) := tendsto_comap

theorem eventually_mul_lt (c : ℝ) (p : 0 < ε) : ∀ᶠ θ in shallow, θ.1 * c < ε := (tendsto_shallow.mul_const c).eventually_lt_const (by simpa)

theorem eventually_modulus_lt₂ (p : 0 < ε) : ∀ᶠ θ in shallow, halfModulus₂ θ X < ε := by
  obtain ⟨e, l⟩ := Sht.exists_gap_lt X p
  exact (eventually_mul_lt (reach e.toLayout) (sub_pos.2 l)).mono fun θ h => by linarith [halfModulus_le_gap_add (θ := θ) X e]

variable [NeZero n]

def modulus (θ : Pos) (X : (Sht (matrices L) n).Sub ι) : ℝ := 2 * halfModulus₂ θ X + 2 * halfModulus₂ θ (mirror L n X)

@[simp] theorem modulus_mirror : modulus θ (mirror L n X) = modulus θ X := by simp [modulus, add_comm]
@[simp] theorem modulus_perm (g) : modulus θ (perm g X) = modulus θ X := by simp [modulus, SitedFieldEmbedding.map_perm]
theorem modulus_flow (ξ : ℝ) : modulus (.exp ξ * θ) (flow _ n ξ X) = modulus θ X := by simp [modulus, mirror_flow, modulus_flow₂]

theorem modulus_act {g : GL (Fin n) 𝔸} (d : absDet g = 1) : modulus θ (act _ g X) = modulus θ X := by
  by_cases m : g ∈ linearGL n
  · simp [modulus, mirror_act _ m, d]
  · rw [Sht.act_of_notMem m]; rfl

theorem modulus_le_dist : modulus θ X ≤ 4 * dist X Y + modulus θ Y := by
  have := modulus_le_dist_add (θ := θ) (mirror L n X) (mirror L n Y)
  rw [Emb.dist_eq] at this; unfold modulus; linarith [modulus_le_dist_add (θ := θ) X Y]

theorem eventually_modulus_lt (p : 0 < ε) : ∀ᶠ θ in shallow, modulus θ X < ε := by
  have q : 0 < ε / 4 := by positivity
  filter_upwards [eventually_modulus_lt₂ X q, eventually_modulus_lt₂ (mirror L n X) q] with θ a b
  unfold modulus; linarith

end FormsAsCovers.Blur.Contact
