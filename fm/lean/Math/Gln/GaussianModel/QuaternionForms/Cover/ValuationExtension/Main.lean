import Gln.GaussianModel.QuaternionForms.Cover.ValuationExtension.RootValues
import Gln.GaussianModel.QuaternionForms.Specialisation.Scale.Main
import Gln.GaussianModel.QuaternionForms.ValuedField.Residue.Results

noncomputable section
namespace GaussianFoundations.Laurent.OpAction.Over
open QuaternionForms Set Filter Topology MeasureTheory

variable {F L E Δ : Type} [CField L] [OpField E] [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ] {ρ : OpAction Δ L}

section
variable [CField F] {φ : F →ₒ L}

theorem exists_special (o : ρ.Over φ) (c : consts L = (consts F).map φ.toRingHom) (z : Special F E) :
    ∃ (E' : Type) (_ : OpField E') (j : E →ₒ E') (z' : Special L E'), ∀ x, (φ x ∈ z'.finite ↔ x ∈ z.finite) ∧ z' (φ x) = j (z x) := by
  obtain ⟨E', _, j, x, h⟩ := Extend.exists_point o z
  obtain ⟨z', rfl⟩ := Special.exists_point_eq x (by rw [c]; rintro _ ⟨a, m, rfl⟩; exact ⟨_, h (.mk a ((entire F).const_mem m))⟩)
  have k a (m : a ∈ entire F) := (z'.isPoint_point (φ a) _).1 (h (.mk a m))
  have e : z'.comp φ (fun a m => (k a ((entire F).const_mem m)).1) = z.map j :=
    Special.ext_entire fun a m => (toOp E').injective (by simpa using (k a m).2)
  exact ⟨E', _, j, z', fun x => ⟨by simpa using congrArg (x ∈ ·.finite) e, by simpa using congrArg (·.toFun x) e⟩⟩

theorem conjugate_special (o : ρ.Over φ) (c : consts L = (consts F).map φ.toRingHom) (z z' : Special L E) (h : ∀ x, z' (φ x) = z (φ x)) :
    ∃ d, ∀ a, (a ∈ z'.finite ↔ ρ d a ∈ z.finite) ∧ z' a = z (ρ d a) := by
  have k (z : Special L E) a (m : a ∈ consts F) : φ a ∈ z.finite := z.finite.const_mem (c.ge ⟨a, m, rfl⟩)
  have e : z'.comp φ (k z') = z.comp φ (k z) := Special.ext (by simpa)
  obtain ⟨g, f⟩ := ρ.toAction.conjugate z.point z'.point fun ι _ X m => by
    rw [over_iff.1 o, Galois.SitedFieldEmbedding.range_apply] at m
    obtain ⟨X, rfl⟩ := m
    simpa using congrArg (·.point X) e
  have e : z' = z.comp (ρ g⁻¹) (by rw [c]; rintro _ ⟨a, m, rfl⟩; simpa [o.fixes] using k z a m) := Special.ext_point fun _ _ X => by simp [f]
  exact ⟨g⁻¹, by simp [e]⟩

end

variable [VField F] {φ : F →ₒ L}

theorem mem_tight (o : ρ.Over φ) {z : Special L E} (h : ∀ a, 0 < v a → z.Vanishes (φ a)) (a : L) : a ∈ (Special.Scale.ofValued φ h).tight := by
  obtain ⟨N, G, _, _, _, _, _, σ, i, j, o', f, rfl, a, rfl⟩ := Extend.exists_small o a
  obtain ⟨u, n, ap⟩ := o'.exists_isNormal f a
  obtain ⟨x, hx⟩ := n.directIntegral_mem_range o' ap.symm
  refine (Special.Scale.mem_tight _).2 fun ε e => ?_
  let W := {g | ‖σ g⁻¹ a - a‖ < ε / 2}
  have w : IsOpen W := isOpen_lt (((σ.continuous a).comp continuous_inv).sub continuous_const).norm continuous_const
  have pos : 0 < ‖u W‖ := by
    rw [u.rank w.measurableSet, n.law]; exact ENNReal.toReal_pos (w.measure_ne_zero _ ⟨1, by simpa [W]⟩) (measure_ne_top _ _)
  have near : ‖u W * (i x - a)‖ ≤ ε / 2 * ‖u W‖ := by
    have := (σ.integrand_conj ap.symm).hasDirectIntegral_iff.2 hx.symm 1 W w.measurableSet
    simp only [inv_one, σ.one_apply] at this
    rw [u.rank w.measurableSet]
    exact this.trans <| (le_abs_self _).trans <| norm_setIntegral_le_of_norm_le_const (E := ℝ) (measure_lt_top ..) fun g m => by
      simpa using le_of_lt m
  obtain ⟨q, m, idem, ⟨r, hr⟩, big, far⟩ : ∃ q ∈ z.finite, q * q = q ∧ (∃ r, r * j (u W) = q) ∧ ‖u W‖ ≤ ‖q‖ ∧ q ⫫ a := by
    obtain ⟨p, m, k, ⟨c, d⟩, -⟩ := exists_entire_idem (1 - j (u W))
    obtain ⟨g, fix, far⟩ := (show j (u W) ⫫ a by apart).exists_copy (1 - p)
    have idem : p * p = p := by nth_rw 2 [d]; rw [← mul_assoc, k, d]
    have l : ‖p‖ ≤ ‖1 - j (u W)‖ := d ▸ rank_mul_le_left ..
    rw [rank_one_sub (by rw [← map_mul, u.idem]), j.rank_map] at l
    refine ⟨_, z.finite.smul_mem g (sub_mem (one_mem _) (z.entire_le m)), by rw [← smul_mul', (IsIdempotentElem.one_sub idem).eq], ⟨g • (1 - p), ?_⟩,
      by rw [rank_smul, rank_one_sub idem]; linarith, far⟩
    rw [← fix, ← smul_mul']; congr 1
    linear_combination (norm := noncomm_ring) k
  obtain ⟨s, small⟩ := Special.Scale.exists_pol_lt _ (Special.Scale.mem_tight_ofValued (h := h) x) (mul_pos (half_pos e) pos)
  obtain ⟨t, t', τ, l, -, has, far'⟩ := (Special.Scale.ofValued _ h).exists_apart (lt_add_one s) q
  replace small := small τ ((EReal.coe_le_coe l.le).trans (Special.Scale.le_val _ has))
  have k := z.pol_tensor_idem (show j a * τ ⫫ q by apart) m idem
  rw [(show j a * τ ⫫ q by apart).commute.eq,
    show q * (j a * τ) = q * (j.comp i x * τ) + -r * j (u W * (i x - a)) * τ by rw [← hr, map_mul, map_sub, OpHom.comp_apply]; noncomm_ring] at k
  have := k.ge.trans <| (z.pol_add_le ..).trans <| add_le_add (z.pol_mul_le ..) ((z.pol_le_rank _).trans (rank_mul_le_mid ..))
  rw [z.pol_eq_zero.2 m, j.rank_map] at this
  exact ⟨t, t', τ, has, by nlinarith [z.pol_nonneg (j a * τ)]⟩

theorem exists_valuation (o : ρ.Over φ) (c : consts L = (consts F).map φ.toRingHom) : ∃ w : L → EReal, IsValuation w ∧ ∀ x, w (φ x) = v x := by
  obtain ⟨E, _, j, z, e⟩ := o.exists_special c (red (E := F)).special
  have h a (p : 0 < v a) : z.Vanishes (φ a) :=
    have k := NHom.centred_special (x := red (E := F)) (fun _ => red_eq_zero_of_pos) p
    ⟨(e a).1.2 k.finite, by rw [(e a).2, k.eq, map_zero]⟩
  exact ⟨_, Special.Scale.isValuation _ (o.mem_tight h), Special.Scale.val_ofValued⟩

end GaussianFoundations.Laurent.OpAction.Over
