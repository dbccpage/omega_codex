import Gln.GaussianModel.QuaternionForms.Completion.Valuation.Orbit
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Completion.Theorems

noncomputable section
namespace QuaternionForms.Global.Orders
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology Translations
open GaussianFoundations (Flow)
variable {L E : Type} [CField L] [VField E] {Z : Flow} {α : Translations L Z} {o : α.Place} {y : Pt (Entire L)}

theorem exists_hom (h : IsCentre o y) : ∃ φ : L →ₒ y.Field, (∀ a : Entire L, φ a = y a) ∧ (∀ a, 0 ≤ v (φ a) ↔ a ∈ o.z.finite) ∧
    ∀ a ∈ o.z.finite, rks 0 (φ a - φ (o.z a)) = 0 := by
  obtain ⟨φ, e⟩ : ∃ φ : L →ₒ y.Field, ∀ a : Entire L, φ a = y a := by
    obtain ⟨z, e⟩ : ∃ z : Special L y.Field, ∀ a : Entire L, z a = y a := ⟨.ofEntire ((𝒪.incl _).comp y.hom), by simp⟩
    have f a : a ∈ z.finite := by obtain ⟨q, u, p⟩ := Special.exists_pol_eq a; rw [← z.pol_eq_zero, p, e, h.unit u, sub_self]
    exact ⟨NHom.toOpHom ⟨.mk' ⟨⟨z, z.map_one⟩, fun a b => z.map_mul (f a) (f b)⟩ fun a b => z.map_add (f a) (f b), z.map_smul⟩, e⟩
  have c (c) (m : c ∈ consts L) : φ c ∈ red.special.finite := Special.Place.mem_red.2 <|
    (𝒪.v_nonneg _).trans_eq (congrArg v (e (.mk c ((entire L).const_mem m)))).symm
  have t : (red.special.comp φ c).tp = o.z.tp := RankType.ext (funext fun a => by simp [e, h.red])
  have fin a : 0 ≤ v (φ a) ↔ a ∈ o.z.finite := by rw [← (Special.type_eq_iff_finite_eq _).1 t, Special.mem_comp, Special.Place.mem_red]
  refine ⟨φ, e, fin, fun a m => ?_⟩
  obtain ⟨j, q⟩ := o.z.exists_map_of_type_eq (fun c => ⟨c, by simp⟩) t
  have (a : L) (m : a ∈ o.z.finite) : red (.mk _ ((fin a).2 m)) = j (o.z a) := (red.special_coe _).symm.trans (by simpa using congr($q a).symm)
  exact red_eq_red.1 ((this a m).trans (.symm ((this (o.z a) (by simp)).trans (by simp))))

theorem exists_scaling (i : L →ₒ E) (onto : Surjective i) (const : ∀ a, i a ∈ consts E ↔ a ∈ consts L) {ψ : o.D → E →ₒ E}
    (h : ∀ σ a, ψ σ (i a) = i (α σ a)) (sc : ∀ σ, Scales (expo σ) (ψ σ)) : ∃ S : Scaling (Completed E) o.D, ∀ σ, S σ = Completed.extend (sc σ) := by
  have ext {χ ξ : Completed E →ₒ Completed E} {c d} (p : Scales c χ) (q : Scales d ξ) (e : ∀ a, χ (Completed.of E (i a)) = ξ (Completed.of E (i a))) :=
    DFunLike.congr_fun ((Completed.dense E).ext p q (onto.forall.2 e))
  have se σ := Completed.scales_extend (sc σ)
  refine ⟨⟨fun σ => Completed.extend (sc σ), ext (se 1) .id (by simp [h]), fun σ τ => ext (se _) ((se τ).comp (se σ)) (by simp [h, mul_apply]),
    fun σ c m => ?_, fun σ => (se σ).v_map, fun x σ => ?_, fun σ f => ?_⟩, fun _ => rfl⟩
  · obtain ⟨a, n, rfl⟩ := onto.exists.1 (Completed.mem_consts.1 m)
    simp [h, α.const σ ((const a).1 n)]
  · refine (Completed.dense E).tendstoM se (half_pos (expPosition_pos σ)) ((continuous_expMap₂.tendsto σ).eventually_const_le (by simp)) (se σ)
      (onto.forall.2 fun a s => squeeze_zero (by simp) (fun τ => (rks_le_rank ..).trans_eq ?_)
        (tendsto_iff_norm_sub_tendsto_zero.1 (((α.continuous a).comp continuous_subtype_val).tendsto σ))) x
    simp [-map_sub, h, ← map_sub]
  · exact Subtype.ext (α.faithful _ fun a => ((Completed.of E).toOpHom.comp i).injective (by simpa [h] using f (Completed.of E (i a))))

theorem exists_completed (i : L →ₒ E) (onto : Surjective i) (const : ∀ a, i a ∈ consts E ↔ a ∈ consts L) (fin : ∀ a, 0 ≤ v (i a) ↔ a ∈ o.z.finite)
    (val : ∀ a ∈ o.z.finite, rks 0 (i a - i (o.z a)) = 0) {ψ : o.D → E →ₒ E} (h : ∀ σ a, ψ σ (i a) = i (α σ a)) (sc : ∀ σ, Scales (expo σ) (ψ σ)) :
    ∃ A : o.Germ, ∀ a, len (A.ι a) = len (i a) := by
  obtain ⟨S, e⟩ := exists_scaling i onto const h sc
  obtain ⟨ι, k⟩ : ∃ ι : L →ₒ Completed E, ∀ a, ι a = Completed.of E (i a) := ⟨(Completed.of E).toOpHom.comp i, fun _ => rfl⟩
  exact ⟨⟨Completed E, ι, fun x s => by simpa [k, onto.exists] using Completed.dense E x s, by simp [Completed.mem_consts, onto.exists, const, k],
    by simp [k, fin], fun m => by rw [k, k, ← map_sub, ValuedFieldHom.rks_map, val _ m], S, by simp [e, k, h]⟩, by simp [k]⟩

variable (scale : ∀ θ ∈ o.D, tr α θ y = y.scale (expo θ))
include scale

theorem exists_small {φ : L →ₒ y.Field} (e : ∀ a : Entire L, φ a = y a) (fin : ∀ a, 0 ≤ v (φ a) ↔ a ∈ o.z.finite)
    (val : ∀ a ∈ o.z.finite, rks 0 (φ a - φ (o.z a)) = 0) (ε : ℝ) (p : 0 < ε) : ∃ a s s', 0 < s ∧ s' < ε ∧ Within s s' (φ a) := by
  obtain ⟨a, n⟩ : ∃ a, rks 0 (φ a) < ‖a‖ ∨ v (φ a) < 0 := by
    by_contra! n
    obtain ⟨θ, -, p⟩ := Cocompact.exists_pos (D := o.D)
    have (a : L) : a = o.z a := by simpa [val a ((fin a).1 (n a).2), sub_eq_zero] using (n (a - o.z a)).1
    simp [α.faithful θ fun a => by rw [this a, α.apply_const]] at p
  obtain ⟨b, s, s', q, w⟩ := ValuedSub.exists_within φ (fun _ m => (fin _).2 (o.z.finite.const_mem m)) n
  obtain ⟨d, md, u, m⟩ := o.z.exists_fraction ((fin b).1 (le_v_of_le w.le q.le))
  obtain ⟨f, u, g⟩ := o.z.isUnit_iff.1 u
  replace w : Within s s' (y (.mk _ m)) := by
    simpa [← e] using w.mul (within_of_mul_eq_one (s := 0) (s' := 0) (by rw [← map_mul, Ring.mul_inverse_cancel d u, map_one]) ((fin _).2 f)
      (by simpa [fin]))
  obtain ⟨θ, l⟩ := exists_lt_pos (D := o.D) (s' / ε)
  have x := expPosition_pos θ.1
  refine ⟨α.ent θ.1⁻¹ (.mk _ m), s / expo θ.1, s' / expo θ.1, by positivity, (div_lt_comm₀ p x).1 (l.trans ?_), ?_⟩
  · exact (lt_add_one _).trans_le (Real.add_one_le_exp _)
  · rw [e, ← Pt.within_comap, ← tr, scale _ (inv_mem θ.2), Pt.within_scale (expPosition_pos _)]; simpa

theorem IsCentre.exists_germ (h : IsCentre o y) : ∃ A : o.Germ, A.y.hom.pt = y := by
  obtain ⟨φ, e, fin, val⟩ := exists_hom h
  have const (c) (m : c ∈ consts L) := (fin _).2 (o.z.finite.const_mem m)
  have small := exists_small scale e fin val
  have k := ValuedSub.isValuation φ const small
  let j : k.Field →ᵥ y.Field := ⟨φ.comp k.ofField, fun _ => rfl⟩
  have hj a : j (k.toField a) = φ a := rfl
  let ψ (σ : o.D) := k.toField.comp ((α σ).comp k.ofField)
  have hψ σ a : ψ σ (k.toField a) = k.toField (α σ a) := rfl
  have onto : Surjective k.toField := surjective_id
  have sc (σ : o.D) : Scales (expo σ) (ψ σ) := by
    obtain ⟨t, p, q⟩ := SubAux.exists_mul (ψ σ) (onto.forall.2 fun a => ⟨k.toField (α σ.1⁻¹ a), by simp [hψ]⟩)
      (onto.forall.2 fun c m => by rw [hψ, α.const σ (c := c) m]; exact const c m) <| onto.forall.2 fun a p => (fin _).2 <| by
        have : o.z.comp (α σ) (o.const_mem σ) = o.z := Special.ext (by simpa using o.mem_D.1 σ.2)
        have m := (fin a).1 p.le
        rwa [← this, Special.mem_comp] at m
    suffices t = expo σ from this ▸ ⟨p, q⟩
    obtain ⟨b, s, s', r, -, w⟩ := small 1 one_pos
    have i := le_v_of_le w.le r.le
    obtain ⟨d, md, u, m⟩ := o.z.exists_fraction ((fin b).1 i)
    have l : y.len (.mk _ m) = len (φ b) := by
      lift d to Entire L using md
      rw [← Pt.len_hom, ← e, CSubring.Ty.coe_mk, map_mul, e, len_mul i (by simp), len_eq_zero_iff.2 ((h.red d).trans (isUnit_iff_rank.1 u)), add_zero]
    have := Scales.len_map ⟨p, q⟩ (k.toField (.mk _ m : Entire L))
    rwa [hψ, ← j.len_map, ← j.len_map, hj, hj, ← α.coe_ent, e, e, Pt.len_hom, Pt.len_hom, ← Pt.len_comap, ← tr, scale _ σ.2, Pt.len_scale (expPosition_pos _), l,
      ENNReal.mul_left_inj ((ENNReal.ofReal_pos.2 r).trans_le (le_len w.le)).ne' w.hasMean.len, ENNReal.ofReal_eq_ofReal_iff (by simp) p.le, eq_comm] at this
  obtain ⟨A, l⟩ := exists_completed k.toField onto (fun _ => .rfl) fin (fun a m => j.rks_map.symm.trans (by simpa [hj] using val a m)) hψ sc
  exact ⟨A, ext_len fun a => by rw [NHom.len_pt, A.coe_y, l, ← j.len_map, hj, e, Pt.len_hom]⟩

omit scale

theorem isValuation (A : o.Germ) : IsValuation fun a => v (A.ι a) := by
  refine ValuedSub.isValuation _ (fun _ m => A.finite.2 (o.z.finite.const_mem m)) fun ε p => ?_
  obtain ⟨x, w⟩ := exists_within A.F (by linarith : ε / 3 < ε / 2)
  obtain ⟨a, l⟩ := A.dense x ε
  exact ⟨a, ε / 3, ε / 2, by simpa, by simpa, by
    rw [← add_sub_cancel x (A.ι a)]; exact w.add ((EReal.coe_lt_coe_iff.2 (half_lt_self p)).trans_le (v_sub_comm x _ ▸ l))⟩

theorem _root_.QuaternionForms.Translations.Place.Germ.proportional (A B : o.Germ) : ∃ c > (0 : ℝ), ∀ a, v (B.ι a) = c * v (A.ι a) :=
  (isValuation A).exists_mul (isValuation B) fun _ p => B.finite.2 (A.finite.1 p.le)

theorem exists_pt_eq (A B : o.Germ) : ∃ c > 0, B.y.hom.pt = A.y.hom.pt.scale c := by
  obtain ⟨c, p, e⟩ := A.proportional B
  have k := isValuation A
  refine ⟨c, p, ext_len fun a => ?_⟩
  rw [Pt.len_scale p, NHom.len_pt, NHom.len_pt]
  exact (Scales.len_map (φ := B.ι.comp k.ofField) ⟨p, e⟩ (k.toField a)).trans
    (congrArg _ (ValuedFieldHom.len_map (a := k.toField a) ⟨A.ι.comp k.ofField, fun _ => rfl⟩).symm)

theorem len_of (Γ : Ideals α) (A : o.Germ) (P) : Len ⊤ (Γ.of P A.y A.origin) = green Γ o P A.y.hom.pt := by
  rw [Ideals.of, show A.y.pair A.origin = A.y.hom.comp (atPlace o) from Two.hom_ext (by simp) (by simp), Len_top]
  refine le_antisymm (le_iInf₂ fun f m => iInf₂_le_of_le _ (RIdeal.mem_push _ m) (by simp)) (le_iInf₂ fun a m => ?_)
  suffices ∃ f ∈ Γ.I P, A.y (atPlace o f) ∣ a from let ⟨f, m, d⟩ := this; iInf₂_le_of_le f m (by simpa using (𝒪.coe_divides.2 d).len_le)
  refine Submodule.span_induction (forall_mem_image.2 fun f m => ⟨f, m, dvd_rfl⟩) ⟨0, by simp⟩ (fun _ _ _ _ ⟨f, m, p⟩ ⟨g, n, q⟩ => ?_)
    (fun _ _ _ ⟨f, m, d⟩ => ⟨f, m, d.mul_right _⟩) m
  obtain ⟨d, m, l, r⟩ := exists_dvd o m n
  exact ⟨d, m, dvd_add ((map_dvd A.y.hom l).trans p) ((map_dvd A.y.hom r).trans q)⟩

end QuaternionForms.Global.Orders
