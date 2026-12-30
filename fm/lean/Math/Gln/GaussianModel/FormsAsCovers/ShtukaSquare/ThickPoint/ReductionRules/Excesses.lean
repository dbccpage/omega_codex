import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.ReductionRules.PrimitiveRows
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.ReductionRules.ApproximateVanishing

noncomputable section

namespace FormsAsCovers.Blur.Thick.Rules
open Grand GaussianFoundations.Galois GaussianFoundations.Laurent MulOpposite Matrix
open GaussianFoundations hiding red
open QuaternionForms hiding red ulim
open FormsAsCovers.Blur.Contact (red lat mem_lat excess_reduction_eq_len)
open Submodule (span subset_span span_le)

variable {E ι κ : Type} [VField E] [Fintype ι] [Finite κ] {θ : Far.Pos} {ε : ℝ} {B : (lin E).Sub Unit} {A X X' D : (lin E).Sub ι} {r u : ι → E} {w p : E}

abbrev halve (θ : Far.Pos) : Far.Pos := ⟨_, half_pos θ.2⟩

theorem exists_idem (B : (lin E).Sub Unit) : ∃ s : 𝒪 E, (s * s : E) = s ∧ ‖(s : E)‖ = exc ⊤ B ∧ ∀ x : E, ran x ≤ B ↔ s * x = 0 := by
  obtain ⟨b, rfl⟩ := ran_surjective B
  obtain ⟨e, int, i, h, d, n⟩ := exists_idem_image b
  refine ⟨1 - .mk e int, by simp [sub_mul, mul_sub, i], by simp [rank_one_sub i, exc, n], fun x => ?_⟩
  rw [le_antisymm (ran_le_ran.2 ⟨_, h.symm⟩) (ran_le_ran.2 d), ran_le_idem i, eq_comm]; simp [sub_mul, sub_eq_zero]

theorem coe_dot (r x : ι → 𝒪 E) : ((r ⬝ᵥ x : 𝒪 E) : E) = (r · : ι → E) ⬝ᵥ (x ·) := map_sum (𝒪.incl E) ..

theorem mem_pow_iff {x : ι → E} : x ∈ B.pow ι ↔ ∀ i, ran (x i) ≤ B := Lin.Sub.mem_pow.trans (forall_congr' fun _ => ran_le.symm)

theorem excess_reduction_le_add (h : lat X ≤ lat X' ⊔ (mulϖ θ ⊤ ⊔ lat D)) (Y) : exc (red θ X) (red θ Y) ≤ exc (red θ X') (red θ Y) + exc D Y := by
  have z (X : (lin E).Sub ι) := mul_nonneg θ.2.le (exc_nonneg (red θ X) (red θ Y))
  grw [← (red θ).excess_spec_le D Y]
  rw [← mul_le_mul_iff_right₀ θ.2, mul_add, ← ENNReal.ofReal_le_ofReal_iff (add_nonneg (z _) (z _)), ENNReal.ofReal_add (z _) (z _), excess_reduction_eq_len, excess_reduction_eq_len, excess_reduction_eq_len]
  exact (Len.mono_left h).trans ((Len.sup_le_add ..).trans (add_le_add le_rfl ((Len.sup_le_add ..).trans (by rw [Len.eq_zero le_sup_left, zero_add]))))

theorem rk_line_le (u : ι → E) (w : E) : rk (Converse.line fun i => u i * w) ≤ ‖w‖ := by
  have k := Converse.dim_exact (Converse.fg_mod (ran w)) (Converse.along (R := E) u ∘ₗ LinearMap.proj ())
  have z := Converse.dim_mono (N := Converse.mod (⊥ : (lin E).Sub Unit)) (N' := Converse.mod (ran w) ⊓ (Converse.along (R := E) u ∘ₗ LinearMap.proj ()).ker)
    fun x m => (Lin.Sub.mem_bot.1 m : x = 0) ▸ zero_mem _
  rw [← Converse.rk_eq_dim] at k z
  rw [← rk_ran, ← k, Converse.rk_eq_dim]
  refine le_add_of_nonneg_of_le (by simpa using z) (Converse.dim_mono fun x m => ?_)
  obtain ⟨c, e⟩ := Converse.mem_line.1 m
  exact ⟨fun _ => w * c, mem_ran.2 ⟨c, rfl⟩, funext fun i => (mul_assoc ..).symm.trans (e i)⟩

theorem Primitive.excess_reduction_le_norm (h : Primitive A r u) (a : B ⫫ u) (k : ∀ x ∈ lat X, r ⬝ᵥ (x ·) ∈ low θ B w) : exc (red θ X) (red θ (A ⊔ B.pow ι)) ≤ ‖w‖ := by
  refine (excess_reduction_le_add (X' := ⊥) (D := (Converse.line fun i => u i * w) ⊔ (A ⊔ B.pow ι)) (fun x m => Submodule.mem_sup_right ?_) _).trans ?_
  · obtain ⟨y, b, l, d⟩ := k x m
    replace d (i) := d.trans (v_le_mul_left (h.right i) _)
    let z (i) : 𝒪 E := .mk _ ((EReal.coe_nonneg.2 θ.2.le).trans (d i))
    rw [← add_sub_cancel z x]
    refine Submodule.add_mem_sup (mem_mulϖ_top_pi.2 d) (mem_lat.2 (Lin.Sub.mem_sup.2 ⟨_, Converse.mul_mem Converse.self_mem_line y, _,
      Lin.Sub.mem_sup.2 ⟨_, h.mem (x ·), _, mem_pow_iff.2 fun i => left_mul_le (a.symm.apply i).symm l, rfl⟩, funext fun i => ?_⟩))
    simp only [z, Pi.add_apply, Pi.sub_apply, 𝒪.coe_sub, 𝒪.coe_mk]; noncomm_ring
  rw [(red θ).map_bot, exc, exc, sup_assoc (Converse.line _), sup_idem, bot_sup_eq, sub_self, zero_add, ← exc, excess_eq_rank_sub_rank_inf]
  exact (sub_le_self _ (rk_nonneg _)).trans (rk_line_le ..)

theorem excess_top_reduction_sup (P B : (lin E).Sub Unit) : exc ⊤ (red θ P ⊔ red θ B) = exc ⊤ B - exc (red θ P) (red θ B) := by simp [exc]

theorem Onto.excess_top_le_of_onto (i : 0 ≤ v p) : Onto θ B ε {p} → exc ⊤ (red θ (ran p) ⊔ red θ B) ≤ ε * exc ⊤ B := by
  rintro ⟨_, m, w, n, h⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
  obtain ⟨y, b, l, d⟩ := h rfl
  have := excess_reduction_le_add (θ := θ) (X := ⊤) (X' := ran p) (D := ran w ⊔ B) (fun x _ => by
    let z : 𝒪 E := .mk _ ((EReal.coe_nonneg.2 θ.2.le).trans d)
    let o : 𝒪 E := .mk p i * c.unop
    rw [show x = (fun _ => o * x ()) + ((fun _ => z * x ()) + fun _ => (1 - o - z) * x ()) from funext fun _ => by simp only [Pi.add_apply]; noncomm_ring]
    refine Submodule.add_mem_sup (mem_lat.2 (mem_ran.2 ⟨_, mul_assoc p _ _⟩)) (Submodule.add_mem_sup (mem_mulϖ_top_pi.2 fun _ => d.trans (v_le_mul_right (x ()).2 _))
      (mem_lat.2 (ran_le.1 ((ran_mul_le ..).trans ?_))))
    exact (congrArg ran (sub_sub_cancel (1 - c • p) _)).trans_le (ran_add_le (l.trans le_sup_right) ((ran_mul_le ..).trans le_sup_left))) B
  have e : exc (ran w ⊔ B) B = exc (ran w) B := by simp [exc]
  rw [e, excess_eq_rank_sub_rank_inf (ran w), rk_ran, show exc (red θ ⊤) (red θ B) = exc ⊤ B by simp [exc]] at this
  rw [excess_top_reduction_sup]; linarith [rk_nonneg (ran w ⊓ B)]

theorem faint_range_dotProduct_of_excess_le (h : exc (red θ X) (red θ (A ⊔ B.pow ι)) ≤ ε * exc ⊤ B) (int : ∀ i, 0 ≤ v (r i)) (a : B ⫫ r) (l : A ≤ kerRow r) {x : κ → ι → E}
    (ix : ∀ j i, 0 ≤ v (x j i)) (m : ∀ j, x j ∈ X) : Faint (halve θ) B (2 * ε) (.range (r ⬝ᵥ x ·)) := by
  obtain ⟨s, i, -, ker⟩ := exists_idem B
  obtain ⟨q, val⟩ : ∃ q : (ι → 𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] 𝒪 E, ∀ x, (q x : E) = s * r ⬝ᵥ (x ·) := ⟨dot fun i => s * .mk _ (int i), fun x => (coe_dot ..).trans (mul_dot ..)⟩
  obtain ⟨z, e⟩ := QuaternionForms.exists_eq_img (I := (span _ (.range fun j => q fun i => .mk _ (ix j i)) : RIdeal (𝒪 E))) (Submodule.fg_span (Set.finite_range _))
  have le : Len (img z) (mulϖ θ ⊤) ≤ .ofReal (θ * exc (red θ X) (red θ (A ⊔ B.pow ι))) := by
    refine (Len.mono_left (X' := (lat X).map q) (e ▸ span_le.2 (Set.range_subset_iff.2 fun j => ⟨fun i => .mk _ (ix j i), mem_lat.2 (m j), rfl⟩))).trans ?_
    rw [excess_reduction_eq_len, Len.map_left]
    refine Len.anti_right (sup_le (fun y k => ?_) fun y k => ?_)
    · obtain ⟨c, d, -, y, -, rfl⟩ := mem_mulϖ.1 k
      rw [Submodule.mem_comap, map_smul]; exact smul_mem_mulϖ d trivial
    obtain ⟨(b : ι → E), mb, (c : ι → E), mc, e⟩ := Lin.Sub.mem_sup.1 (mem_lat.1 k)
    have : s * r ⬝ᵥ c = 0 := (Finset.mul_sum ..).trans (Finset.sum_eq_zero fun i _ => (ker _).1 (left_mul_le (a.symm.apply i).symm (mem_pow_iff.1 mc i)))
    rw [Submodule.mem_comap, mem_mulϖ_top, val, ← e, dotProduct_add, mem_kerRow.1 (l mb), zero_add, this]; simp
  rw [Len_img_mulϖ, poleAt_eq_sub_lenTo (𝒪.v_nonneg _), ENNReal.ofReal_le_ofReal_iff (mul_nonneg θ.2.le (exc_nonneg ..))] at le
  have p := (half_pos θ.2).le
  obtain ⟨c, split⟩ := exists_splits (θ.1 / 2) (z : E)
  refine ⟨z * c, ?_, Set.range_subset_iff.2 fun j => ?_⟩
  · rw [split.rank_left, ← mul_le_mul_iff_right₀ θ.2]
    linarith [QuaternionForms.lenTo_sub_le p (half_le_self θ.2.le) (z : E), QuaternionForms.lenTo_le p (z : E), mul_le_mul_of_nonneg_left h θ.2.le]
  obtain ⟨o, k⟩ := mem_img.1 (e.le (subset_span ⟨j, rfl⟩))
  replace k : s * r ⬝ᵥ x j = z * o := (val _).symm.trans (congrArg 𝒪.val k)
  exact ⟨z * o, r ⬝ᵥ x j - s * r ⬝ᵥ x j, (ker _).2 (by rw [mul_sub, ← mul_assoc, i, sub_self]),
    (split.rest.trans (v_le_mul_right o.v_nonneg _)).trans_eq (congrArg _ (by rw [k]; noncomm_ring))⟩

theorem onto_singleton_of_excess_le (h : ∀ θ, exc ⊤ (red θ (ran p) ⊔ red θ B) ≤ ε * exc ⊤ B) (int : 0 ≤ v p) (idem : p * p = p) : Onto θ B ε {p} := by
  obtain ⟨s, i, n, ker⟩ := exists_idem B
  have big (θ : Far.Pos) : (1 - ε) * exc ⊤ B ≤ rks θ (s * p) := by
    have le : .ofReal (θ * exc (red θ (ran p)) (red θ B)) ≤ Len (img (s * .mk p int)) (mulϖ θ ⊤) := by
      refine le_trans ?_ (Len.mono_left (X := (lat (ran p)).map (s • LinearMap.proj ())) ?_)
      · rw [excess_reduction_eq_len, Len.map_left]
        refine Len.anti_right fun x k => ?_
        rw [← add_sub_cancel (fun _ => s * x ()) x]
        exact Submodule.add_mem_sup (mem_mulϖ_top_pi.2 fun _ => mem_mulϖ_top.1 k) (mem_lat.2 (ran_le.1 ((ker (x () - s * x ())).2 (by rw [mul_sub, ← mul_assoc, i, sub_self]))))
      rintro _ ⟨x, m, rfl⟩
      exact mem_img.2 ⟨x (), 𝒪.ext (by simp [mul_assoc, (ran_le_idem (a := (x () : E)) idem).1 (ran_le.2 ((mem_lat (x := x)).1 m))])⟩
    rw [Len_img_mulϖ, poleAt_eq_sub_lenTo (𝒪.v_nonneg _), ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (QuaternionForms.lenTo_le θ.2.le _)), 𝒪.coe_mul, 𝒪.coe_mk] at le
    have k := (abs_le.1 (abs_lenTo_sub_le θ.2.le (s * p) 0)).1
    rw [sub_zero, show QuaternionForms.lenTo θ (0 : E) = θ by simp [QuaternionForms.lenTo, θ.2.le]] at k
    rw [← mul_le_mul_iff_right₀ θ.2]; linarith [mul_le_mul_of_nonneg_left (excess_top_reduction_sup (θ := θ) (ran p) B ▸ h θ) θ.2.le]
  replace big := ge_of_tendsto ((tendsto_rks_right 0 (s * p)).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)) (eventually_nhdsWithin_of_forall fun t z => big ⟨t, z⟩)
  obtain ⟨c, split⟩ := exists_splits 0 (s * p)
  have ic : 0 ≤ v (c * s) := (integers E).mul_mem (by simpa using split.inv) s.2
  obtain ⟨e, eq⟩ : ∃ e, e = s * p * c := ⟨_, rfl⟩
  have ee : e * e = e := eq ▸ split.idem_left
  have se : s * e = e := by simp only [eq, ← mul_assoc, i]
  refine ⟨_, Submodule.smul_mem _ (op (𝒪.mk _ ic)) (subset_span rfl), s - e * s, ?_, Set.singleton_subset_iff.2
    ⟨1, (1 - s) * (1 - p * (c * s)), (ker _).2 (by rw [← mul_assoc, mul_sub (s : E), i]; simp), le_of_le_of_eq le_top ((congrArg v ?_).trans v_zero).symm⟩⟩
  · have a : e * s * (e * s) = e * s := by rw [← mul_assoc, mul_assoc e, se, ee]
    have b : e * s * s = e * s := by rw [mul_assoc, i]
    have c : s * (e * s) = e * s := by rw [← mul_assoc, se]
    have := rank_add (f := s - e * s) a (by simp [mul_sub, sub_mul, a, b, c, i]) (by simp [mul_sub, a, b]) (by simp [sub_mul, a, c])
    have l := rank_mul_le_left (e * s) e
    rw [mul_assoc, se, ee] at l
    rw [← split.rank_left, ← eq] at big
    rw [add_sub_cancel] at this; linarith
  change 1 - p * (c * s) - _ = 0
  rw [eq]; noncomm_ring

end FormsAsCovers.Blur.Thick.Rules
