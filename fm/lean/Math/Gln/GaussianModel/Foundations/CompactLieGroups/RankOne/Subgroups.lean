import Gln.GaussianModel.Foundations.CompactLieGroups.RankOne.Rotation

namespace GaussianFoundations.Lie
open Quaternion Set Topology Function Real

def cosines : Set ℝ := range fun r : ℚ => cos (r * (2 * π))

theorem cosines_subsingleton {s : Set ℝ} (c : IsPreconnected s) (h : s ⊆ cosines) : s.Subsingleton := (countable_range _).isTotallyDisconnected s h c

theorem circle_mem {B : Subgroup Circle} (c : IsClosed (B : Set Circle)) {z} (m : z ∈ B) (h : z.1.re ∉ cosines) (w) : w ∈ B := by
  have d := (dense_addSubgroupClosure_pair_iff (a := z.1.arg) (b := 2 * π)).2 fun ⟨r, e⟩ =>
    h ⟨r, by simp [e, Complex.cos_arg z.coe_ne_zero]⟩
  have l : AddSubgroup.closure {z.1.arg, 2 * π} ≤ B.toAddSubgroup.comap Circle.expHom :=
    (AddSubgroup.closure_le _).2 (pair_subset (show Circle.exp _ ∈ B by rwa [Circle.exp_arg]) (show Circle.exp _ ∈ B by simp))
  exact Circle.exp_arg w ▸ closure_minimal l (c.preimage Circle.exp.continuous) (d w.1.arg)

theorem char_surjective {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [ConnectedSpace G] (χ : G →* Circle) (c : Continuous χ)
    {a} (n : χ a ≠ 1) : Surjective χ := fun w => by_contra fun h => n <| by
  have e : (χ a).1.re = 1 := cosines_subsingleton (isPreconnected_range (Complex.continuous_re.comp c.subtype_val))
    (range_subset_iff.2 fun g => by_contra fun k => h (circle_mem (B := χ.range) (isCompact_range c).isClosed ⟨g, rfl⟩ k w)) ⟨a, rfl⟩ ⟨1, by simp⟩
  exact Circle.ext (Complex.ext e (Complex.abs_re_eq_norm.1 (by simp [e])))

theorem S3.eq_top_or_commute {K : Subgroup S3} (cl : IsClosed (K : Set S3)) (c : IsPreconnected (rot '' K)) :
    K = ⊤ ∨ ∀ a ∈ K, ∀ b ∈ K, Commute a b := by
  have even (f : S3 → S3) (k : Continuous f) (e : ∀ q, f (-q) = f q) : IsPreconnected ((fun q => (f q).1.re) '' K) := by
    obtain ⟨F, k, e⟩ := descend continuous_rot rot_surjective (re_cont k) fun x y h => by obtain rfl | rfl := rot_eq.1 h <;> simp [e]
    simpa only [image_image, e] using c.image F k.continuousOn
  by_cases! h : ∀ q ∈ K, (q * q).1.re ∈ cosines
  · refine .inr fun a m b _ => ?_
    obtain rfl | rfl := sq_eq_one <| re_eq_one.1 <| cosines_subsingleton (even (fun q => q * q) (continuous_id.mul continuous_id) (by simp))
      (image_subset_iff.2 h) ⟨a, m, rfl⟩ ⟨1, K.one_mem, by simp⟩ <;> simp [commute_iff_eq]
  obtain ⟨q, m, h⟩ := h
  obtain ⟨u, hu, k, -⟩ := exists_axis (.refl (q * q))
  obtain ⟨f, cf, re, all⟩ := exists_circle hu
  obtain ⟨z, e⟩ := all _ k
  have torus (a) (k : a * u * a⁻¹ = u) : a ∈ K := by
    obtain ⟨w, rfl⟩ := all a (mul_inv_eq_iff_eq_mul.1 k).symm
    exact circle_mem (B := K.comap f) (cl.preimage cf) (z := z) (show f z ∈ K from e ▸ mul_mem m m) (by rwa [← re, e]) w
  by_cases! h : ∀ a ∈ K, Commute u a
  · refine .inr fun a ha b hb => ?_
    obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (all a (h a ha)) (all b (h b hb))
    exact (Commute.all x y).map f
  obtain ⟨b, mb, n⟩ := h
  have k := comm_cont u
  have l : (b * u * b⁻¹ * u⁻¹).1.re < 1 := (re_le _).lt_of_ne fun e => n (commutatorElement_eq_one_iff_commute.1 (re_eq_one.1 e)).symm
  have one : (1 * u * 1⁻¹ * u⁻¹).1.re = 1 := re_eq_one.2 (by simp)
  refine .inl (eq_top_of_nhds ?_)
  filter_upwards [((re_cont k).tendsto' 1 1 one).eventually_const_lt l] with q l
  obtain ⟨a, ma, e⟩ := (even _ k (by simp)).Icc_subset ⟨b, mb, rfl⟩ ⟨1, K.one_mem, one⟩ ⟨l.le, re_le _⟩
  have hv : u⁻¹.1.re = 0 := by simpa [inv_eq]
  obtain ⟨g, e, d⟩ := conj_pair ((re_conj a u).trans hu) hv ((re_conj q u).trans hu) hv e
  have := torus (q⁻¹ * (g * a)) (by simpa [mul_assoc] using congr(q⁻¹ * $e * q))
  exact inv_mem_iff.1 ((K.mul_mem_cancel_right (mul_mem (torus g (by simpa [mul_assoc] using congr($d⁻¹))) ma)).1 this)

theorem SpecialOrthogonalThree.eq_top_or_commute {K : Subgroup SpecialOrthogonalThree} (cl : IsClosed (K : Set SpecialOrthogonalThree)) (c : IsPreconnected (K : Set SpecialOrthogonalThree)) :
    K = ⊤ ∨ ∀ a ∈ K, ∀ b ∈ K, Commute a b :=
  (S3.eq_top_or_commute (K := K.comap rot) (cl.preimage continuous_rot) (by simpa [rot_surjective])).imp
    (fun e => Subgroup.comap_injective rot_surjective e)
    fun h => rot_surjective.forall.2 fun a m => rot_surjective.forall.2 fun b n => (h a m b n).map rot

theorem S3.bijective (f : S3 →* S3) (c : Continuous f) (n : f ≠ 1) : Bijective f := by
  have ker {a b} (h : f a = f b) : a = b ∨ a = -b := by
    simpa [div_eq_iff_eq_mul] using normal (a := a / b) f.ker (fun e => n (MonoidHom.ext fun _ => e.ge trivial)) (by simp [h])
  have i : Injective f := (injective_iff_map_eq_one f).2 fun a h => (ker (h.trans f.map_one.symm)).resolve_right fun e => by
    have : f I * f I = 1 := by rw [← map_mul, ← h, e]; congr; simp [ext_iff]
    have k (b) := @ker (I * b) (b * I) (by obtain e | e := sq_eq_one this <;> simp [e])
    have := k ⟨⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩, mem.2 (by norm_num)⟩
    norm_num [ext_iff] at this
  refine ⟨i, f.range_eq_top.1 <| (eq_top_or_commute (isCompact_range c).isClosed
    ((isPreconnected_range c).image _ continuous_rot.continuousOn)).resolve_right fun h => ?_⟩
  have := ((h _ ⟨I, rfl⟩ _ ⟨J, rfl⟩).of_map i).eq
  norm_num [ext_iff] at this

end GaussianFoundations.Lie
