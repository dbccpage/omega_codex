import Gln.GaussianModel.SteinbergForms.Theta.Faithful.RatioAdele

noncomputable section
namespace SteinbergForms.CM.Faithful
open NumberField GaussianFoundations GaussianFoundations.Ideles Abelian Filter Topology
open scoped Classical

variable [Datum] {q : ℕ}

theorem integer_mem (e : 𝓞 F) : algebraMap F _ e ∈ integral F := fun v => ev_algebraMap (K := F) .. ▸ isIntegral_iff.1 e.2 v

def Little (r : ℕ) (e : 𝓞 F) : Prop := ∀ k, |(RingOfIntegers.basis F).repr e k| ≤ r

theorem Little.eq_zero {r d b : ℕ} {e} (h : Little r e) (z : d ≠ 0) (l : d * r < b) {x} (m : x ∈ integral F) (eq : d * algebraMap F (Adele F) e = b * x) : e = 0 := by
  have b0 : (b : F) ≠ 0 := mod_cast l.ne_bot
  have : x = algebraMap F _ (d * e / b) := by
    rw [div_eq_inv_mul, map_mul, map_mul, map_natCast, eq, ← mul_assoc, ← map_natCast (algebraMap F (Adele F)) b, ← map_mul]; simp [b0]
  obtain ⟨c, eq⟩ : ∃ c : 𝓞 F, (c : F) = d * e / b := ⟨⟨d * e / b, isIntegral_iff.2 fun v => by simpa only [this, ev_algebraMap] using m v⟩, rfl⟩
  replace eq : d • e = b • c := by ext; simp [eq, mul_div_cancel₀ _ b0]
  refine (RingOfIntegers.basis F).ext_elem fun k => ?_
  have eq := congr((RingOfIntegers.basis F).coord k $eq)
  simp only [map_nsmul] at eq
  simpa [z] using Int.eq_zero_of_abs_lt_dvd ⟨_, eq⟩ (by grw [abs_nsmul, Module.Basis.coord_apply, h k, nsmul_eq_mul]; exact mod_cast l)

theorem exists_little {b : ℕ} (z : b ≠ 0) {x} (m : x ∈ integral F) :
    ∃ e e' : 𝓞 F, Little b.sqrt e ∧ Little b.sqrt e' ∧ (e = 0 → e' ≠ 0) ∧ ∃ y ∈ integral F, x * algebraMap F _ e' - algebraMap F _ e = b * y := by
  have : NeZero b := ⟨z⟩
  obtain ⟨a, h⟩ := exists_add_integral (algebraMap F _ (b : F)⁻¹ * x)
  generalize e : algebraMap F _ (b : F)⁻¹ * x + algebraMap F _ a = y at h
  replace e : algebraMap F _ (-(b * a)) = x - b * y := by rw [← e, mul_add, ← mul_assoc, ← map_natCast (algebraMap F (Adele F)) b, ← map_mul]; simp [z]
  obtain ⟨c, e⟩ : ∃ c : 𝓞 F, algebraMap F (Adele F) c = x - b * y :=
    ⟨⟨-(b * a), isIntegral_iff.2 fun v => by simpa only [← e, ev_algebraMap] using sub_mem m (mul_mem (natCast_mem _ b) h) v⟩, e⟩
  let B := RingOfIntegers.basis F
  let f (u : _ → Fin (b.sqrt + 1)) := B.equivFun.symm fun k => u k
  obtain ⟨u, v, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun (u : _ × _) k => (B.equivFun (c * f u.2 - f u.1) k : ZMod b)) <| by
    simpa [← mul_pow] using Nat.pow_lt_pow_left b.lt_succ_sqrt Fintype.card_ne_zero
  choose t ht using fun k => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun eq k)
  have small u v : Little b.sqrt (f u - f v) := fun k => by
    change |B.equivFun _ k| ≤ _; simp only [f, map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply, abs_le]; omega
  have inj {u v} (h : f u - f v = 0) : u = v := funext fun k => Fin.ext (Int.ofNat_inj.1 (congrFun (B.equivFun.symm.injective (sub_eq_zero.1 h)) k))
  refine ⟨_, _, small v.1 u.1, small v.2 u.2, fun a b => ne (Prod.ext (inj a) (inj b)).symm, ?_⟩
  have eq : c * f v.2 - f v.1 - (c * f u.2 - f u.1) = b • B.equivFun.symm t := B.equivFun.injective (by
    rw [map_nsmul, map_sub, LinearEquiv.apply_symm_apply]; exact funext ht)
  generalize B.equivFun.symm t = t at eq
  refine ⟨_, add_mem (integer_mem t) (mul_mem h (integer_mem (f v.2 - f u.2))), ?_⟩
  have := congr(algebraMap F (Adele F) (algebraMap (𝓞 F) F $eq))
  simp only [map_sub, map_mul, nsmul_eq_mul, map_natCast] at this ⊢
  linear_combination this - (algebraMap F (Adele F) (f v.2) - algebraMap F _ (f u.2)) * e

theorem exists_normSq_le : ∃ C ≥ 0, ∀ {b : ℕ} {e}, Little b.sqrt e → nsq (mats (algebraMap F D e)) ≤ C * b := by
  let B := RingOfIntegers.basis F
  let φ := (mats (B := D)).comp ((algebraMap F D).comp (algebraMap (𝓞 F) F))
  obtain ⟨C, z, h⟩ := ((isCompact_closedBall 0 1).image (f := fun c : _ → ℝ => nsq (∑ k, c k • φ (B k))) (by unfold nsq; fun_prop)).bddAbove.exists_ge 0
  refine ⟨C, z, fun {b e} l => ?_⟩
  obtain ⟨c, m, eq⟩ := (smul_unitClosedBall_of_nonneg (Real.sqrt_nonneg b)).ge (show (fun k => (B.repr e k : ℝ)) ∈ _ from
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => le_trans (by rw [Real.norm_eq_abs]; exact mod_cast l k) Real.nat_sqrt_le_real_sqrt))
  have : φ e = √b • ∑ k, c k • φ (B k) := by
    simp only [Finset.smul_sum, smul_smul, show ∀ k, √b * c k = B.repr e k from congrFun eq, Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_sum, B.sum_repr]
  change nsq (φ e) ≤ _
  grw [this, normSq_smul₂, Real.sq_sqrt b.cast_nonneg, mul_comm, ← h _ ⟨c, m, rfl⟩]

theorem imitates_central {z : FullAdeleRingˣ} (one : modulus (central z : (Full D)ˣ) = 1) (ne : ∀ f : F, ∃ v : Place F, (q : 𝓞 F) ∈ v.asIdeal ∧ Away.fin v (Finset.notMem_empty v) z.1 ≠ algebraMap F _ f) :
    ∃ C, ∀ᶠ b in atTop, Imitates q C b (central z) := by
  obtain ⟨C, c0, le⟩ := exists_normSq_le
  obtain ⟨j, j0, x⟩ := exists_nat_mul_integral (Away.adele z.1)
  obtain ⟨k, k0, x'⟩ := exists_nat_mul_integral (Away.adele z⁻¹.1)
  have inv : Away.adele z.1 * Away.adele z⁻¹.1 = 1 := by rw [← map_mul, z.mul_inv, Away.adele_one, FullAdeleRing.idem]
  let φ := (algebraMap FullAdeleRing (Full D)).comp (Away.proj ∅ : Adele F →+* FullAdeleRing)
  have pr e : (principal e).1 = φ (algebraMap F _ e) := by simp [val_principal, φ]
  have cen : (central z : (Full D)ˣ).1 = φ (Away.adele z.1) := by simp [φ]
  refine ⟨max (nsq (realMat (φ (j * Away.adele z.1)))) 1 * C, ?_⟩
  filter_upwards [eventually_ge_atTop ((j * k + 2) * (j * k + 2))] with b big
  have big := Nat.le_sqrt.2 big
  have sq := b.sqrt_le
  obtain ⟨e, e', l, l', nz, y, m, eq⟩ := exists_little (b := b) (by rintro rfl; simp at big) x
  have n : e ≠ 0 := fun h => nz h (l'.eq_zero (b := b) (mul_ne_zero j0 k0) (by nlinarith) (mul_mem m x') (by
    rw [← mul_assoc, ← eq, h]; simp only [map_zero, Nat.cast_mul]; linear_combination -(j * k * algebraMap F (Adele F) e') * inv))
  have n' : e' ≠ 0 := fun h => n (l.eq_zero (b := b) one_ne_zero (by nlinarith [Nat.zero_le (j * k)]) (neg_mem m) (by simp [← eq, h]))
  let E : Fˣ := .mk0 e (by simpa)
  let E' : Fˣ := .mk0 (j * e') (by simp [j0, n'])
  have val : (central z * principal E').1 = φ (j * Away.adele z.1 * algebraMap F _ e') := by rw [Units.val_mul, pr, cen, ← map_mul]; congr 1; simp [E']; ring
  have real (e : F) : realMat (φ (algebraMap F _ e)) = mats (algebraMap F D e) := by rw [← realMat_of_eq (S := ∅)]; congr 1; simp [φ]
  have diff : (central z * principal E').1 - (principal E).1 = b * φ y := by rw [val, pr, ← map_sub, ← map_natCast φ b, ← map_mul, ← eq]; rfl
  obtain ⟨v, above, ne⟩ := ne (E / E')
  refine ⟨one, E, E', ⟨pr E ▸ preserves_scalar (integer_mem e), ?_⟩, ⟨val ▸ preserves_scalar (mul_mem x (integer_mem e')), ?_⟩,
    fun u h => by rw [diff, ← mul_assoc, ← nsmul_eq_mul']; exact preserves_scalar m _ h, v, above, IsUnit.exists_left_inv ?_⟩
  · grw [pr, real, ← le_max_right, one_mul]; exact le l
  · have := normSq_nonneg₂ (realMat (φ (j * Away.adele z.1)))
    grw [val, map_mul, map_mul, normSq_mul_le, real, le l', ← le_max_left, mul_assoc]
  rw [map_div₀, Ne, eq_div_iff (by simp), ← sub_eq_zero] at ne
  simpa [pr, φ] using (Ne.isUnit ne).map (algebraMap _ (Alg D (v.adicCompletion F)))

theorem imitates_local (q0 : q ≠ 0) {v : Place F} (above : (q : 𝓞 F) ∈ v.asIdeal) :
    ∀ᶠ b in atTop, ∃ g ∈ {g ∈ NormOneGroup D FullAdeleRing | realMat g.1 = 1 ∧ ∀ w h, w ≠ v → Addr.fin w h g.1 = 1}, Imitates q (nsq 1) b g := by
  obtain ⟨x, y, ne⟩ : ∃ x y : D, x * y ≠ y * x := by
    by_contra! h
    have := Subalgebra.bot_eq_top_iff_finrank_eq_one.1 ((Algebra.IsCentral.center_eq_bot F D).symm.trans (top_unique fun x _ => Subalgebra.mem_center_iff.2 (h · x)))
    simp [Cyclic.finrank_eq, NeZero.ne m] at this
  replace ne (k : ℕ) : (1 + q ^ k • x) * y ≠ y * (1 + q ^ k • x) := by
    rwa [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, add_ne_add_right, (nsmul_right_injective (pow_ne_zero k q0)).ne_iff]
  let X (k : ℕ) : Dˣ := .mk0 (1 + q ^ k • x) fun h => ne k (by rw [h]; simp)
  let Y : Dˣ := .mk0 y fun h => ne 0 (by simp [h])
  let f := (Addr.unitAt (B := D) v (Finset.notMem_empty v)).comp (Alg.unitOf _)
  have l : ‖(q : v.adicCompletion F)‖ < 1 := by simpa using (FinitePlace.norm_lt_one_iff_mem F v q).2 above
  have t : Tendsto (fun k => f (X k)) atTop (𝓝 1) := ((Addr.continuous_unitAt _).tendsto' 1 1 (map_one _)).comp <|
    IsOpenUnits.isOpenEmbedding_unitsVal.tendsto_nhds_iff.2 <| by
      simpa [X, Function.comp_def, Algebra.smul_def] using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one l).smul_const (Alg.of (v.adicCompletion F) x)).const_add 1
  filter_upwards [eventually_gt_atTop 0] with b b0
  obtain ⟨N, z, level⟩ := exists_mul_multiples
  obtain ⟨k, near⟩ := (((Continuous.tendsto' (f := fun g : (Full D)ˣ => Alg.of FullAdeleRing (b : D)⁻¹ * ((g * f Y / (f Y * g)).1 - 1)) (by fun_prop) 1 0 (by simp)).comp t).eventually
    ((Addr.isOpen_multiples (B := D) (S := ∅) z).mem_nhds (zero_mem _))).exists
  have ne : (X k * Y / (Y * X k)).1 - 1 ≠ 0 := by rw [sub_ne_zero, Ne, Units.val_eq_one, div_eq_one, Units.ext_iff]; exact ne k
  simp only [Function.comp, ← map_mul f, ← map_div f] at near
  have sl : f (X k * Y / (Y * X k)) ∈ NormOneGroup D FullAdeleRing := MonoidHom.mem_ker.2 (by simp only [map_div, map_mul]; rw [mul_comm, div_self'])
  generalize X k * Y / (Y * X k) = δ at ne near sl
  have val : (f δ).1 = 1 + Addr.single v (Finset.notMem_empty v) (Alg.of _ (δ.1 - 1)) := by rw [map_sub (Alg.of _), map_one]; rfl
  have real : realMat (f δ).1 = 1 := by rw [val, map_add, realMat_eq_zero.2 (Addr.single_mem_finite ..), add_zero, map_one]
  have agree x (h : b • x ∈ integers) : x * ((f δ).1 - 1) ∈ integers := by
    convert (level _ h _ near).1 using 1
    rw [← mul_assoc, smul_mul_assoc, ← mul_smul_comm, ← map_nsmul]; simp [b0.ne']
  have one : nsq 1 ≤ nsq 1 * b := le_mul_of_one_le_right (normSq_nonneg₂ _) (mod_cast b0)
  refine ⟨_, ⟨sl, real, fun _ _ n => Addr.fin_unitAt_ne _ _ n _⟩, G.modulus ⟨_, sl⟩, 1, 1, ?_⟩
  simp only [map_one, mul_one, Units.val_one, real]
  refine ⟨⟨fun _ => by simp, one⟩, ⟨fun x h => by simpa [mul_sub] using add_mem h (agree x (nsmul_mem h b)), one⟩, agree, v, above, IsUnit.exists_left_inv ?_⟩
  rw [val, add_sub_cancel_left, Addr.fin_single]; exact ne.isUnit.map _

variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] (C : TrueCover O) [C.generic.NeBot] (big : 1 < q) (cop : q.Coprime ℓ)
include big cop

theorem _root_.SteinbergForms.TrueCover.exists_eq_of_fixes {z : FullAdeleRingˣ} (one : modulus (central z : (Full D)ˣ) = 1)
    (fix : ∀ p : NeutralPattern O, (∃ k, q ^ k • p.probe ∈ lattice 1 ∧ ∀ a, q ^ k • p.site a ∈ lattice 1) → C.farValue p (central z, 0) = C.farValue p (1, 0)) :
    ∃ f : F, ∀ v : Place F, (q : 𝓞 F) ∈ v.asIdeal → Away.fin v (Finset.notMem_empty v) z.1 = algebraMap F _ f := by
  by_contra! ne
  obtain ⟨_, h⟩ := imitates_central one ne
  obtain ⟨p, l, _, rfl, n⟩ := exists_moves C big cop (H := {central z}) (h.mono fun _ h => ⟨_, rfl, h⟩)
  exact n (fix p l)

theorem _root_.SteinbergForms.TrueCover.exists_farValue_ne {v : Place F} (above : (q : 𝓞 F) ∈ v.asIdeal) :
    ∃ p : NeutralPattern O, (∃ k, q ^ k • p.probe ∈ lattice 1 ∧ ∀ a, q ^ k • p.site a ∈ lattice 1) ∧
      ∃ g : NormOneGroup D FullAdeleRing, realMat g.1.1 = 1 ∧ (∀ w h, w ≠ v → Addr.fin w h g.1.1 = 1) ∧ C.farValue p (g.1, 0) ≠ C.farValue p (1, 0) :=
  let ⟨p, l, g, m, n⟩ := exists_moves C big cop (imitates_local big.ne_bot above); ⟨p, l, ⟨g, m.1⟩, m.2.1, m.2.2, n⟩

end SteinbergForms.CM.Faithful
