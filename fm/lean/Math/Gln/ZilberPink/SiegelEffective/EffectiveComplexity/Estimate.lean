import Gln.ZilberPink.SiegelEffective.EffectiveComplexity.RationalMatrixSpaces
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.PeriodTheorem
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.Estimate.Projectors
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.Estimate.PairMatrices
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.Estimate.Congruences

set_option autoImplicit false
noncomputable section
namespace MumfordTateComplexity
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]


theorem e1n : E1n := by
  refine fun ι _ _ R₀ hR hκ => ⟨Fintype.card ι ^ 3 + 2, SiegelEffective.step0 hR (by repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num), fun E J W X pol hE hJ r st => ?_⟩
  clear hκ hR
  obtain ⟨P, p1, p2⟩ := proj_ex pol r st
  obtain ⟨f1, f2⟩ := pol.form
  have fix : ∀ x ∈ W, qr P *ᵥ x = x := fun x hx => by
    by_contra h
    exact (pol.pos _ (sub_ne_zero.2 (Ne.symm h))).ne' (p2 _ (st _ (sub_mem hx (p1 x))) x)
  have o : ∀ x y, om E x y = x ⬝ᵥ qr (zq E) *ᵥ y := fun x y => by
    rw [om]
    congr 2
  have sk : (qr (zq E))ᵀ = -qr (zq E) := (congrArg (fun x => qr (zq x)) pol.skew).trans (map_neg (qR.comp intMatrixToRatHom) E)
  have sq : qr (zq E) * qr (zq E) = -1 := by
    rw [← qr_mul, ← intMatrixToRat_mul, hE.1]
    exact (map_neg (qR.comp intMatrixToRatHom) 1).trans (congrArg _ (map_one _))
  have b : ∀ i j, |qr (zq E) i j| ≤ 1 := fun i j => by
    simp only [qr, zq, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 i j
  refine ⟨P, p1, fix, ?_⟩
  change _ ∧ J * qr P = qr P * J ∧ ∀ i j, |qr P i j| ≤ _
  simp only [o] at p2 ⊢
  generalize qr (zq E) = e at *
  generalize qr P = p at *
  have a1 : pᵀ * e = pᵀ * e * p := toBilin'.injective (LinearMap.ext₂ fun x y => by
    have := p2 _ (p1 x) y
    rwa [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_sub, dotProduct_sub, mulVec_mulVec, sub_eq_zero,
      ← toBilin'_apply', ← toBilin'_apply'] at this)
  have a2 : pᵀ * e = e * p := by
    have := congrArg transpose a1
    simp only [transpose_mul, transpose_transpose, sk, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    exact a1.trans this.symm
  have a3 : p * (J * p) = J * p := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, fix _ (st _ (p1 _))]
  have a4 : J * p = p * J := by
    have := congrArg (fun x => e * (xᵀ * e)) a3
    simp only [transpose_mul, mul_assoc, a2] at this
    simp only [← mul_assoc Jᵀ, f1, neg_mul, mul_neg, ← mul_assoc pᵀ, mul_assoc e J, a2] at this
    simp only [← mul_assoc e, sq, neg_mul, one_mul, neg_neg] at this
    exact a3.symm.trans this
  refine ⟨fun x y => by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, a2], a4, fun i j => ?_⟩
  have pp : p * p = p := ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, fix _ (p1 _)]
  rw [f1] at f2
  have a5 : pᵀ * -(e * J) = -(e * J) * p := by rw [mul_neg, ← mul_assoc, a2, mul_assoc, ← a4, neg_mul, mul_assoc]
  have s1 := f2.posSemidef.conjTranspose_mul_mul_same p
  have s2 := f2.posSemidef.conjTranspose_mul_mul_same (1 - p)
  rw [conjTranspose_eq_transpose_of_trivial] at s1 s2
  rw [a5, mul_assoc, pp] at s1
  rw [transpose_sub, transpose_one, sub_mul, a5, one_mul, mul_sub, mul_one, sub_mul, mul_assoc _ p, pp, sub_self,
    sub_zero] at s2
  have := ent_mul_le (ent_mul_le hJ b) (abs_entry_le_of_posSemidef s1 fun l => (sub_nonneg.1 s2.diag_nonneg).trans
    ((neg_le_abs _).trans (ent_mul_le b hJ l l))) i j
  rw [neg_mul, mul_neg, mul_assoc, mul_assoc, ← mul_assoc e, sq, neg_one_mul, mul_neg, neg_neg, ← mul_assoc, pol.sq,
    neg_one_mul, Matrix.neg_apply, abs_neg] at this
  have X0 := (abs_nonneg _).trans (hJ i j)
  refine this.trans (le_of_eq_of_le (b := (Fintype.card ι ^ 3 : ℕ) * X ^ 2) (by push_cast; ring) ?_)
  rw [pow_add]
  exact mul_le_mul (nat_le_pow (by linarith) _) (by gcongr; linarith) (by positivity) (by positivity)

theorem e3n (P : EffectivePeriodTheorem) (d5 : D5) : E3n := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨c, b1, P⟩ := P (ι × ι) _ (hR.E 1) (SiegelEffective.sq1 hR hκ)
  rw [SiegelEffective.E_E] at b1
  refine ⟨(4 * Fintype.card ι ^ 2 + Fintype.card ι + 1 + 1) * c, SiegelEffective.step (k := 3) hR (by have := SiegelEffective.up (k := 3) b1; have := SiegelEffective.up0 3 hκ; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num), ?_⟩
  clear b1 hκ hR
  intro E J θ k _ η X C 𝒪 N' T D hE X0 hJ env N0 hN h1 G
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have η0 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, Nat.cast_one.trans_le (one_le_pow₀ (by linarith)), fun _ _ _ _ _ _ => ⟨0, by simp [Matrix.trace]⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨W, hW, eW⟩ := env.least
    let φ : Matrix ι ι ℤ →+ (ι × ι → ℤ) := AddMonoidHom.mk' (fun a => vc (2 • a)) fun a b => by
      rw [smul_add]
      rfl
    have T' := (d5 ι E J θ).2.2.2.1 T
    have ne : vc (2 • (1 : Matrix ι ι ℤ)) ≠ 0 := fun h => by
      have : 2 • (1 : Matrix ι ι ℤ) i i = 0 := congrFun h (i, i)
      simp at this
    obtain ⟨δ, δ0, hδ, H⟩ := P _ _ _ k _ (𝒪.map φ) (2 * N') (vc (2 • 1)) W T' ((d5 ι E J θ).2.2.2.2.1 k η D) (by omega)
      (fun a => ⟨_, hN (of fun i j => a (i, j)), by rw [mul_smul]; rfl⟩) (by rintro _ ⟨a, -, rfl⟩; exact ⟨vc a, rfl⟩)
      ⟨1, h1, rfl⟩ ne (fun σ hσ N N0 => by
        obtain ⟨u, cu, hu⟩ := G σ hσ N N0
        refine ⟨_, (d5 ι E J θ).2.2.2.2.2 N σ u cu, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, hu a ha, ((bd_vc u (2 • a)).trans (by rw [Matrix.mul_smul]; rfl)).symm⟩) hW
    have du : ∀ w : Matrix ι ι ℚ, (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * zq E * zq a).trace = z) →
        Dual (bd E) (𝒪.map φ) (vc (qr w)) := by
      rintro w h _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h _ (nsmul_mem ha 2)
      exact ⟨z, by rw [show φ a = vc (2 • a) from rfl, intVecCast_vc_eq_vc_cast, om_bd_vc_eq_trace d5, hz, Rat.cast_intCast]⟩
    refine ⟨δ, δ0, hδ.trans ?_, fun w hw w' hw' h h' => ?_⟩
    · have n0 := (T'.pol.pos (zv (vc (2 • (1 : Matrix ι ι ℤ)))) fun h => ne (funext fun p => by
        exact_mod_cast (show ((vc (2 • (1 : Matrix ι ι ℤ)) p : ℤ) : ℝ) = 0 from congrFun h p))).le
      have n1 := normSq_two_smul_one_le d5 hE hJ
      have n2 := nat_le_pow p2 (4 * Fintype.card ι ^ 2 + Fintype.card ι + 1)
      have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      clear P H hδ
      generalize nsq (bd E) (bd J) _ = s at n0 n1 ⊢
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right n2 (by linarith))
      push_cast
      nlinarith [mul_nonneg c0 d0, mul_nonneg c0 X0, mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) d0,
        mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) η0, sq_nonneg (Fintype.card ι : ℝ)]
    · obtain ⟨z, hz⟩ := H _ ((eW _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)) _
        ((eW _).2 (Submodule.subset_span ⟨w', hw', rfl⟩)) (du w h) (du w' h')
      rw [om_bd_vc_eq_trace d5] at hz
      exact ⟨z, by exact_mod_cast hz⟩

theorem e4n (d5 : D5) (r1 : R1) : E4n := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨c, b1, e1⟩ := e1n (ι × ι) _ (hR.E 1) (SiegelEffective.sq1 hR hκ)
  rw [SiegelEffective.E_E] at b1
  refine ⟨c, SiegelEffective.up b1, fun E J X C pol hE X0 hJ env => ?_⟩
  obtain ⟨W, ⟨⟨w1, w2, -⟩, -⟩, eW⟩ := env.least
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := e1 _ _ W X ((d5 ι E J 0).2.1 pol) ((d5 ι E J 0).2.2.1 hE) (fun p q => by
    rw [bd, blockDiagonal_apply]
    split_ifs
    exacts [hJ _ _, abs_zero.trans_le X0]) w1 w2
  obtain ⟨e, Q, e0, hQ⟩ := clear_den P
  have fix : ∀ x ∈ C, ap P x = x := fun x hx => qr_inj (Matrix.ext fun i j =>
    congrFun ((vc_ap P x).trans (p2 _ ((eW _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)))) (i, j))
  have int : ∀ z, (e : ℚ) • ap P (zq z) = zq (ap Q z) := fun z => by rw [intMatrixToRat_ap, ← hQ, ap_smul]
  refine ⟨ap P, e, e0, fun x => ((r1 ι (Subalgebra.toSubmodule C)).2.1 _).1 ((eW _).1 (vc_ap P x ▸ p1 _)), fix,
    fun x y => ?_, fun i j a b => ?_, fun z => ⟨_, int z⟩, fun N u hu => ?_⟩
  · have := p3 (vc (qr x)) (vc (qr y))
    rw [← vc_ap, ← vc_ap, om_bd_vc_eq_trace d5, om_bd_vc_eq_trace d5] at this
    exact_mod_cast this
  · convert p5 (a, b) (i, j)
    simp [ap, vc, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and]
  · have c1 : bd J * qr (zq Q) = qr (zq Q) * bd J := by
      have : qr (zq Q) = (e : ℝ) • qr P := by
        rw [← hQ]
        ext p q
        simp [qr]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, show bd J * qr P = _ from p4]
    have q1 : ap Q 1 = (e : ℤ) • 1 := eq_of_zq_eq (by rw [← int, cast_smul_compat, intMatrixToRat_one, fix 1 C.one_mem, Int.cast_natCast])
    have dv : ∀ i j, (e : ℤ) * N ∣ (ap Q u - (e : ℤ) • u) i j := fun i j => by
      have : ((e : ℤ) • u) i j = ∑ l, (u * bl Q j l) i l := by
        rw [show (e : ℤ) • u = u * ap Q 1 by rw [q1, Matrix.mul_smul, mul_one], mul_apply]
        simp only [ap_eq_sum_bl_mul, Matrix.mul_one]
        simp only [mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Matrix.sub_apply, ap_eq_sum_bl_mul, this, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun l _ => dvd_sub_comm.1 (hu (bl Q j l) (bl_comm_of_bd_comm c1 j l) i l)
    choose m hm using dv
    refine ⟨of m, smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) ?_⟩
    beta_reduce
    rw [int, ← Int.cast_natCast, ← cast_smul_compat]
    congr 1
    ext i j
    have := hm i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢
    linear_combination this

theorem e5n (c0 : C0) (z1 : Z1n) (z2 : Z2n) (lN : SiegelEffective.LemNn) (e2 : E2) (e3 : E3n) (e4 : E4n) : E5n := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨a1, β1, z1⟩ := z1 ι R₀ hR hκ
  obtain ⟨a2, β2, z2⟩ := z2 ι R₀ hR hκ
  obtain ⟨c, β0, lN⟩ := lN ι R₀ hR hκ
  obtain ⟨a3, β3, e3⟩ := e3 ι R₀ hR hκ
  obtain ⟨a4, β4, e4⟩ := e4 ι R₀ hR hκ
  refine ⟨(a3 + a4 + 2) * a2 + (c.factorial + (a3 + (a3 + a4 + 2) * a1)) * c, SiegelEffective.step (k := 4) hR (by have := SiegelEffective.up (k := 4) β0; have := SiegelEffective.up (k := 4) β1; have := SiegelEffective.up (k := 4) β2; have := SiegelEffective.up (k := 4) β4; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num), ?_⟩
  clear β0 β1 β2 β3 β4 hκ hR
  intro E J θ k _ η X 𝔫 q T D hE X0 hJ pf mt dn G
  obtain ⟨C, env⟩ := e2 ι E J T.pol
  obtain ⟨pr, e, e0, m1, m2, m3, m4, m5, m6⟩ := e4 E J X C T.pol hE X0 hJ env
  have q0 := dn.1
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Set (Matrix ι ι ℤ), ∀ u, u ∈ 𝒰 ↔ (IsCoprime u.det q ∧
    NormMod (𝔫 : Set (Matrix ι ι ℚ)) q u) ∧ CommEnd J (e * (e * q)) u := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨δ, δ0, hδ, H⟩ := e3 E J θ k η X C (AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m)) (e * q)
    T D hE X0 hJ env (by positivity) (fun z => AddSubgroup.subset_closure (.inr ⟨z, rfl⟩))
    (AddSubgroup.subset_closure (.inl ((hU 1).2 ⟨⟨by simp [isCoprime_one_left], fun x hx =>
      ⟨x, hx, fun i j => by simp⟩⟩, fun ψ _ i j => by simp⟩))) fun σ hσ N N0 => by
      have p : 0 < e * (e * q) := by positivity
      obtain ⟨u, cu, u1, u2⟩ := G σ hσ (N * (e * (e * q))) (by positivity)
      have d1 : (e * (e * q) : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
      have d2 : (q : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N * e * e, by push_cast; ring⟩
      have u0 := ((c0 ι E θ σ u _ (by positivity)).2 T.pol.uni cu).of_isCoprime_of_dvd_right
        ((d2.pow two_ne_zero).mul_left 2)
      refine ⟨u, (c0 ι E θ σ u N N0).1 _ p cu, fun a ha => ?_⟩
      refine (AddSubgroup.mem_comap (f := AddMonoidHom.mulLeft u)).1 ((AddSubgroup.closure_le _).2 ?_ ha)
      rintro v (hv | ⟨m, rfl⟩)
      · obtain ⟨⟨v0, v1⟩, v2⟩ := (hU v).1 hv
        refine AddSubgroup.subset_closure (.inl ((hU (u * v)).2 ⟨⟨det_mul u v ▸ u0.mul_left v0, fun x hx => ?_⟩,
          fun ψ h => cong_mul (v2 ψ h) fun i j => d1.trans (u1 ψ h i j)⟩))
        obtain ⟨y, hy, h1⟩ := v1 x hx
        obtain ⟨z, hz, h2⟩ := u2 y hy
        exact ⟨z, hz, cong_mul h1 fun i j => d2.trans (h2 i j)⟩
      · exact AddSubgroup.subset_closure (.inr ⟨u * m, (Matrix.mul_smul u _ m).symm⟩)
  clear e3 e4 G
  have K : ∀ (l : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (lᵀ * E * u).trace) →
      ∀ a ∈ AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m),
        ∃ z : ℤ, ((pr ((r : ℚ)⁻¹ • zq l))ᵀ * zq E * zq a).trace = z := fun l r rq hl => dual_closure fun a ha => by
    have r0 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos rq q0).ne'
    have rq' : (r : ℤ) ∣ q := by exact_mod_cast rq
    obtain ⟨b, hb, z, hz⟩ : ∃ b, pr (zq a) = zq b ∧ (r : ℤ) ∣ (lᵀ * E * b).trace := by
      obtain ha | ⟨m, rfl⟩ := ha
      · obtain ⟨m, hm⟩ := m6 _ a ((hU a).1 ha).2
        refine ⟨_, hm, ?_⟩
        rw [mul_add, trace_add, Matrix.mul_smul, trace_smul]
        exact (hl a ha).add ((rq'.mul_left _).mul_right _)
      · obtain ⟨z, hz⟩ := m5 m
        refine ⟨(q : ℤ) • z, ?_, ?_⟩
        · beta_reduce
          rw [← natCast_zsmul, cast_smul_compat, cast_smul_compat, map_smul, ← hz, smul_smul]
          push_cast
          rw [mul_comm]
        · rw [Matrix.mul_smul, trace_smul]
          exact rq'.mul_right _
    refine ⟨z, ?_⟩
    rw [m3, hb, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, show (zq l)ᵀ = zq lᵀ from rfl,
      ← intMatrixToRat_mul, ← intMatrixToRat_mul, trace_zq, hz, smul_eq_mul]
    push_cast
    field_simp
  replace H : ∀ (x : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (u * x).trace) → ∀ y,
      ∃ z : ℤ, δ * (zq x * pr (zq y)).trace = r * z := fun x r rq hx y => by
    have r0 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos rq q0).ne'
    have ex : (-(x * E))ᵀᵀ * E = x := by rw [transpose_transpose, neg_mul, mul_assoc, hE.1, mul_neg, mul_one, neg_neg]
    obtain ⟨z, hz⟩ := H _ (m1 _) _ (m1 _) (K (-(x * E))ᵀ r rq fun u hu => by
      rw [ex, trace_mul_comm]
      exact hx u hu) (K y 1 (one_dvd q) fun u _ => by simp)
    refine ⟨z, ?_⟩
    rw [m3, m2 _ (m1 _), transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      show (zq (-(x * E))ᵀ)ᵀ = zq (-(x * E))ᵀᵀ from rfl, ← intMatrixToRat_mul, ex, Nat.cast_one, inv_one, one_smul,
      smul_eq_mul] at hz
    rw [← hz]
    field_simp
  clear K
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have η0 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  have pX : X + 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  generalize Module.finrank ℚ k + η + X + 2 = p at p2 pX hδ ⊢
  have sC := small_of (C := Subalgebra.toSubmodule C) (Y := p ^ (a3 + a4)) δ0 m1 m2 (fun i j a b => by
      rw [pow_add]
      exact mul_le_mul hδ ((m4 i j a b).trans (pow_le_pow_left₀ (by linarith) pX _)) (abs_nonneg _) (by positivity))
    fun i j a b => by
      simpa [intMatrixToRat_single, trace_single_mul] using H (single b a 1) 1 (one_dvd q) (fun u _ => by simp) (single i j 1)
  have pY : ∀ n, (p ^ (a3 + a4) + 2) ^ n ≤ p ^ ((a3 + a4 + 2) * n) := fun n => by
    have : 1 ≤ p ^ (a3 + a4) := one_le_pow₀ (by linarith)
    rw [pow_mul, pow_add p _ 2]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (p - 2)]) n
  obtain ⟨N, dC, hN⟩ := (z1 _ _ (by positivity) sC).2 env.nd
  have N0 := dC.1
  refine ⟨(z2 _ (by positivity)).1 _ _ ((pY a2).trans (pow_le_pow_right₀ (by linarith) (by omega))) ?_,
    (c.factorial * (δ * N)) ^ c, dn_of (U := 𝔫.toSubmodule) dn (by positivity)
      (lN 𝔫 q _ 𝒰 pf q0 (by positivity) (fun u hu => ((hU u).1 hu).1) fun r rq x hx h i j => ?_), ?_⟩
  · rw [env.cen]
    exact ((z2 _ (by positivity)).2.2 _ ⊥ sC fun x hx => hx ▸ Submodule.zero_mem _).2.2
  · obtain ⟨B, hB, h2⟩ := dC.2 (single j i 1)
    obtain ⟨z, hz⟩ := H x r rq h B
    have := h2 _ (env.mt _ (mt _ hx))
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, intMatrixToRat_single, trace_single_mul, sub_eq_zero] at this
    rw [m2 _ hB, trace_mul_comm, ← this] at hz
    simp only [zq, map_apply, smul_eq_mul, one_mul, ← mul_assoc] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul, pow_add, pow_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (nat_le_pow p2 _) (mul_le_mul hδ (hN.trans (pY a1))
      (by positivity) (by positivity)) (by positivity) (by positivity)) c

end MumfordTateComplexity
