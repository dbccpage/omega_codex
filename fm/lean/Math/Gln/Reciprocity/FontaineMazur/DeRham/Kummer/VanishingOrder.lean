import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.SerreTate
import Gln.PadicHodgeTheory.PeriodRings.PeriodRingProperties

noncomputable section

open Polynomial PeriodRingTheory WittVector

namespace FontaineMazurTheory.DeRham.Kummer

theorem eq_of_isNilpotent {D Q : Type} [CommRing D] [IsDomain D] [CharZero D] [CommRing Q] {T : Subring D}
    {f₁ f₂ : D →+* Q} (agree : ∀ a ∈ T, f₁ a = f₂ a) {x : D} (nil : IsNilpotent (f₁ x - f₂ x))
    (unit : ∀ P : T[X], P.eval₂ T.subtype x ≠ 0 → IsUnit (P.eval₂ T.subtype x)) (P : T[X]) (ne : P ≠ 0)
    (root : P.eval₂ T.subtype x = 0) : f₁ x = f₂ x := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with | h n ih => ?_
  have pos := natDegree_pos_of_eval₂_root ne T.subtype root (by simp)
  by_cases h : P.derivative.eval₂ T.subtype x = 0
  · exact ih _ (hn ▸ natDegree_derivative_lt pos.ne') _
      (fun e => pos.ne' (natDegree_eq_zero_of_derivative_eq_zero e)) h rfl
  have e : f₁.comp T.subtype = f₂.comp T.subtype := RingHom.ext fun a => agree a a.2
  obtain ⟨k, hk⟩ := (P.map (f₂.comp T.subtype)).binomExpansion (f₂ x) (f₁ x - f₂ x)
  rw [add_sub_cancel, derivative_map, eval_map, eval_map, eval_map, ← hom_eval₂, ← hom_eval₂, ← e,
    ← hom_eval₂, root, map_zero, map_zero] at hk
  have u := ((Commute.all k _).isNilpotent_mul_left nil).isUnit_add_left_of_commute ((unit _ h).map f₂)
    (.all _ _)
  exact sub_eq_zero.1 (u.mul_right_eq_zero.1 (by linear_combination -hk))

variable {p : ℕ} [Fact p.Prime] {O K : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "𝒪" => AlgClosureIntegers O K
local notation "𝐂" => CompletedAlgebraicClosure O K
local notation "𝐁" => BB p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K)
local notation "𝐃" => DeRhamPeriodRingPlus₂ p (AlgClosureIntegers O K)

variable {H : Subgroup (GalK K)} {Q : Type} [CommRing Q] {I : Ideal Q} {w : ℕ}

theorem exists_pow_mul_le_one (c : 𝐂) : ∃ k : ℕ, ‖(p : 𝐂) ^ k * c‖ ≤ 1 := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : 𝐂)) (IsC.norm_p 𝒪)).mul_const ‖c‖
  simpa using (this.eventually_le_const (by simp : (0 : ℝ) * _ < 1)).exists

section

variable (hH : IsOpen (H : Set (GalK K))) {f₁ f₂ : DeRhamPeriodRingPlus₂ p (AlgClosureIntegers O K) →+* Q}
  (witt : ∀ a : Ainf p (AlgClosureIntegers O K), (∀ n, a.coeff n ∈ kap p O K) → f₁ (iota p _ a) = f₂ (iota p _ a))
  (near : ∀ (a : AlgClosureIntegers O K) x, (∀ g ∈ H, g • a = a) → thetaP p _ (CompletedAlgebraicClosure O K) x = algebraMap _ _ a →
    IsNilpotent (f₁ x - f₂ x))

include witt in
theorem comp_padicEmbedding_eq : f₁.comp (qp p 𝒪) = f₂.comp (qp p 𝒪) := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun z => ?_)
  change f₁ (qp p 𝒪 z) = f₂ (qp p 𝒪 z)
  rw [qp_coe_eq_zp]
  refine witt _ fun n => ?_
  simp only [RingHom.coe_comp, Function.comp_apply, map_coeff, ZMod.castHom_apply, ← ZMod.natCast_val]
  exact natCast_mem _ _

include hH witt near in
theorem exists_invariant_period {c : 𝐂} (hc : ∀ g ∈ H ⊓ inertia O K, g • c = c) :
    ∃ e : 𝐃, thetaP p 𝒪 𝐂 e = c ∧ f₁ e = f₂ e ∧ ∀ g ∈ H ⊓ inertia O K, deRhamPlusAction p 𝒪 g e = e := by
  let F : Subring 𝐃 := ⨅ g ∈ H ⊓ inertia O K, (deRhamPlusAction p 𝒪 g).toRingHom.eqLocus (.id _)
  have hF (e) : e ∈ F ↔ ∀ g ∈ H ⊓ inertia O K, deRhamPlusAction p 𝒪 g e = e := by
    simp only [F, Subring.mem_iInf]; rfl
  let T := f₁.eqLocus f₂ ⊓ F
  have hw (a : Ainf p 𝒪) (ha : ∀ n, a.coeff n ∈ kap p O K) : iota p 𝒪 a ∈ T :=
    ⟨witt a ha, (hF _).2 fun g hg => (deRhamPlusAction_iota ..).trans (congrArg _ (coeff_mem_kap.1 ha g hg.2))⟩
  have hq (x) : qp p 𝒪 x ∈ T := ⟨DFunLike.congr_fun (comp_padicEmbedding_eq witt) x, (hF _).2 fun g _ => deRhamPlusAction_padic g x⟩
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have cancel (k : ℕ) (x : 𝐃) : qp p 𝒪 ((p : ℚ_[p]) ^ k)⁻¹ * (p ^ k * x) = x := by
    rw [← mul_assoc, ← map_natCast (qp p 𝒪), ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hp),
      map_one, one_mul]
  obtain ⟨ϖ, E, hK⟩ := exists_isKummer (p := p) (O := O) H hH
  obtain ⟨π, hπ⟩ := exists_eq_of_fixed (p := p) H hH hK.fixed
  have fix (g) (hg : g ∈ H) : g π = π := (toC O K).injective (by rw [← smul_toCompletion, ← hπ, hK.fixed g hg])
  have hπF : emb p O K π ∈ F := (hF _).2 fun g hg => by rw [deRhamPlusAction_embedding, fix g hg.1]
  have hπT : emb p O K π ∈ T := by
    obtain ⟨k, f, monic, hf, root⟩ := exists_monic_of_fixed hH ((hF _).1 hπF)
    have hx : p ^ k * emb p O K π ∈ F := mul_mem (pow_mem (natCast_mem _ _) _) hπF
    rw [← cancel k (emb p O K π)]
    refine mul_mem (hq _) ⟨?_, hx⟩
    have : CharZero 𝐃 := (thetaP p 𝒪 𝐂).charZero
    obtain ⟨P, hP⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := T.subtype) (f.map (iota p 𝒪))).2
      fun i => ⟨⟨_, hw _ (hf i)⟩, by simp⟩)
    refine eq_of_isNilpotent (T := T) (fun a ha => ha.1) ?_ (fun P ne => ?_) P ?_ ?_
    · simp only [map_mul, map_pow, map_natCast, ← mul_sub]
      exact (Commute.all _ _).isNilpotent_mul_left (near ⟨π, norm_toCompletion_le_one_iff.1 (hπ ▸ norm_sharp_le ϖ)⟩ _
        (fun g hg => Subtype.ext (fix g hg)) (thetaP_emb π))
    · refine isUnit_of_not_mem_fil 𝐂 fun h => ne (eq_zero_of_fixed_fil H hH (mem_fil_one.1 h) ((hF _).1 ?_))
      rw [eval₂_eq_sum_range]
      exact sum_mem fun i _ => mul_mem (P.coeff i).2.2 (pow_mem hx _)
    · rintro rfl
      exact (monic.map (iota p 𝒪)).ne_zero (by rw [← hP, Polynomial.map_zero])
    · rwa [← eval_map, hP, eval_map]
  obtain ⟨k, hk⟩ := exists_pow_mul_le_one (p := p) c
  obtain ⟨a, ha, e⟩ := exists_expansion (J := H ⊓ inertia O K) inf_le_right (fun g hg => hK.fixed g hg.1)
    hK.norm hK.sharp_ne_zero hK.norm_lt hK.unif (fun g hg => by rw [smul_mul', smul_pow', smul_p, hc g hg]) hk
  have mem : qp p 𝒪 ((p : ℚ_[p]) ^ k)⁻¹ * ∑ i, iota p 𝒪 (a i) * emb p O K π ^ (i : ℕ) ∈ T :=
    mul_mem (hq _) (sum_mem fun i _ => mul_mem (hw _ (ha i)) (pow_mem hπT _))
  refine ⟨_, ?_, mem.1, (hF _).1 mem.2⟩
  simp only [map_mul, map_sum, map_pow, thetaP_iota, thetaP_emb, ← hπ, ← e]
  obtain ⟨x, rfl⟩ := thetaP_surjective (p := p) (R := 𝒪) c
  simpa only [map_mul, map_pow, map_natCast] using congrArg (thetaP p 𝒪 𝐂) (cancel k x)

include hH witt near in
theorem sum_eq_zero (hI : I ^ w = ⊥) (h₁ : ∀ x ∈ fil p 𝒪 1, f₁ x ∈ I) (h₂ : ∀ x ∈ fil p 𝒪 1, f₂ x ∈ I)
    {ι : Type} [Fintype ι] (a : ι → (𝐃)[X]) (b : ι → 𝐃) (u : 𝐃)
    (h : ∀ g ∈ H ⊓ inertia O K,
      ∑ k, (a k).eval₂ (deRhamPlusAction p 𝒪 g).toRingHom (deRhamPlusAction p 𝒪 g u - u) * b k ∈ fil p 𝒪 w) :
    ∑ k, (a k).eval₂ f₁ (f₁ u - f₂ u) * f₂ (b k) = 0 := by
  obtain ⟨χ, t, cont, isT, hfil, hχ, inf⟩ := exists_chi p O K
  let J := H ⊓ inertia O K
  let _ : Algebra 𝐃 Q := f₂.toAlgebra
  let ψ : 𝐃 →+* Q × (J → 𝐃) := f₁.prod (RingHom.pi fun g => (deRhamPlusAction p 𝒪 g.1).toRingHom)
  let π (g : J) : Q × (J → 𝐃) →ₐ[𝐃] 𝐃 := (Pi.evalAlgHom 𝐃 _ g).comp (AlgHom.snd ..)
  let χ' : J →* 𝐃 := (qp p 𝒪).toMonoidHom.comp ((Units.coeHom _).comp (unitsQ.comp (χ.comp J.subtype)))
  have two : TwoPeriodReadings (thetaP p 𝒪 𝐂) t χ' ψ π :=
    { ne_zero := isT.ne_zero 𝐂
      ker x := by rw [← mem_fil_one, hfil, Ideal.mem_span_singleton]
      residue g x := theta_deRhamPlusAction g.1 x
      map_t g := hχ g.1
      fixed g g' := (theta_deRhamPlusAction g.1 _).symm.trans (congrArg _ (deRhamPlusAction_padic _ _))
      tate c i j ne e := by
        obtain ⟨U, hU, one⟩ := sen_one (O := O) H hH (unitsQ.comp (χ ^ ((j : ℤ) - i)))
          (continuous_unitsQ.comp (cont.zpow _)) ne fun g hg => by
            have e : qC p 𝒪 𝐂 (unitsQ (χ g⁻¹)) ^ i * g • c = qC p 𝒪 𝐂 (unitsQ (χ g⁻¹)) ^ j * c := e ⟨g, hg⟩
            have ne : qC p 𝒪 𝐂 (unitsQ (χ g)) ≠ 0 := by simp
            change qC p 𝒪 𝐂 (unitsQ (χ g ^ ((j : ℤ) - i))) * _ = _
            simp only [map_inv, Units.val_inv_eq_inv_val, map_inv₀, inv_pow] at e
            rw [map_zpow, Units.val_zpow_eq_zpow_val, map_zpow₀, zpow_sub₀ ne, zpow_natCast, zpow_natCast,
              div_eq_mul_inv, mul_assoc, e, mul_inv_cancel_left₀ (pow_ne_zero _ ne)]
        have := inf U (j - i) hU fun g h h' => unitsQ_injective ((one g h h').trans (map_one _).symm)
        omega
      lift c hc := by
        obtain ⟨e, h1, h2, h3⟩ := exists_invariant_period hH witt near fun g hg => hc ⟨g, hg⟩
        exact ⟨e, h1, Prod.ext h2 (funext fun g => h3 g g.2)⟩ }
  have mem (x) : ψ x ∈ Algebra.adjoin 𝐃 (Set.range ψ) := Algebra.subset_adjoin ⟨x, rfl⟩
  have step := two.mem_productStep (m := w)
    (v := ∑ k, (a k).eval₂ ψ (ψ u - algebraMap 𝐃 _ u) * algebraMap 𝐃 _ (b k))
    (sum_mem fun k _ => mul_mem (by
      rw [eval₂_eq_sum_range]
      exact sum_mem fun i _ => mul_mem (mem _) (pow_mem (sub_mem (mem _) (algebraMap_mem _ _)) _))
      (algebraMap_mem _ _)) fun g => by
      have := h g g.2
      rw [fil_eq_pow 𝐂, hfil, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
      change _ ∣ (π g).toRingHom _
      simp only [map_sum, map_mul, hom_eval₂]
      exact this
  have ht : t ∈ fil p 𝒪 1 := hfil ▸ Ideal.mem_span_singleton_self t
  have le : productStep t ψ w ≤ LinearMap.ker (LinearMap.fst 𝐃 Q (J → 𝐃)) := Submodule.span_le.2 <| by
    rintro _ ⟨i, j, a, rfl, rfl⟩
    change f₂ (t ^ j) * f₁ (t ^ i * a) = 0
    rw [← Ideal.mem_bot, ← hI, add_comm, pow_add, map_mul, map_pow, map_pow]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (h₂ t ht) _)
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (h₁ t ht) _))
  have zero : RingHom.fst Q (J → 𝐃) (∑ k, _) = 0 := le step
  simp only [map_sum, map_mul, hom_eval₂] at zero
  exact zero

end

theorem exists_sub_mem_fil (x : 𝐃) (m : ℕ) : ∃ b : 𝐁, jB p 𝒪 𝐂 b - x ∈ fil p 𝒪 m := by
  obtain ⟨k, a, h⟩ := exists_iota_approx x m
  obtain ⟨b, hb⟩ := ((isUnit_p_gaussCompletion _ _ _ : IsUnit (p : 𝐁)).pow k).dvd (a := ιb p 𝒪 𝐂 a)
  refine ⟨b, mem_fil_of_pow_mul (k := k) ?_⟩
  rw [← toDeRham_apply_Ainf (C := 𝐂), hb, map_mul, map_pow, map_natCast] at h
  simpa only [neg_sub, mul_sub] using neg_mem h

theorem exists_factor (hI : I ^ w = ⊥) (f : 𝐁 →+* Q)
    (h : f (ιb p 𝒪 𝐂 (teichmuller p (pFlat₂ p O K) - p)) ∈ I) :
    ∃ f' : 𝐃 →+* Q, f = f'.comp (jB p 𝒪 𝐂) ∧ ∀ m, ∀ x ∈ fil p 𝒪 m, f' x ∈ I ^ m := by
  have hξ := kerTheta_eq_span_sub (sharp_pFlat₂ p O K)
  let π := (Ideal.Quotient.mk (fil p 𝒪 w)).comp (jB p 𝒪 𝐂)
  have surj : Function.Surjective π := Ideal.Quotient.mk_surjective.forall.2 fun x =>
    (exists_sub_mem_fil x w).imp fun _ => Ideal.Quotient.eq.2
  obtain ⟨g, hg⟩ : ∃ g : _ →+* Q, g.comp π = f := ⟨π.liftOfSurjective surj ⟨f, fun b hb => by
    obtain ⟨c, rfl⟩ := pow_dvd_of_toDeRham_mem_fil hξ (Ideal.Quotient.eq_zero_iff_mem.1 hb)
    rw [RingHom.mem_ker, ← Ideal.mem_bot, ← hI, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h _)⟩, RingHom.liftOfRightInverse_comp ..⟩
  subst hg
  refine ⟨g.comp (Ideal.Quotient.mk _), rfl, fun m x hx => ?_⟩
  rw [fil_eq_span 𝐂 hξ, Ideal.mem_span_singleton, ← toDeRham_apply_Ainf (C := 𝐂)] at hx
  obtain ⟨c, rfl⟩ := hx
  rw [map_mul, map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h _)

structure IsMotion (H : Subgroup (GalK K)) (I : Ideal Q) (moving const : 𝐁 →+* Q) (l : Q) : Prop where
  centre : const (ιb p 𝒪 𝐂 (teichmuller p (pFlat₂ p O K) - p)) ∈ I
  witt : ∀ a : Ainf p 𝒪, (∀ n, a.coeff n ∈ kap p O K) → moving (ιb p 𝒪 𝐂 a) = const (ιb p 𝒪 𝐂 a)
  near : ∀ (a : 𝒪) y, (∀ g ∈ H, g • a = a) → sharp p 𝒪 𝐂 y = algebraMap 𝒪 𝐂 a →
    moving (ιb p 𝒪 𝐂 (teichmuller p y)) - const (ιb p 𝒪 𝐂 (teichmuller p y)) ∈ I
  log : ∃ z ∈ I, moving (ιb p 𝒪 𝐂 (teichmuller p (pFlat₂ p O K))) =
    const (ιb p 𝒪 𝐂 (teichmuller p (pFlat₂ p O K))) * (1 + z) ∧
    ∀ m, z ^ (m + 1) ∣ l - logSum (const.comp (padicToTiltCompletion p 𝒪 𝐂)) m z

theorem IsMotion.sum_mem {moving const : 𝐁 →+* Q} {l : Q} (h : IsMotion H I moving const l)
    (hH : IsOpen (H : Set (GalK K))) {ι : Type} [Fintype ι] (a : ι → (𝐁)[X]) (b : ι → 𝐁)
    (dvd : ∀ g ∈ H ⊓ inertia O K,
      tB p 𝒪 𝐂 ^ w ∣ ∑ k, (a k).eval₂ ((plus p O K).a g) ((plus p O K).τ g) * b k) :
    ∑ k, (a k).eval₂ moving l * const (b k) ∈ I ^ w := by
  let π := Ideal.Quotient.mk (I ^ w)
  have hI : I.map π ^ w = ⊥ := by rw [← Ideal.map_pow, Ideal.map_quotient_self]
  have hI' : I.map π ^ (w + 1) = ⊥ := by rw [pow_succ, hI, Ideal.bot_mul]
  have mem {x} (hx : x ∈ I) := Ideal.mem_map_of_mem π hx
  obtain ⟨z, hz, ratio, log⟩ := h.log
  obtain ⟨f₂, e₂, h₂⟩ := exists_factor hI (π.comp const) (mem h.centre)
  obtain ⟨f₁, e₁, h₁⟩ := exists_factor hI (π.comp moving) (mem (by
    convert add_mem h.centre (I.mul_mem_left (const (ιb p 𝒪 𝐂 (teichmuller p (pFlat₂ p O K)))) hz) using 1
    simp only [map_sub, map_natCast, ratio]; ring))
  have i₁ (a) : f₁ (iota p 𝒪 a) = π (moving (ιb p 𝒪 𝐂 a)) := by
    rw [← toDeRham_apply_Ainf (C := 𝐂)]; exact (DFunLike.congr_fun e₁ _).symm
  have i₂ (a) : f₂ (iota p 𝒪 a) = π (const (ιb p 𝒪 𝐂 a)) := by
    rw [← toDeRham_apply_Ainf (C := 𝐂)]; exact (DFunLike.congr_fun e₂ _).symm
  have one₁ := h₁ 1
  have one₂ := h₂ 1
  rw [pow_one] at one₁ one₂
  have witt (a : Ainf p 𝒪) (ha : ∀ n, a.coeff n ∈ kap p O K) : f₁ (iota p 𝒪 a) = f₂ (iota p 𝒪 a) := by
    rw [i₁, i₂, h.witt a ha]
  have isLog : IsLog p 𝒪 (qp p 𝒪 (p : ℚ_[p])⁻¹ * iota p 𝒪 (teichmuller p (pFlat₂ p O K))) (plus p O K).u :=
    (exists_pFlat₂ p O K).choose_spec.choose_spec.2
  have hl : f₁ (plus p O K).u - f₂ (plus p O K).u = π l := by
    have l₁ := h₁ _ _ (isLog_iff.1 isLog w)
    have l₂ := h₂ _ _ (isLog_iff.1 isLog w)
    have l₃ := Ideal.Quotient.eq.2 ((I ^ w).mem_of_dvd ((pow_dvd_pow z w.le_succ).trans (log w))
      (Ideal.pow_mem_pow hz w))
    rw [hI', Ideal.mem_bot, map_sub, sub_eq_zero, map_logSum] at l₁ l₂
    rw [map_logSum, ← RingHom.comp_assoc, e₂, RingHom.comp_assoc,
      show (jB p 𝒪 𝐂).comp (padicToTiltCompletion p 𝒪 𝐂) = qp p 𝒪 from RingHom.ext (plus p O K).j_q] at l₃
    rw [sub_eq_iff_eq_add', l₁, l₂, l₃, comp_padicEmbedding_eq witt, ← logSum_mul _ hI' (one₂ _ isLog.mem_fil) (mem hz)]
    refine congrArg _ ?_
    simp only [map_sub, map_one, map_mul, i₁, i₂, ratio, map_add,
      show ∀ x, f₁ (qp p 𝒪 x) = f₂ (qp p 𝒪 x) from DFunLike.congr_fun (comp_padicEmbedding_eq witt)]
    ring
  have := sum_eq_zero hH witt (fun a x fix hx => ?_) hI one₁ one₂ (fun k => (a k).map (jB p 𝒪 𝐂))
    (fun k => jB p 𝒪 𝐂 (b k)) (plus p O K).u fun g hg => ?_
  · refine Ideal.Quotient.eq_zero_iff_mem.1 (Eq.trans ?_ this)
    simp only [map_sum, map_mul, hom_eval₂, eval₂_map, hl, ← e₁]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (DFunLike.congr_fun e₂ _)
  · obtain ⟨y, hy⟩ := exists_sharp (p := p) (R := 𝒪) (algebraMap 𝒪 𝐂 a) (IsC.le_one p a)
    have small : x - iota p 𝒪 (teichmuller p y) ∈ fil p 𝒪 1 := by
      rw [mem_fil_one (C := 𝐂), map_sub, hx, thetaP_iota, ← sharp_def, hy, sub_self]
    refine ⟨w, Ideal.mem_bot.1 (hI ▸ Ideal.pow_mem_pow ?_ w)⟩
    convert add_mem (sub_mem (one₁ _ small) (one₂ _ small)) (mem (h.near a y fix hy)) using 1
    simp only [map_sub, i₁, i₂]; ring
  · rw [mem_fil_iff_cyclotomicPeriod_pow_dvd (C := 𝐂), ← map_pow]
    refine (_root_.map_dvd (jB p 𝒪 𝐂) (dvd g hg)).trans (dvd_of_eq ?_)
    simp only [map_sum, map_mul, hom_eval₂, eval₂_map]
    exact Finset.sum_congr rfl fun k _ => congrArg₂ (fun f x => (a k).eval₂ f x * _)
      (RingHom.ext (toDeRham_smul₂ g)) ((plus p O K).j_τ g)

end FontaineMazurTheory.DeRham.Kummer
