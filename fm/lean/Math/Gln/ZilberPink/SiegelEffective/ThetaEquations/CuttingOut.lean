import Gln.ZilberPink.SiegelEffective.ThetaEquations.Statement
import Gln.ZilberPink.SiegelEffective.TraceDivisibility.IntegralNullstellensatz
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Part04
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Relations

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.Q
open MvPolynomial SiegelZilberPink SiegelZilberPink.ScaleAuxiliaryFunction Finset

theorem inj_alg {A B F : Type} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] [CommRing F] (ψ : B →+* F)
    (h : Function.Injective (ψ.comp (algebraMap A B))) {b : B} (hb : IsAlgebraic A b) (h0 : ψ b = 0) : b = 0 := by
  by_contra b0
  obtain ⟨p, p0, hp⟩ := hb
  obtain ⟨q, e, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p p0 0
  rw [e, map_mul, map_pow, map_zero, sub_zero, Polynomial.aeval_X, mul_eq_zero, or_iff_right (pow_ne_zero _ b0),
    ← Polynomial.X_mul_divX_add q, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hp
  have := congrArg ψ hp
  rw [map_add, map_mul, h0, zero_mul, zero_add, map_zero ψ] at this
  rw [Polynomial.C_0, sub_zero, Polynomial.X_dvd_iff] at hq
  exact hq (h (this.trans (map_zero (ψ.comp (algebraMap A B))).symm))

theorem lift_rel {κ ι B : Type} [CommRing B] [IsDomain B] (ψ : B →+* ℂ) (ξ : κ → B) (j : ι → κ)
    (hi : AlgebraicIndependent ℚ fun i => ψ (ξ (j i)))
    (h : ∀ i, ∃ P : MvPolynomial (Option ι) ℤ, P ≠ 0 ∧ aeval (fun o => ξ (o.elim i j)) P = 0)
    (f : MvPolynomial κ ℤ) (hf : ψ (aeval ξ f) = 0) : aeval ξ f = 0 := by
  letI : Algebra (MvPolynomial ι ℤ) B := (aeval fun i => ξ (j i) : _ →ₐ[ℤ] B).toRingHom.toAlgebra
  have am : ∀ p, algebraMap (MvPolynomial ι ℤ) B p = aeval (fun i => ξ (j i)) p := fun _ => rfl
  have inj : Function.Injective (ψ.comp (algebraMap (MvPolynomial ι ℤ) B)) := by
    convert jZ_injective hi using 2
    exact MvPolynomial.ringHom_ext (fun a => by simp) fun i => by simp [am, intPolyEval]
  refine inj_alg ψ inj ?_ hf
  have al : ∀ i, IsAlgebraic (MvPolynomial ι ℤ) (ξ i) := fun i => by
    obtain ⟨P, P0, hP⟩ := h i
    refine ⟨optionEquivLeft ℤ ι P, (map_ne_zero_iff _ (optionEquivLeft ℤ ι).injective).2 P0, Eq.trans ?_ hP⟩
    exact RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := (Polynomial.aeval (ξ i)).toRingHom.comp (optionEquivLeft ℤ ι).toAlgHom.toRingHom)
      (g := (aeval (fun o : Option ι => ξ (o.elim i j)) : _ →ₐ[ℤ] B).toRingHom) (fun a => by simp)
      fun o => by cases o <;> simp [am]) P
  clear hf
  induction f using MvPolynomial.induction_on with
  | C a => simpa using isAlgebraic_int (R := MvPolynomial ι ℤ) (A := B) a
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (al i)

theorem sz_ps {σ : Type} {d L : ℕ} {p : MvPolynomial σ ℤ} (h : IntegralNullstellensatz.DegreeLengthBound d L p) : PS p d L := fun t ρ h1 h2 => by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2) (by positivity)))
  rw [IntegralNullstellensatz.len, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun m hm => ?_
  rw [aeval_monomial, norm_mul, eq_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs, Finsupp.prod, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc _ ≤ ∏ i ∈ m.support, ρ ^ m i := by
        simp only [norm_pow]
        gcongr with i
        exact h2 i
    _ ≤ ρ ^ d := by rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ h1 ((le_totalDegree hm).trans h.1)

theorem lin_form {σ : Type} {l : MvPolynomial σ ℤ} (hl : l ∈ Submodule.span ℤ (Set.range X)) {A : Type} [CommRing A]
    (c : A) (y z : σ → A) : aeval (fun i => c * y i - z i) l = c * aeval y l - aeval z l := by
  induction hl using Submodule.span_induction with
  | mem w hw => obtain ⟨i, rfl⟩ := hw; simp
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]; ring
  | smul n a _ ha => rw [map_zsmul, map_zsmul, map_zsmul, ha]; simp only [zsmul_eq_mul]; ring

theorem cut (h0 : H0) (h3 : H3) {m r X Z N : ℕ} {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {S : Fin m → ℂ}
    {T : Fin r → L} {ξ : Fin m → L} {ev : IntegralClosureRat T →+* ℂ} (md : Model S X Z T ξ ev N) (hX : 2 ≤ X) (x : Fin m → ℂ)
    (hx : ∀ f : MvPolynomial (Fin m) ℤ, PS f (9 * X ^ 3) (2 ^ (9 * X ^ 3)) → aeval ξ f = 0 → aeval x f = 0)
    (f : MvPolynomial (Fin m) ℤ) (hf : aeval ξ f = 0) : aeval x f = 0 := by
  classical
  by_contra hfx
  choose G G1 G2 using md.poly
  obtain ⟨φ, hφ⟩ := (h0 _ L T md.basis ℂ).1 fun i => aeval x (G i)
  have N0 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 md.pos.ne'
  have N1 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 md.pos.ne'
  have := md.basis.isAlgebraic_field
  let KK := IntermediateField.adjoin (K0 T) (Set.range ξ)
  have : FiniteDimensional (K0 T) KK :=
    IntermediateField.finiteDimensional_adjoin fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have mem : ∀ i, ξ i ∈ KK := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have aq : ∀ (g : L ≃ₐ[K0 T] L) i, g (ξ i) ∈ IntegralClosureRat T := fun g i => by
    have := mul_mem (ratCast_mem_integralClosureRat T (N : ℚ)⁻¹) ((md.hs i).aut g).aq
    rwa [map_mul, map_natCast, Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ N0] at this
  have ga : ∀ (g : L ≃ₐ[K0 T] L) (p : MvPolynomial (Fin m) ℤ), g (aeval ξ p) = aeval (fun i => g (ξ i)) p :=
    fun g p => RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := (g : L →+* L).comp (aeval ξ : _ →ₐ[ℤ] L).toRingHom) (g := (aeval (fun i => g (ξ i)) : _ →ₐ[ℤ] L).toRingHom)
      (fun a => by simp) fun i => by simp) p
  let pt : (KK →ₐ[K0 T] L) → Fin m → ℂ := fun e i => val φ (e ⟨ξ i, mem i⟩)
  obtain ⟨l, l1, l2, l3⟩ := IntegralNullstellensatz.exists_comb (d := 1) (L := 1) (𝓔 := Set.range MvPolynomial.X)
    (by rintro _ ⟨i, rfl⟩; exact IntegralNullstellensatz.DegreeLengthBound.X i) (fun (e : {e // aeval (pt e) f = 0}) i => 1 * x i - pt e i)
    (fun e => by
      by_contra hh
      push Not at hh
      refine hfx (Eq.trans (congrArg (fun y => aeval y f) (funext fun i => ?_)) e.2)
      simpa [sub_eq_zero] using hh _ ⟨i, rfl⟩) univ
  have hc : (univ : Finset {e // aeval (pt e) f = 0}).card ≤ X :=
    (Fintype.card_subtype_le _).trans ((AlgHom.card (K0 T) KK L).le.trans md.rank)
  have X1 : (X : ℝ) ≤ 2 ^ X := by exact_mod_cast Nat.lt_two_pow_self.le
  have w1 : (1 : ℝ) ≤ 2 ^ X := one_le_pow₀ one_le_two
  have l4 : PS l 1 ((2 ^ X) ^ 2) := (sz_ps l2).mono le_rfl (by
    rw [mul_one, Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.2 hc).trans X1) 2)
  have z0 : ∀ {A : Type} [CommRing A], aeval (fun _ => (0 : A)) l = 0 := fun {A} _ => by
    simpa using lin_form l1 (1 : A) (fun _ => 0) fun _ => 0
  have ea : aeval (fun i => (N : L) * ξ i) l = N * aeval ξ l := by
    have := lin_form l1 (N : L) ξ fun _ => 0
    rwa [z0, sub_zero, funext fun i => sub_zero ((N : L) * ξ i)] at this
  have ha : HasPolyHouseBound T (N * aeval ξ l) X ((2 ^ X) ^ 3) := ea ▸ (HasPolyHouseBound.comp l4 w1 md.hs).mono (by omega) (le_of_eq (by ring))
  set a := (N : L) * aeval ξ l with hadef
  have aK : a ∈ KK := mul_mem (natCast_mem _ _) (aeval_mem KK mem l)
  have hd : deg T a ≤ X := by
    have := minpoly.natDegree_le (A := K0 T) (⟨a, aK⟩ : KK)
    rw [IntermediateField.minpoly_eq] at this
    exact this.trans md.rank
  obtain ⟨p, p1, p2, p3, p4⟩ := h3 _ L T md.basis a ha.1
  have ev1 : ∀ {A : Type} [CommRing A] (y : Fin m → A), aeval y (∑ k ∈ range (deg T a + 1),
      aeval G (p.coeff k) * (C (N : ℤ) * l) ^ k) = ∑ k ∈ range (deg T a + 1),
        aeval (fun i => aeval y (G i)) (p.coeff k) * (N * aeval y l) ^ k := fun y => by
    rw [map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, map_mul, ← AlgHom.comp_apply, comp_aeval]; simp
  have nd : (p.map (intPolyEval T)).natDegree = deg T a := (p1.natDegree_map _).trans p2
  have co : ∀ k, (p.map (intPolyEval T)).coeff k = aeval T (p.coeff k) := fun k => Polynomial.coeff_map _ _
  have key := hx (∑ k ∈ range (deg T a + 1), aeval G (p.coeff k) * (C (N : ℤ) * l) ^ k) (by
      have n1 : PS (C (N : ℤ) * l) 1 ((2 ^ X) ^ 3) := ((PS.C (N : ℤ)).mul l4).mono le_rfl (by
        rw [pow_succ' _ 2, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast md.le) (by positivity))
      have two : (2 : ℝ) ≤ 2 ^ X := le_self_pow₀ one_le_two (by omega)
      refine (PS.sum _ (D := X * X * X + X) (B := (2 ^ X) ^ (4 * X) * (2 ^ X) ^ (X * X) * (2 ^ X) ^ (3 * X))
        fun k hk => ?_).mono (by nlinarith [Nat.le_self_pow three_ne_zero X]) ?_
      · have hk' : k ≤ X := (Nat.lt_succ_iff.1 (mem_range.1 hk)).trans hd
        have c1 : PS (p.coeff k) (X * X) ((2 ^ X) ^ (4 * X)) :=
          (p4 X _ (one_le_pow₀ w1) ha k).mono (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hd)) (by
            rw [pow_mul]
            exact (pow_le_pow_left₀ (by positivity) (by rw [pow_succ' _ 3]; gcongr) _).trans
              (pow_le_pow_right₀ (one_le_pow₀ w1) hd))
        refine ((c1.comp w1 G1).mul ((n1.pow k).mono (D' := X) (by omega) ?_)).mono (le_of_eq (by ring)) le_rfl
        rw [pow_mul]; exact pow_le_pow_right₀ (one_le_pow₀ w1) hk'
      · have : ((range (deg T a + 1)).card : ℝ) ≤ 2 ^ X := by
          rw [card_range]; exact_mod_cast (Nat.succ_le_succ hd).trans Nat.lt_two_pow_self
        refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
        rw [← pow_add, ← pow_add, ← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ one_le_two (by nlinarith [Nat.mul_le_mul hX hX, Nat.mul_le_mul_left (X * X) hX]))
    (by
      rw [ev1, funext G2, sum_congr rfl fun k _ => by rw [← co], ← nd, ← Polynomial.eval_eq_sum_range, p3,
        Polynomial.eval_map_algebraMap, minpoly.aeval])
  rw [ev1] at key
  obtain ⟨a', a1, a2, a3⟩ := (h0 _ L T md.basis ℂ).2 φ (p.map (intPolyEval T)) (N * aeval x l) (p1.map _)
    (fun k => co k ▸ aeval_mem _ (apply_mem_integralClosureRat T) _) (by
      rw [nd, ← key]
      exact sum_congr rfl fun k _ => by rw [co, val_aeval φ (apply_mem_integralClosureRat T), funext hφ])
  rw [p3, Polynomial.eval_map_algebraMap] at a2
  have : IsAlgClosure (K0 T) L := ⟨inferInstance, inferInstance⟩
  obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic a) a2
  have pe : ∀ q : MvPolynomial (Fin m) ℤ, aeval (pt (g.toAlgHom.comp KK.val)) q = val φ (g (aeval ξ q)) := fun q => by
    rw [ga, val_aeval φ (aq g)]; rfl
  refine l3 ⟨g.toAlgHom.comp KK.val, by rw [pe, hf, map_zero, val_zero]⟩ (mem_univ _) ?_
  rw [lin_form l1, one_mul, pe, sub_eq_zero]
  refine mul_left_cancel₀ N1 ?_
  rw [← a3, ← hg, hadef, map_mul, map_natCast, val_mul φ (natCast_mem _ _) (by rw [ga]; exact aeval_mem _ (aq g) l)]
  simp

theorem cut_n (sc : EffectiveAlgebraicBoundFirst) (re : SiegelHeightBound.EffectiveRelationBound) (h0 : H0) (h3 : H3) : SmallRelationsSuffice := fun κ ι _ S j R hR hκ hi h => by
  classical
  let e := Fintype.equivFin κ
  obtain ⟨c, c1, c2⟩ := re _ R hR hκ
  obtain ⟨C', C1, C2⟩ := sc _ c (E 1 R) (hR.E 1) (up0 1 hκ) c1
  have R2 : 2 ≤ R := le_trans (by norm_num) hR
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, -, X1, X2, md⟩ := C2 ℂ (S ∘ e.symm) R R2
  rw [E_E] at C1
  have hb : 9 * X ^ 3 ≤ E 5 R := step hR (Le.mono (j := 5) (Le.mul Le.num (Le.pow (Le.of_le X2
    (Le.pow (Le.atom (le_E 4 R)) (Le.atom C1))) Le.num)))
  have rn : ∀ {σ τ : Type} (k : σ → τ) (p : MvPolynomial σ ℤ) D B, PS p D B → PS (rename k p) D B :=
    fun k p D B hp t ρ h1 h2 => by rw [aeval_rename]; exact hp _ ρ h1 fun i => h2 _
  have N0 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 md.pos.ne'
  have aq : ∀ i, ξ i ∈ IntegralClosureRat T := fun i => by
    have := mul_mem (ratCast_mem_integralClosureRat T (N : ℚ)⁻¹) (md.hs i).aq
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ N0] at this
  have co : ∀ {σ : Type} (k : σ → Fin (Fintype.card κ)) (p : MvPolynomial σ ℤ),
      ((aeval (fun i => (⟨ξ (k i), aq _⟩ : IntegralClosureRat T)) p : IntegralClosureRat T) : L) = aeval (ξ ∘ k) p := fun k p =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := (IntegralClosureRat T).subtype.comp (aeval (fun i => (⟨ξ (k i), aq _⟩ : IntegralClosureRat T)) : _ →ₐ[ℤ] IntegralClosureRat T).toRingHom)
      (g := (aeval (ξ ∘ k) : _ →ₐ[ℤ] L).toRingHom) (fun a => by simp) fun i => by simp) p
  have dn : ∀ p : MvPolynomial (Fin (Fintype.card κ)) ℤ, val ev (aeval ξ p) = aeval (S ∘ e.symm) p := fun p => by
    rw [val_aeval ev aq, funext md.ev_eq]
  have up' : ∀ f : MvPolynomial κ ℤ, aeval S f = 0 → aeval ξ (rename e f) = 0 := fun f hf => by
    have := lift_rel ev (fun i => (⟨ξ (e i), aq _⟩ : IntegralClosureRat T)) j
      (by convert hi using 2 with i; rw [← val_of ev, md.ev_eq]; simp)
      (fun i => by
        obtain ⟨P, P0, P1, P2⟩ := h i
        refine ⟨P, P0, Subtype.ext ((co (fun o : Option ι => e (o.elim i j)) P).trans ?_)⟩
        rw [← aeval_rename]
        refine c2 _ L _ X X _ T ξ ev N md (R2.trans X1) le_rfl le_rfl _
          ((rn _ _ _ _ P1).mono X1 (pow_le_pow_right₀ one_le_two X1)) ?_
        rw [aeval_rename, ← P2]
        exact congrArg (fun y => aeval y P) (funext fun o => by simp))
      f (by
        rw [← val_coe ev, co e, ← aeval_rename, dn, aeval_rename, ← hf]
        exact congrArg (fun y => aeval y f) (funext fun o => by simp))
    rw [aeval_rename, ← co e, this]; rfl
  obtain ⟨𝓔, e1, e2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    {f : MvPolynomial κ ℤ | PS f (E 5 R) (2 ^ E 5 R) ∧ aeval S f = 0}).1
      (IsNoetherian.noetherian (R := MvPolynomial κ ℤ) _)
  refine ⟨𝓔, fun f hf => e1 hf, fun x hx f hf => ?_⟩
  have := cut h0 h3 md (R2.trans X1) (x ∘ e.symm) (fun p p1 p2 => by
    rw [← aeval_rename]
    refine (Ideal.span_le (I := RingHom.ker (aeval x : _ →ₐ[ℤ] ℂ).toRingHom)).2 hx
      (show rename e.symm p ∈ Submodule.span _ _ from e2 ▸ Submodule.subset_span ⟨?_, ?_⟩)
    · exact (rn _ _ _ _ p1).mono hb (pow_le_pow_right₀ one_le_two hb)
    · rw [aeval_rename, ← dn, p2, val_zero]) _ (up' f hf)
  rw [aeval_rename] at this
  exact Eq.trans (congrArg (fun y => aeval y f) (funext fun o => by simp)) this

end SiegelEffective.Q
