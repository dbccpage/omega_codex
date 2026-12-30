import Mathlib
import Gln.ZilberPink.Tori.Statement
import Gln.ZilberPink.Tori.Defs
import Gln.ZilberPink.Modular.AxSchanuel.Rank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkTori.P3

open ZilberPinkModular.S.R1Rank AlgebraicIndependent

noncomputable section

theorem rk_range_ne_top {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ZilberPinkModular.rk C (Set.range x) ≠ ⊤ :=
  ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne
    ((AlgebraicIndependent.matroid C F).eRk_le_encard _)

theorem coe_trdeg_eq_rank_range {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ((ZilberPinkTori.td C x : ℕ) : ℕ∞) = ZilberPinkModular.rk C (Set.range x) :=
  ENat.coe_toNat (rk_range_ne_top x)

theorem trdeg_le_of_relation {C E E' ι : Type} [Field C] [Field E] [Field E'] [Algebra C E] [Algebra C E']
    [Finite ι] (x : ι → E) (y : ι → E')
    (h : ∀ G : MvPolynomial ι C, MvPolynomial.aeval x G = 0 → MvPolynomial.aeval y G = 0) :
    ZilberPinkTori.td C y ≤ ZilberPinkTori.td C x := by
  have key : ZilberPinkModular.rk C (Set.range y) ≤ ZilberPinkModular.rk C (Set.range x) := by
    show (AlgebraicIndependent.matroid C E').eRk (Set.range y) ≤
      (AlgebraicIndependent.matroid C E).eRk (Set.range x)
    rw [← Set.image_univ, ← Set.image_univ, ← Matroid.eRk_comap, ← Matroid.eRk_comap]
    obtain ⟨I, hI⟩ := ((AlgebraicIndependent.matroid C E').comap y).exists_isBasis' Set.univ
    rw [← hI.encard_eq_eRk]
    have hy := (comap_indep_iff' (C := C) y I).1 hI.indep
    rw [indep_iff_rel] at hy
    have hind : ((AlgebraicIndependent.matroid C E).comap x).Indep I := by
      rw [comap_indep_iff', indep_iff_rel]
      exact fun p hp => hy p (h _ hp)
    exact hind.encard_le_eRk_of_subset (Set.subset_univ I)
  have h2 : ((ZilberPinkTori.td C y : ℕ) : ℕ∞) ≤ ((ZilberPinkTori.td C x : ℕ) : ℕ∞) := by
    rw [coe_trdeg_eq_rank_range, coe_trdeg_eq_rank_range]; exact key
  exact_mod_cast h2

theorem exists_transcendenceBasis_subfamily : ∀ (C E ι : Type) [Field C] [Field E] [Algebra C E] [Fintype ι] (x : ι → E),
    ∃ I : Finset ι, I.card = ZilberPinkTori.td C x ∧ AlgebraicIndependent C (fun i : I => x i) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range fun i : I => x i)) (x i) := by
  intro C E ι _ _ _ _ x
  classical
  obtain ⟨I, hI⟩ := ((AlgebraicIndependent.matroid C E).comap x).exists_isBasis' Set.univ
  have hfin : I.Finite := Set.toFinite I
  rw [← hfin.coe_toFinset] at hI
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · have h1 := hI.encard_eq_eRk
    rw [Matroid.eRk_comap, Set.image_univ, Set.encard_coe_eq_coe_finsetCard] at h1
    have h2 : ((hfin.toFinset.card : ℕ) : ℕ∞) = ((ZilberPinkTori.td C x : ℕ) : ℕ∞) := by
      rw [coe_trdeg_eq_rank_range]; exact h1
    exact_mod_cast h2
  · exact (comap_indep_iff' (C := C) x _).1 hI.indep
  · intro i
    have hi : i ∈ ((AlgebraicIndependent.matroid C E).comap x).closure (hfin.toFinset : Set ι) := by
      rw [hI.closure_eq_closure]
      exact ((AlgebraicIndependent.matroid C E).comap x).subset_closure Set.univ (by simp)
        (Set.mem_univ i)
    rw [Matroid.comap_closure_eq, Set.mem_preimage, ZilberPinkModular.S.R1Rank.mem_closure_iff] at hi
    have hr : (Set.range fun i : hfin.toFinset => x i) = x '' (hfin.toFinset : Set ι) := by
      ext z; simp
    rw [hr]; exact hi

theorem monomial_pw_mem_adjoin {K E ι κ : Type} [Field K] [Field E] [Algebra K E] [Fintype ι]
    (y : ι → E) (b : κ → ι → ℤ) (l : κ) :
    ZilberPinkTori.pw b y l ∈ IntermediateField.adjoin K (Set.range y) := by
  unfold ZilberPinkTori.pw ZilberPinkTori.mn
  exact prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin K (Set.range y) (Set.mem_range_self i)) _

theorem trdeg_sumElim_add_trdeg_pw_le : ∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E]
    [Fintype ι] [Fintype κ] [Fintype π] (p : π → E) (y : ι → E) (b : κ → ι → ℤ),
    (∀ l, ZilberPinkTori.pw b y l ∈ IntermediateField.adjoin C (Set.range p)) →
      ZilberPinkTori.td C (Sum.elim p y) + ZilberPinkTori.td ℚ (ZilberPinkTori.pw b y) ≤ ZilberPinkTori.td C p + ZilberPinkTori.td ℚ y := by
  intro C E ι κ π _ _ _ _ _ _ _ _ p y b hb
  obtain ⟨K1, hK1⟩ : ∃ K : IntermediateField ℚ E,
      K = IntermediateField.adjoin ℚ (Set.range (ZilberPinkTori.pw b y)) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K : IntermediateField C E, K = IntermediateField.adjoin C (Set.range p) :=
    ⟨_, rfl⟩
  have hsub : ∀ a : E, a ∈ K1 → a ∈ K2 := by
    intro a ha
    rw [hK1] at ha
    rw [hK2]
    have hle : (IntermediateField.adjoin ℚ (Set.range (ZilberPinkTori.pw b y)) : Set E) ⊆
        (IntermediateField.adjoin C (Set.range p) : Set E) := by
      rw [IntermediateField.adjoin_subset_adjoin_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨q, rfl⟩
        rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem (IntermediateField.adjoin C (Set.range p)) q
      · rintro _ ⟨l, rfl⟩
        exact hb l
    exact hle ha
  let _i1 : Algebra K1 K2 := RingHom.toAlgebra
    { toFun := fun a => ⟨a.1, hsub a.1 a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have _i2 : IsScalarTower K1 K2 E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc1 := R1c_holds C E (Set.range y) (Set.range p)
  rw [← hK2] at hc1
  have hc2 := R1c_holds ℚ E (Set.range y) (Set.range (ZilberPinkTori.pw b y))
  rw [← hK1] at hc2
  have hb2 := R1b_holds ℚ E (Set.range (ZilberPinkTori.pw b y)) (Set.range y) (by
    rintro _ ⟨l, rfl⟩
    have hm := monomial_pw_mem_adjoin (K := ℚ) y b l
    exact (isAlgebraic_algebraMap (⟨_, hm⟩ : IntermediateField.adjoin ℚ (Set.range y))))
  have hd := R1d_holds K1 K2 E (Set.range y)
  have hfin : ((ZilberPinkTori.td C (Sum.elim p y) : ℕ) : ℕ∞) + ((ZilberPinkTori.td ℚ (ZilberPinkTori.pw b y) : ℕ) : ℕ∞) ≤
      ((ZilberPinkTori.td C p : ℕ) : ℕ∞) + ((ZilberPinkTori.td ℚ y : ℕ) : ℕ∞) := by
    rw [coe_trdeg_eq_rank_range, coe_trdeg_eq_rank_range, coe_trdeg_eq_rank_range, coe_trdeg_eq_rank_range, Set.Sum.elim_range, Set.union_comm, hc1, ← hb2,
      Set.union_comm, hc2]
    calc ZilberPinkModular.rk C (Set.range p) + ZilberPinkModular.rk K2 (Set.range y) + ZilberPinkModular.rk ℚ (Set.range (ZilberPinkTori.pw b y))
        ≤ ZilberPinkModular.rk C (Set.range p) + ZilberPinkModular.rk K1 (Set.range y) + ZilberPinkModular.rk ℚ (Set.range (ZilberPinkTori.pw b y)) := by
          gcongr
      _ = ZilberPinkModular.rk C (Set.range p) + (ZilberPinkModular.rk ℚ (Set.range (ZilberPinkTori.pw b y)) + ZilberPinkModular.rk K1 (Set.range y)) := by
          ring
  exact_mod_cast hfin

theorem exists_int_lift {ι : Type} (G : MvPolynomial ι ℚ) : ∃ N : ℕ, 0 < N ∧
    ∃ G' : MvPolynomial ι ℤ, MvPolynomial.map (Int.castRingHom ℚ) G' = MvPolynomial.C (N : ℚ) * G := by
  classical
  refine ⟨∏ c ∈ G.support, (G.coeff c).den, Finset.prod_pos (fun c _ => (G.coeff c).den_pos), ?_⟩
  have hmem : MvPolynomial.C ((∏ c ∈ G.support, (G.coeff c).den : ℕ) : ℚ) * G ∈
      Set.range (MvPolynomial.map (Int.castRingHom ℚ) : MvPolynomial ι ℤ → MvPolynomial ι ℚ) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro q hq
    obtain ⟨c, hc, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hq
    rw [MvPolynomial.coeff_C_mul]
    by_cases h0 : G.coeff c = 0
    · exact ⟨0, by simp [h0]⟩
    · have hcs : c ∈ G.support := MvPolynomial.mem_support_iff.mpr h0
      obtain ⟨M, hM⟩ := Finset.dvd_prod_of_mem (fun c => (G.coeff c).den) hcs
      refine ⟨(M : ℤ) * (G.coeff c).num, ?_⟩
      rw [hM, eq_intCast]
      push_cast
      rw [← Rat.mul_den_eq_num (G.coeff c)]
      ring
  obtain ⟨G', hG'⟩ := hmem
  exact ⟨G', hG'⟩

theorem rat_relations_iff_of_int_relations_iff {E E' ι : Type} [Field E] [Field E'] [CharZero E] [CharZero E']
    (x : ι → E) (y : ι → E')
    (h : ∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0)
    (G : MvPolynomial ι ℚ) : MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0 := by
  obtain ⟨N, hN, G', hG'⟩ := exists_int_lift G
  have ex : ∀ {F : Type} [Field F] [CharZero F] (z : ι → F),
      MvPolynomial.aeval z G = 0 ↔ MvPolynomial.aeval z G' = 0 := by
    intro F _ _ z
    have e1 : MvPolynomial.aeval z (MvPolynomial.map (Int.castRingHom ℚ) G') =
        MvPolynomial.aeval z G' := by
      rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, MvPolynomial.aeval_map_algebraMap]
    rw [hG', map_mul, MvPolynomial.aeval_C] at e1
    rw [← e1]
    have hN' : (algebraMap ℚ F (N : ℚ)) ≠ 0 := by
      rw [map_natCast]; exact_mod_cast hN.ne'
    constructor
    · intro h0; rw [h0, mul_zero]
    · intro h0; exact (mul_eq_zero.mp h0).resolve_left hN'
  rw [ex x, ex y]
  exact h G'

theorem trdeg_eq_of_same_relations : ∀ (E E' ι κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype ι]
    [Fintype κ] (x : ι → E) (y : ι → E') (b : κ → ι → ℤ),
    (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0) →
      ZilberPinkTori.td ℚ (ZilberPinkTori.pw b x) = ZilberPinkTori.td ℚ (ZilberPinkTori.pw b y) ∧ ZilberPinkTori.td ℚ x = ZilberPinkTori.td ℚ y := by
  intro E E' ι κ _ _ _ _ _ _ x y b h
  have hQ := rat_relations_iff_of_int_relations_iff x y h
  let ax : MvPolynomial ι ℚ →ₐ[ℚ] E := MvPolynomial.aeval x
  let I : Ideal (MvPolynomial ι ℚ) := RingHom.ker ax
  haveI : I.IsPrime := RingHom.ker_isPrime ax
  let fx : (MvPolynomial ι ℚ ⧸ I) →ₐ[ℚ] E := Ideal.kerLiftAlg ax
  have hfx : Function.Injective fx := Ideal.kerLiftAlg_injective ax
  let fy : (MvPolynomial ι ℚ ⧸ I) →ₐ[ℚ] E' := Ideal.Quotient.liftₐ I (MvPolynomial.aeval y)
    (fun a ha => (hQ a).1 (RingHom.mem_ker.mp ha))
  have hfy_mk : ∀ q : MvPolynomial ι ℚ, fy (Ideal.Quotient.mk I q) = MvPolynomial.aeval y q :=
    fun q => rfl
  have hfx_mk : ∀ q : MvPolynomial ι ℚ, fx (Ideal.Quotient.mk I q) = MvPolynomial.aeval x q :=
    fun q => rfl
  have hfy : Function.Injective fy := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [hfy_mk] at hr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr ((hQ q).2 hr))
  let K := FractionRing (MvPolynomial ι ℚ ⧸ I)
  let φx : K →ₐ[ℚ] E := IsFractionRing.liftAlgHom hfx
  let φy : K →ₐ[ℚ] E' := IsFractionRing.liftAlgHom hfy
  let t : ι → K := fun i => algebraMap (MvPolynomial ι ℚ ⧸ I) K (Ideal.Quotient.mk I (MvPolynomial.X i))
  have htx : ∀ i, φx (t i) = x i := by
    intro i
    simp only [φx, t, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact (hfx_mk (MvPolynomial.X i)).trans (MvPolynomial.aeval_X x i)
  have hty : ∀ i, φy (t i) = y i := by
    intro i
    simp only [φy, t, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact (hfy_mk (MvPolynomial.X i)).trans (MvPolynomial.aeval_X y i)
  have transfer : ∀ {ν : Type} (u : ν → K),
      ZilberPinkModular.rk ℚ (Set.range fun l => φx (u l)) = ZilberPinkModular.rk ℚ (Set.range fun l => φy (u l)) := by
    intro ν u
    have hr := ZilberPinkModular.S.R1Rank.R1e_holds ℚ E E' ν (fun l => φx (u l)) (fun l => φy (u l)) (fun G => by
      rw [← MvPolynomial.comp_aeval_apply, ← MvPolynomial.comp_aeval_apply,
        map_eq_zero_iff φx φx.toRingHom.injective, map_eq_zero_iff φy φy.toRingHom.injective])
      Set.univ
    simpa only [Set.image_univ] using hr
  have hpx : ZilberPinkTori.pw b x = fun l => φx (ZilberPinkTori.pw b t l) := by
    funext l; simp only [ZilberPinkTori.pw, ZilberPinkTori.mn, map_prod, map_zpow₀, htx]
  have hpy : ZilberPinkTori.pw b y = fun l => φy (ZilberPinkTori.pw b t l) := by
    funext l; simp only [ZilberPinkTori.pw, ZilberPinkTori.mn, map_prod, map_zpow₀, hty]
  have hx' : x = fun i => φx (t i) := funext fun i => (htx i).symm
  have hy' : y = fun i => φy (t i) := funext fun i => (hty i).symm
  constructor
  · unfold ZilberPinkTori.td; rw [hpx, hpy, transfer]
  · unfold ZilberPinkTori.td; rw [hx', hy', transfer]

theorem B4_holds : ZilberPinkTori.B4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C E E' ι _ _ _ _ _ _ x y h
    exact trdeg_le_of_relation x y h
  · intro E E' ι κ _ _ _ _ _ _ x y b _ _ h
    exact trdeg_eq_of_same_relations E E' ι κ x y b h
  · exact trdeg_sumElim_add_trdeg_pw_le
  · exact exists_transcendenceBasis_subfamily

end

end ZilberPinkTori.P3
