import Gln.Results.Clauses.AutomorphicForms.Eigenforms.GL2Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.SatakeParametersRankTwo
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LatticeQuotientMeasure

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Eigen.Level
open RamanujanSelberg (G Ad Pl finitePlaceEmbedding KO)
open RankTwoForms.Statement (adeleAt InCompletion diagonalGL)
open GeneralLinearForms.MainStatements₂ (FiniteLevel)

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def pr (v : Pl K) : Ad K →+* v.adicCompletion K where
  toFun x := x.2 v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
def infiniteComponent : Ad K →+* InfiniteAdeleRing K where
  toFun x := x.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ad_ext {x y : Ad K} (h : infiniteComponent x = infiniteComponent y) (h' : ∀ v, pr v x = pr v y) : x = y :=
  Prod.ext h (DFunLike.ext _ _ h')
theorem proj_adeleAt_self (v : Pl K) (x : v.adicCompletion K) : pr v (adeleAt v x) = x :=
  RestrictedProduct.single_eq_same (fun w : Pl K => w.adicCompletionIntegers K) v x
theorem proj_adeleAt_of_ne {v w : Pl K} (h : w ≠ v) (x : v.adicCompletion K) : pr w (adeleAt v x) = 0 :=
  RestrictedProduct.single_eq_of_ne (fun w : Pl K => w.adicCompletionIntegers K) x h
theorem infiniteComponent_adeleAt (v : Pl K) (x : v.adicCompletion K) : infiniteComponent (adeleAt v x) = 0 := rfl
theorem at_zero (v : Pl K) : adeleAt v (0 : v.adicCompletion K) = 0 := ad_ext rfl fun w => by
  by_cases h : w = v
  · subst h; rw [proj_adeleAt_self, map_zero]
  · rw [proj_adeleAt_of_ne h, map_zero]
theorem localEmbedding_val_apply (v : Pl K) (x : GL (Fin n) (v.adicCompletion K)) (a b : Fin n) :
    (finitePlaceEmbedding v x).val a b = (1 : Matrix (Fin n) (Fin n) (Ad K)) a b + adeleAt v (x.val a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K)) a b) := rfl

theorem sub_ent {A : Type} [CommRing A] (f : Ad K →+* A) (k : G K n) (a b : Fin n) :
    ((GeneralLinearGroup.map f k).val - 1) a b = f ((k.val - 1) a b) := by
  rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, RamanujanSelberg.UnipotentRadicalParametrization.one_ent]; rfl
theorem map_eq_one {A : Type} [CommRing A] (f : Ad K →+* A) (k : G K n) :
    GeneralLinearGroup.map f k = 1 ↔ ∀ a b, f ((k.val - 1) a b) = 0 := by
  simp only [← sub_ent]
  rw [Units.ext_iff, Units.val_one, ← sub_eq_zero, ← Matrix.ext_iff]; rfl
theorem localEmbedding_sub_one_apply (v : Pl K) (x : GL (Fin n) (v.adicCompletion K)) (a b : Fin n) :
    ((finitePlaceEmbedding v x).val - 1) a b = adeleAt v ((x.val - 1) a b) := by
  rw [Matrix.sub_apply, Matrix.sub_apply, localEmbedding_val_apply, add_sub_cancel_left]
theorem map_same (v : Pl K) (x : GL (Fin n) (v.adicCompletion K)) : GeneralLinearGroup.map (pr v) (finitePlaceEmbedding v x) = x := by
  refine Units.ext (sub_left_injective (b := 1) (Matrix.ext fun a b => ?_))
  show ((GeneralLinearGroup.map (pr v) (finitePlaceEmbedding v x)).val - 1) a b = (x.val - 1) a b
  rw [sub_ent, localEmbedding_sub_one_apply, proj_adeleAt_self]
theorem map_ne {v w : Pl K} (h : w ≠ v) (x : GL (Fin n) (v.adicCompletion K)) : GeneralLinearGroup.map (pr w) (finitePlaceEmbedding v x) = 1 :=
  (map_eq_one _ _).2 fun a b => by rw [localEmbedding_sub_one_apply, proj_adeleAt_of_ne h]
theorem map_inf (v : Pl K) (x : GL (Fin n) (v.adicCompletion K)) : GeneralLinearGroup.map infiniteComponent (finitePlaceEmbedding v x) = 1 :=
  (map_eq_one _ _).2 fun a b => by rw [localEmbedding_sub_one_apply, infiniteComponent_adeleAt]

def boxRadius (p : Finset (Pl K) × ℕ) (v : Pl K) : WithZero (Multiplicative ℤ) := if v ∈ p.1 then WithZero.exp (-(p.2 : ℤ)) else 1
theorem rad_anti {p q : Finset (Pl K) × ℕ} (h : p ≤ q) (v : Pl K) : boxRadius q v ≤ boxRadius p v := by
  have h1 : p.1 ⊆ q.1 := h.1
  have h2 : p.2 ≤ q.2 := h.2
  by_cases a : v ∈ p.1
  · rw [boxRadius, boxRadius, if_pos a, if_pos (h1 a), WithZero.exp_le_exp]; omega
  · by_cases b : v ∈ q.1
    · rw [boxRadius, boxRadius, if_pos b, if_neg a, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    · rw [boxRadius, boxRadius, if_neg a, if_neg b]
theorem rad_le (p : Finset (Pl K) × ℕ) (v : Pl K) : boxRadius p v ≤ 1 := by
  have := rad_anti (p := (∅, 0)) (q := p) ⟨Finset.empty_subset _, Nat.zero_le _⟩ v
  rwa [boxRadius, boxRadius, if_neg (Finset.notMem_empty v), ← boxRadius] at this

theorem ball (v : Pl K) {t : Set (v.adicCompletion K)} (ht : t ∈ 𝓝 0) :
    ∃ m : ℕ, ∀ x : v.adicCompletion K, Valued.v x ≤ WithZero.exp (-(m : ℤ)) → x ∈ t := by
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.1 ht
  obtain ⟨ϖ, hϖ⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective K v (WithZero.exp (-1 : ℤ))
  have h1 : ‖ϖ‖ < 1 := Valued.toNormedField.norm_lt_one_iff.2 (by rw [hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε h1
  refine ⟨m, fun x hx => hs (mem_ball_zero_iff.2 ?_)⟩
  have : ‖x‖ ≤ ‖ϖ ^ m‖ := Valued.toNormedField.norm_le_iff.2 (by rw [map_pow, hϖ, ← WithZero.exp_nsmul]; simpa using hx)
  rw [norm_pow] at this
  exact this.trans_lt hm

theorem box {W : Set (Ad K)} (hW : W ∈ 𝓝 0) :
    ∃ p : Finset (Pl K) × ℕ, ∀ x : Ad K, infiniteComponent x = 0 → (∀ v, Valued.v (pr v x) ≤ boxRadius p v) → x ∈ W := by
  let s : (∀ v : Pl K, (v.adicCompletionIntegers K : Set (v.adicCompletion K))) → Ad K := fun y =>
    (0, RestrictedProduct.structureMap (fun v : Pl K => v.adicCompletion K) (fun v => v.adicCompletionIntegers K) cofinite y)
  have hs : Continuous s := continuous_const.prodMk RestrictedProduct.isEmbedding_structureMap.continuous
  let o : ∀ v : Pl K, (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := fun v => ⟨0, zero_mem _⟩
  have h0 : s o = 0 := ad_ext rfl fun _ => rfl
  have h : s ⁻¹' W ∈ 𝓝 o := hs.continuousAt.preimage_mem_nhds (by rw [h0]; exact hW)
  rw [nhds_pi, Filter.mem_pi] at h
  obtain ⟨I, hI, t, ht, hsub⟩ := h
  have : ∀ v : Pl K, ∃ m : ℕ, ∀ x : (v.adicCompletionIntegers K : Set (v.adicCompletion K)),
      Valued.v x.1 ≤ WithZero.exp (-(m : ℤ)) → x ∈ t v := fun v => by
    obtain ⟨u, hu, hut⟩ := (mem_nhds_subtype _ _ _).1 (ht v)
    obtain ⟨m, hm⟩ := ball v hu
    exact ⟨m, fun x hx => hut (hm _ hx)⟩
  choose m hm using this
  refine ⟨(hI.toFinset, hI.toFinset.sup m), fun x hx hv => ?_⟩
  let y : ∀ v : Pl K, (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := fun v => ⟨pr v x, (hv v).trans (rad_le _ v)⟩
  have e : s y = x := ad_ext hx.symm fun _ => rfl
  rw [← e]
  refine hsub fun v hvI => hm v _ ((hv v).trans ?_)
  have a : v ∈ hI.toFinset := hI.mem_toFinset.2 hvI
  have b := Finset.le_sup (f := m) a
  rw [boxRadius, if_pos a, WithZero.exp_le_exp]
  simpa using b

def Near {v : Pl K} (r : WithZero (Multiplicative ℤ)) (x : GL (Fin n) (v.adicCompletion K)) : Prop :=
  ∀ a b, Valued.v ((x.val - 1) a b) ≤ r ∧ Valued.v ((x⁻¹.val - 1) a b) ≤ r
def PrincipalCongruenceSubgroupOfBox (p : Finset (Pl K) × ℕ) : Set (G K n) :=
  {k | GeneralLinearGroup.map infiniteComponent k = 1 ∧ ∀ v, Near (boxRadius p v) (GeneralLinearGroup.map (pr v) k)}

theorem cong_anti : Antitone (PrincipalCongruenceSubgroupOfBox : Finset (Pl K) × ℕ → Set (G K n)) := fun _ _ h _ hk =>
  ⟨hk.1, fun v a b => ⟨(hk.2 v a b).1.trans (rad_anti h v), (hk.2 v a b).2.trans (rad_anti h v)⟩⟩
theorem cong_inv {p : Finset (Pl K) × ℕ} {k : G K n} (h : k ∈ PrincipalCongruenceSubgroupOfBox p) : k⁻¹ ∈ PrincipalCongruenceSubgroupOfBox p :=
  ⟨by rw [map_inv, h.1, inv_one], fun v a b => by rw [map_inv, inv_inv]; exact (h.2 v a b).symm⟩

theorem tend_val (f : G K n → G K n) (hf : ∀ p, ∀ k ∈ PrincipalCongruenceSubgroupOfBox p, f k ∈ PrincipalCongruenceSubgroupOfBox p) :
    Tendsto (fun k => (f k).val) (⨅ p, 𝓟 (PrincipalCongruenceSubgroupOfBox p)) (𝓝 1) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b W hW => ?_
  obtain ⟨p, hp⟩ := box hW
  refine mem_iInf_of_mem p fun k hk => hp _ ((map_eq_one _ _).1 (hf p k hk).1 a b) fun v => ?_
  have := ((hf p k hk).2 v a b).1
  rwa [sub_ent] at this

theorem cong_sub {U : Set (G K n)} (hU : U ∈ 𝓝 1) : ∃ p, PrincipalCongruenceSubgroupOfBox p ⊆ U := by
  have h : Tendsto (id : G K n → G K n) (⨅ p, 𝓟 (PrincipalCongruenceSubgroupOfBox p)) (𝓝 1) := by
    rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
    exact (tend_val id fun _ _ h => h).prodMk_nhds
      ((MulOpposite.continuous_op.tendsto _).comp (tend_val (fun k => k⁻¹) fun _ _ => cong_inv))
  have hd : Directed (· ≥ ·) fun p : Finset (Pl K) × ℕ => 𝓟 (PrincipalCongruenceSubgroupOfBox p : Set (G K n)) :=
    Antitone.directed_ge fun _ _ h => principal_mono.2 (cong_anti h)
  exact (mem_iInf_of_directed hd U).1 (h hU)

theorem mem_integral_of_near {v : Pl K} {r : WithZero (Multiplicative ℤ)} (hr : r ≤ 1) {x : GL (Fin n) (v.adicCompletion K)} (h : Near r x) : x ∈ KO v n := by
  have one (a b : Fin n) : (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K)) a b ∈ v.adicCompletionIntegers K := by
    rw [Matrix.one_apply]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  have key (y : Matrix (Fin n) (Fin n) (v.adicCompletion K)) (a b : Fin n) (hy : Valued.v ((y - 1) a b) ≤ r) : y a b ∈ v.adicCompletionIntegers K := by
    have : (y - 1) a b ∈ v.adicCompletionIntegers K := hy.trans hr
    have := add_mem this (one a b)
    rwa [Matrix.sub_apply, sub_add_cancel] at this
  exact (RamanujanSelberg.HeckeSumCosetOrbit.mem_integralGeneralLinearAt_iff v).2 fun a b => ⟨key _ a b (h a b).1, key _ a b (h a b).2⟩

theorem drop {φ : G K n → ℂ} {T : Finset (Pl K)} {m : ℕ} {v : Pl K} (hv : ∀ x ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g)
    (h : ∀ k ∈ PrincipalCongruenceSubgroupOfBox (insert v T, m), ∀ g, φ (g * k) = φ g) : ∀ k ∈ PrincipalCongruenceSubgroupOfBox (T, m), ∀ g, φ (g * k) = φ g := fun k hk g => by
  have hx := mem_integral_of_near (rad_le _ v) (hk.2 v)
  set x := GeneralLinearGroup.map (pr v) k with e
  have hc : k * (finitePlaceEmbedding v x)⁻¹ ∈ PrincipalCongruenceSubgroupOfBox (insert v T, m) := by
    refine ⟨by rw [map_mul, map_inv, map_inf, hk.1, inv_one, mul_one], fun w => ?_⟩
    by_cases hw : w = v
    · subst hw
      rw [map_mul, map_inv, map_same, ← e, mul_inv_cancel]
      intro a b; simp
    · rw [map_mul, map_inv, map_ne hw, inv_one, mul_one]
      have : boxRadius (insert v T, m) w = boxRadius (T, m) w := by simp [boxRadius, hw]
      rw [this]; exact hk.2 w
  rw [← h _ hc g, ← hv x hx (g * (k * (finitePlaceEmbedding v x)⁻¹)), mul_assoc, inv_mul_cancel_right]

theorem fixed {φ : G K n → ℂ} (hφ : FiniteLevel φ) (S : Finset (Pl K)) (hS : ∀ v ∉ S, ∀ x ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g) :
    ∃ m, ∀ k ∈ PrincipalCongruenceSubgroupOfBox (S, m), ∀ g, φ (g * k) = φ g := by
  obtain ⟨⟨T, m⟩, hp⟩ := cong_sub hφ
  refine ⟨m, ?_⟩
  have h : ∀ k ∈ PrincipalCongruenceSubgroupOfBox (T ∪ S, m), ∀ g, φ (g * k) = φ g := fun k hk =>
    hp (cong_anti (show (T, m) ≤ (T ∪ S, m) from ⟨Finset.subset_union_left, le_rfl⟩) hk) ((map_eq_one infiniteComponent k).1 hk.1)
  clear hp
  induction T using Finset.induction_on with
  | empty => rwa [Finset.empty_union] at h
  | insert v T _ ih =>
    refine ih ?_
    rw [Finset.insert_union] at h
    by_cases hv : v ∈ S
    · rwa [Finset.insert_eq_of_mem (Finset.mem_union_right T hv)] at h
    · exact drop (hS v hv) h

def lev (S : Finset (Pl K)) (m : ℕ) : Ideal (𝓞 K) := ∏ v ∈ S, v.asIdeal ^ (m + 1)
theorem lev_ne (S : Finset (Pl K)) (m : ℕ) : lev S m ≠ ⊥ :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ v.ne_bot
theorem dvd_lev (S : Finset (Pl K)) (m : ℕ) (v : Pl K) : v.asIdeal ∣ lev S m ↔ v ∈ S := by
  refine ⟨fun h => ?_, fun h => (dvd_pow_self _ m.succ_ne_zero).trans (Finset.dvd_prod_of_mem _ h)⟩
  obtain ⟨w, hw, hd⟩ := (Prime.dvd_finsetProd_iff v.prime _).1 h
  have : w = v := HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd (v.prime.dvd_of_dvd_pow hd)))
  exact this ▸ hw
theorem in_lev {S : Finset (Pl K)} {m : ℕ} {x : Ad K} (h : InCompletion (lev S m) x) (v : Pl K) : Valued.v (pr v x) ≤ boxRadius (S, m) v := by
  obtain ⟨a, ha, hx⟩ := h.2 v
  refine le_trans hx ?_
  rw [boxRadius]; split_ifs with hv
  · exact (v.intValuation_le_pow_iff_mem a m).2
      (Ideal.le_of_dvd ((pow_dvd_pow _ m.le_succ).trans (Finset.dvd_prod_of_mem (fun w : Pl K => w.asIdeal ^ (m + 1)) hv)) ha)
  · exact v.intValuation_le_one a
theorem cong_lev {S : Finset (Pl K)} {m : ℕ} {k : G K n}
    (h : ∀ i j, InCompletion (lev S m) ((k.1 - 1) i j) ∧ InCompletion (lev S m) ((k⁻¹.1 - 1) i j)) : k ∈ PrincipalCongruenceSubgroupOfBox (S, m) :=
  ⟨(map_eq_one _ _).2 fun a b => (h a b).1.1, fun v a b => by
    rw [← map_inv, sub_ent, sub_ent]; exact ⟨in_lev (h a b).1 v, in_lev (h a b).2 v⟩⟩

theorem ev_in {N : Ideal (𝓞 K)} (hN : N ≠ ⊥) : ∀ᶠ x : Ad K in 𝓝 0, x.1 = 0 → InCompletion N x := by
  obtain ⟨a, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  have h1 : algebraMap (𝓞 K) K a ≠ 0 := by simpa using h0
  have ho : IsOpen {y : FiniteAdeleRing (𝓞 K) K | ∀ v : Pl K, y v ∈ v.adicCompletionIntegers K} :=
    RestrictedProduct.isOpen_forall_mem (R := fun v : Pl K => v.adicCompletion K) (A := fun v => v.adicCompletionIntegers K)
      fun v => Valued.isOpen_valuationSubring _
  have hc : Continuous fun x : Ad K => (algebraMap K (Ad K) (algebraMap (𝓞 K) K a)⁻¹ * x).2 :=
    continuous_snd.comp (continuous_const_mul (algebraMap K (Ad K) (algebraMap (𝓞 K) K a)⁻¹))
  have hz : (0 : Ad K) ∈ (fun x : Ad K => (algebraMap K (Ad K) (algebraMap (𝓞 K) K a)⁻¹ * x).2) ⁻¹'
      {y : FiniteAdeleRing (𝓞 K) K | ∀ v : Pl K, y v ∈ v.adicCompletionIntegers K} := fun v => by
    show pr v (_ * 0) ∈ _
    rw [mul_zero, map_zero]; exact zero_mem _
  filter_upwards [(ho.preimage hc).mem_nhds hz] with x hx h
  refine ⟨h, fun v => ⟨a, ha, ?_⟩⟩
  have h2 : Valued.v (pr v (algebraMap K (Ad K) (algebraMap (𝓞 K) K a)⁻¹ * x)) ≤ 1 := hx v
  have h3 : Valued.v (pr v (algebraMap K (Ad K) (algebraMap (𝓞 K) K a))) = v.intValuation a :=
    (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _).trans (v.valuation_of_algebraMap a)
  have h4 : x = algebraMap K (Ad K) (algebraMap (𝓞 K) K a) * (algebraMap K (Ad K) (algebraMap (𝓞 K) K a)⁻¹ * x) := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ h1, map_one, one_mul]
  show Valued.v (pr v x) ≤ _
  rw [h4, map_mul, map_mul, h3]
  exact mul_le_of_le_one_right' h2

theorem finiteLevel (f : RankTwoForms.Statement.Eigenform K) : FiniteLevel (n := 2) f.φ := by
  have t (u : G K 2 → G K 2) (hu : Continuous u) (h1 : u 1 = 1) :
      ∀ᶠ y : G K 2 in 𝓝 1, ∀ a b, (((u y).val - 1) a b).1 = 0 → InCompletion f.level (((u y).val - 1) a b) :=
    eventually_all.2 fun a => eventually_all.2 fun b => by
      have hc : Continuous fun y : G K 2 => ((u y).val - 1) a b := ((Units.continuous_val.comp hu).sub continuous_const).matrix_elem a b
      exact (hc.tendsto' 1 0 (by simp [h1])).eventually (ev_in f.level_ne_bot)
  filter_upwards [t id continuous_id rfl, t (fun y => y⁻¹) continuous_inv inv_one] with y h h' hy g
  have e : GeneralLinearGroup.map infiniteComponent y⁻¹ = 1 := by rw [map_inv, (map_eq_one infiniteComponent y).2 hy, inv_one]
  exact f.right g y fun a b => ⟨h a b (hy a b), h' a b ((map_eq_one infiniteComponent _).1 e a b)⟩

end MainClauses.ArithmeticGeometry.Eigen.Level
