import Gln.PadicHodgeTheory.PeriodRings.TiltPeriodRing

open WittVector NNReal Filter Topology Polynomial
noncomputable section
namespace PeriodRingTheory

theorem exists_window {k F : Type} [CommRing k] [Nontrivial k] [Field F] [Algebra k F] {D : k[X]}
    (hD : D.Monic) (q Λ : ℕ) {s : ℤ → ℚ} (hs : ∀ i, s (i + q) = s i + 1)
    (h0 : ∀ i : ℕ, 0 ≤ s i) (hΛ : ∀ i, 0 ≤ s i → 0 ≤ Λ + i) (f : k[X]) :
    ∃ (b : ℤ →₀ k) (z : k[X]), (∀ i ∈ b.support, 0 ≤ s i ∧ s i < D.natDegree) ∧ ∀ y : F, y ≠ 0 →
      y ^ Λ * (aeval y f - Finsupp.linearCombination k (y ^ ·) b) = aeval (y ^ q) D * aeval y z := by
  have hs' (i : ℤ) (u : ℕ) : s (i + q * u) = s i + u := by
    induction u with
    | zero => simp
    | succ u ih => rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, hs, ih, Nat.cast_succ, add_assoc]
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨b, z, hb, h⟩ := hf
    obtain ⟨b', z', hb', h'⟩ := hg
    refine ⟨b + b', z + z', fun i hi => ?_, fun y hy => ?_⟩
    · exact (Finset.mem_union.1 (Finsupp.support_add hi)).elim (hb i) (hb' i)
    · simp only [map_add]
      linear_combination h y hy + h' y hy
  | monomial i c =>
    obtain ⟨i0, hi⟩ : ∃ i0 : ℤ, i = i0 + q * ⌊s i⌋₊ := ⟨_, (sub_add_cancel _ _).symm⟩
    have e : s i = s i0 + ⌊s i⌋₊ := by rw [← hs', ← hi]
    have h1 : 0 ≤ s i0 := by linarith [Nat.floor_le (h0 i)]
    have h2 : s i0 < 1 := by linarith [Nat.lt_floor_add_one (s i)]
    obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le (hΛ _ h1)
    generalize ⌊s i⌋₊ = t at hi
    refine ⟨∑ u ∈ (X ^ t %ₘ D).support, .single (i0 + q * u) (c * (X ^ t %ₘ D).coeff u),
      monomial w c * expand k q (X ^ t /ₘ D), fun j hj => ?_, fun y hy => ?_⟩
    · obtain ⟨u, hu, hj⟩ := Finsupp.mem_support_finsetSum _ hj
      have : u + 1 ≤ D.natDegree := by
        have := (le_degree_of_ne_zero (mem_support_iff.1 hu)).trans_lt (degree_modByMonic_lt _ hD)
        rwa [degree_eq_natDegree hD.ne_zero, Nat.cast_lt] at this
      have : (u : ℚ) + 1 ≤ D.natDegree := by exact_mod_cast this
      rw [((Finsupp.mem_support_single ..).1 hj).1, hs']
      exact ⟨by positivity, by linarith⟩
    · have h3 := congrArg (aeval (y ^ q)) (modByMonic_add_div (X ^ t) D)
      have h4 : y ^ w = y ^ Λ * y ^ i0 := by rw [← zpow_natCast, ← hw, zpow_add₀ hy, zpow_natCast]
      have h5 (u : ℕ) : y ^ (i0 + q * u) = y ^ i0 * (y ^ q) ^ u := by
        rw [zpow_add₀ hy, ← pow_mul, ← zpow_natCast, Nat.cast_mul]
      rw [map_add, aeval_def, eval₂_eq_sum, sum_def] at h3
      simp only [map_sum, Finsupp.linearCombination_single, h5, map_mul, aeval_monomial, map_pow,
        aeval_X, expand_aeval, Algebra.smul_def, mul_mul_mul_comm _ _ (y ^ i0), ← Finset.mul_sum]
        at h3 ⊢
      rw [← zpow_natCast y i, hi, h5, h4, ← h3]
      ring

theorem exists_hensel {k : Type} [CommRing k] {E : k[X]} (h : E.Separable) (m : ℕ) :
    ∃ (f : k[X]) (n : ℕ), E ^ m ∣ (X - f) ^ n ∧ E ^ m ∣ E.comp f := by
  obtain ⟨a, b, hab⟩ := h
  have h1 : IsNilpotent (aeval (AdjoinRoot.root (E ^ m)) E) :=
    ⟨m, by rw [← map_pow, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]⟩
  have h2 := ((Commute.all (aeval (AdjoinRoot.root (E ^ m)) a) _).isNilpotent_mul_left
    h1).isUnit_one_sub
  rw [← map_mul, ← map_one (aeval (R := k) (AdjoinRoot.root (E ^ m))), ← map_sub, ← hab, add_sub_cancel_left, map_mul] at h2
  obtain ⟨r, ⟨⟨n, hn⟩, hr⟩, -⟩ :=
    existsUnique_nilpotent_sub_and_aeval_eq_zero h1 (isUnit_of_mul_isUnit_right h2)
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
  refine ⟨f, n, AdjoinRoot.mk_eq_zero.1 (by simpa using hn), AdjoinRoot.mk_eq_zero.1 ?_⟩
  rwa [← AdjoinRoot.aeval_eq, aeval_comp, AdjoinRoot.aeval_eq]

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))]
  {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C]
  {G : Type} [Group G] [MulSemiringAction G R] [MulSemiringAction G C] [IsAct G R C]

local notation "B" => BB p R C

def jj (j : ℕ) : B →+* DeRhamPeriodRingPlus₂ p R := (jB p R C).comp (fr ^ j)

theorem jj_eq_toDeRham_frobenius_iterate (j : ℕ) (x : B) : jj j x = jB p R C (fr^[j] x) := by simp [jj]

theorem frobenius_iterate_map_tiltRoot (j : ℕ) (a : Ainf p R) :
    fr^[j] (ιb p R C (WittVector.map (rt j) a)) = ιb p R C a := by
  induction j with
  | zero => congr 1
  | succ j ih =>
    rw [Function.iterate_succ_apply, fr_ιB, ← ih]
    congr 2
    ext n
    simp [tiltRoot_succ_pow₂]

theorem jj_map_root_eq_iota (j : ℕ) (a : Ainf p R) :
    jj j (ιb p R C (WittVector.map (rt j) a)) = iota p R a := by rw [jj_eq_toDeRham_frobenius_iterate, frobenius_iterate_map_tiltRoot, toDeRham_apply_Ainf]

theorem jj_smul_eq_actP (j : ℕ) (g : G) (x : B) : jj j (g • x) = deRhamPlusAction p R g (jj j x) := by
  rw [jj_eq_toDeRham_frobenius_iterate, jj_eq_toDeRham_frobenius_iterate, ← toDeRham_smul₂,
    Function.Commute.iterate_left (f := fr) (g := (g • ·)) (fr_smul g) j x]

theorem map_tiltRoot_pow_dvd_of_mem_fil {ξ : Ainf p R} (h : kerTheta p R = Ideal.span {ξ}) {x : B} {j m : ℕ}
    (hx : jj j x ∈ fil p R m) : ιb p R C (WittVector.map (rt j) ξ) ^ m ∣ x := by
  refine (isClosed_dvd _).closure_subset <| Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := _root_.exists_pow_lt_of_lt_one hε (norm_p_tiltCompletion_lt_one : ‖(p : B)‖ < 1)
  obtain ⟨l, z, a, ha, hz⟩ := exists_pow_mul_near x (k + m)
  obtain ⟨a, rfl⟩ := WittVector.map_surjective (rt j)
    (fun s => ⟨s ^ p ^ j, by rw [map_pow, tiltRoot_pow₃]⟩) a
  obtain ⟨b, hb⟩ := toDeRham_mem_lat_of_norm_le m ((norm_fr_iterate_le j _).trans hz)
  have h1 : a + p ^ (l + k) * b ∈ kerTheta p R ^ m := by
    rw [← iota_mem_fil C]
    convert Ideal.mul_mem_left _ ((p : DeRhamPeriodRingPlus₂ p R) ^ l) (sub_mem hx hb) using 1
    have := congrArg (jj j) ha
    simp only [← jj_eq_toDeRham_frobenius_iterate, map_add, map_mul, map_pow, map_natCast, map_sub, jj_map_root_eq_iota] at this ⊢
    rw [← this]
    ring
  rw [h, Ideal.span_singleton_pow] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h1
  obtain ⟨u, hu⟩ := ((isUnit_p_gaussCompletion p (exists_tiltValuation p R C).choose_spec.1 (rad p R C)).pow l).exists_left_inv
  have e := congrArg (fun a => ιb p R C (WittVector.map (rt j) a)) hc
  simp only [map_add, map_mul, map_pow, map_natCast, ← ha] at e
  refine ⟨z + p ^ k * ιb p R C (WittVector.map (rt j) b),
    ⟨u * ιb p R C (WittVector.map (rt j) c), ?_⟩, lt_of_le_of_lt ?_ hk⟩
  · linear_combination u * e - (z + p ^ k * ιb p R C (WittVector.map (rt j) b)) * hu
  rw [dist_eq_norm, ← sub_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hz.trans ?_) ?_)
  · exact pow_le_pow_of_le_one (norm_nonneg _) norm_p_tiltCompletion_lt_one.le (k.le_add_right m)
  · rw [norm_neg, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (norm_ιb_le _)

theorem tiltRoot_add_pow₂ (n k : ℕ) (x : PreTilt R p) : rt (n + k) x ^ p ^ k = rt n x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ← add_assoc, tiltRoot_succ_pow₂, ih]

variable (C) in
abbrev TT (x : PreTilt R p) (n : ℕ) : B := ιb p R C (teichmuller p (rt n x))

theorem TT_pow (x : PreTilt R p) {n n' : ℕ} (h : n ≤ n') :
    TT C x n' ^ p ^ (n' - n) = TT C x n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← map_pow, ← map_pow, Nat.add_sub_cancel_left, tiltRoot_add_pow₂]

theorem smul_TT (g : G) {ϖ η : PreTilt R p} (h : g • ϖ = η * ϖ) (n : ℕ) :
    g • TT C ϖ n = TT C η n * TT C ϖ n := by
  rw [smul_ιb, WittVector.map_teichmuller, ← map_mul, ← map_mul, ← map_mul, ← h]
  congr 2
  apply (iterateFrobeniusEquiv _ p n).injective
  rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, ← map_pow, tiltRoot_pow₃, tiltRoot_pow₃]
  rfl

abbrev TeichmullerRootAlgebra (k : Subring B) (x : PreTilt R p) (n : ℕ) : Subalgebra k B :=
  Algebra.adjoin _ {TT C x n}

structure Pts (k : Subring B) (ϖ : PreTilt R p) (E : (Ainf p R)[X]) : Prop where
  field : IsField k
  bij : Set.BijOn fr (k : Set B) k
  val : ∀ x ∈ k, x ≠ 0 → ∃ n : ℤ, ‖thetaP p R C (jB p R C x)‖ = ‖(p : C)‖ ^ n
  monic : E.Monic
  coeff : ∀ i, ιb p R C (E.coeff i) ∈ k
  norm : ‖sharp p R C ϖ‖ ^ E.natDegree = ‖(p : C)‖
  ker : kerTheta p R = Ideal.span {E.eval (teichmuller p ϖ)}

variable {k : Subring (BB p R C)} {ϖ : PreTilt R p} {E : (Ainf p R)[X]} (hK : Pts k ϖ E)

include hK

theorem Pts.exists_PT {n n' j : ℕ} (h : n + j ≤ n') {x : B} (hx : x ∈ TeichmullerRootAlgebra k ϖ n) :
    ∃ y ∈ TeichmullerRootAlgebra k ϖ n', fr^[j] y = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    refine ⟨_, pow_mem (Algebra.self_mem_adjoin_singleton _ _) (p ^ (n' - (n + j))), ?_⟩
    rw [TT_pow _ h, fr_iterate_teich, tiltRoot_add_pow₂, hx]
  | algebraMap x =>
    obtain ⟨y, hy, e⟩ := (hK.bij.iterate j).surjOn x.2
    exact ⟨y, algebraMap_mem _ (⟨y, hy⟩ : k), e⟩
  | add _ _ _ _ h h' =>
    obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨y', hy', rfl⟩ := h'
    exact ⟨_, add_mem hy hy', iterate_map_add ..⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨y', hy', rfl⟩ := h'
    exact ⟨_, mul_mem hy hy', iterate_map_mul ..⟩

theorem Pts.mono {n n' : ℕ} (h : n ≤ n') : TeichmullerRootAlgebra k ϖ n ≤ TeichmullerRootAlgebra k ϖ n' := fun _ hx =>
  let ⟨_, hy, e⟩ := hK.exists_PT (j := 0) h hx
  e ▸ hy

theorem Pts.exists_poly {j r : ℕ} (h : j ≤ r) : ∃ F : k[X], F.Monic ∧
    F.natDegree = E.natDegree * p ^ (r - j) ∧
      aeval (TT C ϖ r) F = ιb p R C (WittVector.map (rt j) (E.eval (teichmuller p ϖ))) := by
  have hm := hK.monic.map ((ιb p R C).comp (WittVector.map (rt j)))
  obtain ⟨F, e, hd, hF⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap k B)
    ((lifts_iff_coeff_lifts _).2 fun i => by
      obtain ⟨y, hy, e⟩ := (hK.bij.iterate j).surjOn (hK.coeff i)
      exact ⟨⟨y, hy⟩, fr_injective.iterate j (e.trans (by rw [coeff_map]; exact (frobenius_iterate_map_tiltRoot ..).symm))⟩) hm
  refine ⟨expand _ (p ^ (r - j)) F, hF.expand (pow_pos (Fact.out : p.Prime).pos _), ?_, ?_⟩
  · rw [natDegree_expand, hd, hK.monic.natDegree_map]
  · rw [expand_aeval, TT_pow _ h, ← eval_map_algebraMap, e, TT, ← WittVector.map_teichmuller]
    exact eval_map_apply ((ιb p R C).comp (WittVector.map (rt j))) _

theorem Pts.jj_mem_fil_iff_pow_dvd (j m : ℕ) {x : B} : jj j x ∈ fil p R m ↔
    ιb p R C (WittVector.map (rt j) (E.eval (teichmuller p ϖ))) ^ m ∣ x := by
  refine ⟨map_tiltRoot_pow_dvd_of_mem_fil hK.ker, fun h => ?_⟩
  rw [fil_eq_span C hK.ker, Ideal.mem_span_singleton, ← jj_map_root_eq_iota (C := C) j, ← map_pow]
  exact map_dvd _ h

theorem Pts.isMaximal {j r : ℕ} (h : j ≤ r) :
    ((fil p R 1).comap ((jj j).comp (aeval (R := k) (TT C ϖ r)).toRingHom)).IsMaximal := by
  letI := hK.field.toField
  have hp : (fil p R 1).IsPrime := (exists_thetaP p R C).choose_spec.2 ▸ RingHom.ker_isPrime _
  obtain ⟨F, hF, -, e⟩ := hK.exists_poly h
  refine IsPrime.to_maximal_ideal fun h => hF.ne_zero (h.le ?_)
  exact (hK.jj_mem_fil_iff_pow_dvd j 1).2 (by simp [e])

theorem Pts.exists_idem (m r : ℕ) : ∃ e : Fin r → B, (∀ j, e j ∈ TeichmullerRootAlgebra k ϖ r) ∧
    ∀ (u : Fin r → B) (i : Fin r), jj i (∑ j, e j * u j) - jj i (u i) ∈ fil p R m := by
  let ψ (i : Fin r) : k[X] →+* DeRhamPeriodRingPlus₂ p R := (jj i).comp (aeval (TT C ϖ r)).toRingHom
  have hm (i : Fin r) : ((fil p R 1).comap (ψ i)).IsMaximal := hK.isMaximal i.2.le
  have h2 (i j) (h : i < j) : IsCoprime ((fil p R m).comap (ψ i)) ((fil p R m).comap (ψ j)) := by
    have : (fil p R 1).comap (ψ i) ≠ (fil p R 1).comap (ψ j) := fun e => by
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt h
      obtain ⟨F, -, -, hF⟩ := hK.exists_poly i.2.le
      have h3 : jj j (aeval (TT C ϖ r) F) ∈ fil p R 1 :=
        e.le (show F ∈ _ from (hK.jj_mem_fil_iff_pow_dvd i 1).2 (by simp [hF]))
      rw [hF, jj_eq_toDeRham_frobenius_iterate, hl, add_assoc, add_comm, Function.iterate_add_apply, frobenius_iterate_map_tiltRoot,
        Function.iterate_succ_apply, fr_ιB, ← jj_eq_toDeRham_frobenius_iterate, mem_fil_one (C := C)] at h3
      exact (((isUnit_fr_xi hK.ker).map _).map _).ne_zero h3
    have := (Ideal.isCoprime_of_isMaximal this).pow (m := m) (n := m)
    rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff] at this ⊢
    rw [fil_eq_pow C]
    exact this.trans (sup_le_sup (Ideal.le_comap_pow ..) (Ideal.le_comap_pow ..))
  choose f hf using fun j => Ideal.exists_forall_sub_mem_ideal
    (I := fun i => (fil p R m).comap (ψ i))
    (fun i j h => h.lt_or_gt.elim (h2 i j) fun h => (h2 j i h).symm) (Pi.single j 1)
  refine ⟨fun j => aeval _ (f j), fun j => aeval_mem_adjoin_singleton _ _, fun u i => ?_⟩
  convert sum_mem fun j (_ : j ∈ Finset.univ) =>
    Ideal.mul_mem_right (jj i (u j)) _ (Ideal.mem_comap.1 (hf j i))
  simp [ψ, sub_mul, Pi.single_apply, apply_ite (jj i), apply_ite (aeval (R := k) (TT C ϖ r))]

theorem Pts.prod_dvd {m r : ℕ} {w : B} :
    ∏ j : Fin r, ιb p R C (WittVector.map (rt j) (E.eval (teichmuller p ϖ))) ^ m ∣ w ↔
      ∀ j : Fin r, jj j w ∈ fil p R m := by
  simp only [hK.jj_mem_fil_iff_pow_dvd]
  refine ⟨fun h j => (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans h,
    fun h => Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) fun j _ => h j⟩
  obtain ⟨e, -, he⟩ := hK.exists_idem m r
  simp only [← map_sub, hK.jj_mem_fil_iff_pow_dvd] at he
  obtain ⟨a, ha⟩ := he (Pi.single j 1) i
  obtain ⟨b, hb⟩ := he (Pi.single j 1) j
  rw [Pi.single_eq_of_ne hij] at ha
  rw [Pi.single_eq_same] at hb
  exact ⟨a, -b, by linear_combination hb - ha⟩

theorem Pts.indep {c : Fin E.natDegree → B} (hc : ∀ i, c i ∈ k)
    (h : ∑ i, thetaP p R C (jB p R C (c i)) * sharp p R C ϖ ^ (i : ℕ) = 0) (i) : c i = 0 := by
  classical
  have hp := norm_p_pos p C
  have h0 : ‖sharp p R C ϖ‖ ≠ 0 := fun h => hp.ne' (by rw [← hK.norm, h, zero_pow i.pos.ne'])
  have h1 : ‖sharp p R C ϖ‖ ≠ 1 := fun h => (IsC.norm_p R).ne (by rw [← hK.norm, h, one_pow])
  have key (i) (hi : c i ≠ 0) : ∃ n : ℤ, ‖thetaP p R C (jB p R C (c i)) * sharp p R C ϖ ^ (i : ℕ)‖ =
      ‖sharp p R C ϖ‖ ^ (i + E.natDegree * n) := by
    obtain ⟨n, hn⟩ := hK.val _ (hc i) hi
    exact ⟨n, by rw [norm_mul, hn, ← hK.norm, zpow_add₀ h0, zpow_mul, mul_comm]; simp⟩
  by_contra hi
  have := IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne (s := {j | c j ≠ 0}) ⟨i, by simpa⟩
    (f := fun i => thetaP p R C (jB p R C (c i)) * sharp p R C ϖ ^ (i : ℕ)) fun i hi j hj hij e => by
      obtain ⟨n, hn⟩ := key i (by simpa using hi)
      obtain ⟨n', hn'⟩ := key j (by simpa using hj)
      have := congrArg (· % (E.natDegree : ℤ))
        (zpow_right_injective₀ ((norm_nonneg _).lt_of_ne' h0) h1 (hn.symm.trans (e.trans hn')))
      simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt i.2,
        Nat.mod_eq_of_lt j.2] at this
      exact hij (Fin.ext (Nat.cast_injective this))
  rw [Finset.sum_filter_of_ne (p := (c · ≠ 0)) fun i _ hi h => hi (by simp [h]), h,
    norm_zero] at this
  obtain ⟨n, hn⟩ := key i hi
  exact (hn ▸ (Finset.le_sup' _ (by simpa)).trans this.ge).not_gt (by positivity)

theorem Pts.exists_lift (m : ℕ) : ∃ π ∈ TeichmullerRootAlgebra k ϖ 0, ∃ v ∈ TeichmullerRootAlgebra k ϖ 0,
    thetaP p R C (jB p R C π) = sharp p R C ϖ ∧ jB p R C (v * TT C ϖ 0 - 1) ∈ fil p R (m + 1) ∧
      ∀ g : G, (∀ x ∈ k, g • x = x) → g • sharp p R C ϖ = sharp p R C ϖ →
        jB p R C (g • π - π) ∈ fil p R (m + 1) := by
  obtain ⟨F, hF, hd, hξ⟩ := hK.exists_poly (le_refl 0)
  let θ := (thetaP p R C).comp (jB p R C)
  have hθ (x) : θ (TT C x 0) = sharp p R C x := by simp [θ, toDeRham_apply_Ainf, rt, sharp_def]
  have hF0 : θ (aeval (TT C ϖ 0) F) = 0 := mem_fil_one.1 ((hK.jj_mem_fil_iff_pow_dvd 0 1).2 (by simp [hξ]))
  have he : E.natDegree ≠ 0 := fun h => (IsC.norm_p R).ne (by rw [← hK.norm, h, pow_zero])
  have : CharZero B := θ.charZero
  have h0 (f : k[X]) (hf : f.natDegree < F.natDegree) (h : θ (aeval (TT C ϖ 0) f) = 0) : f = 0 := by
    rw [hd, tsub_self, pow_zero, mul_one] at hf
    rw [aeval_eq_sum_range' hf, Finset.sum_range] at h
    exact leadingCoeff_eq_zero.1 (Subtype.ext (hK.indep (fun i => (f.coeff i).2)
      (by simpa [Subring.smul_def, ← hθ, θ] using h) ⟨_, hf⟩))
  have hd0 : F.natDegree ≠ 0 := by simpa [hd]
  have hco (f : k[X]) (h : θ (aeval (TT C ϖ 0) f) ≠ 0) : IsCoprime F f := by
    obtain ⟨a, b, hb, e⟩ := (hK.isMaximal (le_refl 0)).exists_inv (x := f) (mt mem_fil_one.1 h)
    have := congrArg (fun f => θ (aeval (TT C ϖ 0) f)) (modByMonic_add_div b F)
    simp only [map_add, map_mul, hF0, zero_mul, add_zero] at this
    obtain ⟨c, rfl⟩ := (modByMonic_eq_zero_iff_dvd hF).1 (h0 _ (natDegree_modByMonic_lt _ hF
      fun h => hd0 (by simp [h])) (this.trans (mem_fil_one.1 hb)))
    exact ⟨c, a, by linear_combination e⟩
  have hs : F.Separable := hco _ fun h =>
    hd0 (derivative_eq_zero.1 (h0 _ (natDegree_derivative_lt hd0) h))
  obtain ⟨f, n, hn, hf⟩ := exists_hensel hs (m + 1)
  obtain ⟨a, ν, hν⟩ := (hco X fun h => (norm_p_pos p C).ne' (by
    rw [← hK.norm, ← hθ, ← aeval_X (R := k) (TT C ϖ 0), h, norm_zero, zero_pow he])).pow_left
      (m := m + 1)
  let J := (fil p R (m + 1)).comap (jB p R C)
  have hJ (f : k[X]) (h : F ^ (m + 1) ∣ f) : aeval (TT C ϖ 0) f ∈ J :=
    (hK.jj_mem_fil_iff_pow_dvd 0 _).2 (by simpa [hξ] using map_dvd (aeval (TT C ϖ 0)) h)
  have hJθ (x) (h : x ∈ J) : θ x = 0 := mem_fil_one.1 (fil_anti (by simp) h)
  have hnil (x) (h : θ x = 0) : IsNilpotent (Ideal.Quotient.mkₐ k J x) :=
    ⟨m + 1, Ideal.Quotient.eq_zero_iff_mem.2
      (by simpa [J] using pow_mem_fil C (mem_fil_one.2 h) (m + 1))⟩
  replace hn := hJθ _ (hJ _ hn)
  replace hf := hJ _ hf
  replace hν := hJ (ν * X - 1) ⟨-a, by linear_combination hν⟩
  simp only [map_pow, map_sub, map_mul, aeval_X, map_one, aeval_comp, hθ] at hn hf hν
  set π := aeval (TT C ϖ 0) f
  have hθπ : θ π = sharp p R C ϖ := (sub_eq_zero.1 (eq_zero_of_pow_eq_zero hn)).symm
  refine ⟨π, aeval_mem_adjoin_singleton _ _, _, aeval_mem_adjoin_singleton _ _, hθπ, hν,
    fun g hg hη => ?_⟩
  let γ : B →ₐ[k] B := { MulSemiringAction.toRingHom G B g with commutes' x := hg x x.2 }
  obtain ⟨a, b, e⟩ := hs
  have h3 := (hnil (aeval (TT C ϖ 0) (a * F)) (by simp [hF0])).isUnit_one_sub
  rw [← aeval_algHom_apply, ← map_one (aeval (R := k) (Ideal.Quotient.mkₐ k J (TT C ϖ 0))),
    ← map_sub, ← e, add_sub_cancel_left, map_mul] at h3
  refine (Ideal.Quotient.eq (I := J)).1 ((existsUnique_nilpotent_sub_and_aeval_eq_zero
    (by rw [aeval_algHom_apply]; exact hnil _ hF0) (isUnit_of_mul_isUnit_right h3)).unique
    (y₁ := Ideal.Quotient.mkₐ k J (γ π)) (y₂ := Ideal.Quotient.mkₐ k J π)
    ⟨hnil (_ - _) ?_, ?_⟩ ⟨hnil (_ - _) (by rw [map_sub, hθ, hθπ, sub_self]), ?_⟩)
  · have : θ (γ π) = g • θ π := (congrArg _ (toDeRham_smul₂ g π)).trans (theta_deRhamPlusAction ..)
    rw [map_sub, hθ, this, hθπ, hη, sub_self]
  · rw [aeval_algHom_apply, aeval_algHom_apply]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (?_ : jB p R C (g • aeval π F) ∈ fil p R _)
    rw [toDeRham_smul₂]
    exact deRhamPlusAction_mem_fil g hf
  · rw [aeval_algHom_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hf

theorem Pts.exists_log (m : ℕ) : ∃ π ∈ TeichmullerRootAlgebra k ϖ 0, ∃ l ∈ TeichmullerRootAlgebra k ϖ 0,
    thetaP p R C (jB p R C π) = sharp p R C ϖ ∧ ∀ (g : G) η, (∀ x ∈ k, g • x = x) →
      g • ϖ = η * ϖ → sharp p R C η = 1 → jB p R C (g • π - π) ∈ fil p R (m + 1) ∧
        jB p R C (g • l - l - lg p R C η) ∈ fil p R (m + 1) := by
  obtain ⟨π, hπ, v, hv, hθ, hν, h2⟩ := hK.exists_lift (G := G) m
  have : CharZero B := ((thetaP p R C).comp (jB p R C)).charZero
  obtain ⟨l, hl, -⟩ := (existsUnique_isLog C (jB p R C (π * v))).1 (by
    simpa [mem_fil_one (C := C), hθ, toDeRham_apply_Ainf, rt, sharp_def, mul_comm] using fil_anti m.succ_pos hν)
  have hq : (jB p R C).comp (padicToTiltCompletion p R C) = qp p R := RingHom.ext (exists_padicToTiltCompletion p R C).choose_spec.2.1
  refine ⟨π, hπ, -logSum (padicToTiltCompletion p R C) m (π * v - 1), neg_mem (sum_mem fun n _ => mul_mem ?_
    (pow_mem (sub_mem (mul_mem hπ hv) (one_mem _)) _)), hθ, fun g η hg hη h1 => ?_⟩
  · obtain ⟨y, hy⟩ := hK.field.mul_inv_cancel (Nat.cast_add_one_ne_zero n)
    convert algebraMap_mem (TeichmullerRootAlgebra k ϖ 0) ((-1) ^ n * y)
    have h := congrArg (padicToTiltCompletion p R C) (div_mul_cancel₀ ((-1) ^ n) (Nat.cast_add_one_ne_zero n))
    have hy := congrArg (algebraMap k B) hy
    simp only [map_mul, map_add, map_natCast, map_one, map_pow, map_neg] at h hy ⊢
    linear_combination algebraMap k B y * h - padicToTiltCompletion p R C ((-1) ^ n / (n + 1)) * hy
  replace h2 := h2 g hg (by rw [← sharp_smul, hη, map_mul, h1, one_mul])
  have h3 : jB p R C (g • (π * v) * TT C η 0) - 1 - (jB p R C (π * v) - 1) ∈ fil p R (m + 1) := by
    convert sub_mem (add_mem (Ideal.mul_mem_left _ (jB p R C (g • v * TT C η 0)) h2)
      (Ideal.mul_mem_left _ (jB p R C (π * v)) (deRhamPlusAction_mem_fil g hν)))
      (Ideal.mul_mem_left _ (jB p R C (π * g • v * TT C η 0)) hν) using 1
    rw [← toDeRham_smul₂]
    simp only [smul_sub, smul_mul', smul_TT g hη, smul_one, map_sub (jB p R C),
      map_mul (jB p R C), map_one]
    ring
  have h4 := isLog_iff.1 ((hl.act C g).mul C (isLog_teichmullerLog h1)) m
  have h5 := deRhamPlusAction_mem_fil g (isLog_iff.1 hl m)
  have h6 := congrArg (logSum ((Ideal.Quotient.mk _).comp (qp p R)) m) (Ideal.Quotient.eq.2 h3)
  rw [← map_logSum, ← map_logSum, Ideal.Quotient.eq] at h6
  refine ⟨h2, ?_⟩
  convert sub_mem (sub_mem h5 h4) h6 using 1
  simp only [map_sub, map_neg, toDeRham_smul₂, map_logSum (padicToTiltCompletion p R C), hq, map_one,
    map_mul _ (g • (π * v)), toDeRham_apply_Ainf, show rt 0 η = η from rfl]
  ring

theorem Pts.exists_inv (m : ℕ) {r n : ℕ} (hn : r ≤ n) (i0 : Fin E.natDegree × Fin r)
    (h0 : (i0.1 : ℕ) = 0) : ∃ X : Fin E.natDegree × Fin r → B, (∀ i, X i ∈ TeichmullerRootAlgebra k ϖ n) ∧
      (∀ (g : G) η, (∀ x ∈ k, g • x = x) → g • ϖ = η * ϖ → sharp p R C η = 1 → ∀ i (j : Fin r),
        jj j (g • X i - X i + (if i = i0 then 1 else 0) * lg p R C η) ∈ fil p R (m + 1)) ∧
      ∀ (c : Fin E.natDegree × Fin r → k) (κ : k), c i0 = 0 →
        (∀ j : Fin r, jj j (∑ i, (c i : B) * X i - (κ : B)) ∈ fil p R 1) → ∀ i, c i = 0 := by
  obtain ⟨π, hπ, l, hl, hθ, h⟩ := hK.exists_log (G := G) m
  obtain ⟨e, he, hu⟩ := hK.exists_idem (m + 1) r
  choose u hu1 hu2 using fun (i : Fin E.natDegree × Fin r) (j : Fin r) =>
    hK.exists_PT (n := 0) (n' := n) (j := j) (by omega) (x := (if i.2 = j then 1 else 0) * π ^ (i.1 : ℕ) -
      (if i = i0 then 1 else 0) * p ^ (j : ℕ) * l)
      (sub_mem (mul_mem (by split_ifs <;> simp) (pow_mem hπ _))
        (mul_mem (mul_mem (by split_ifs <;> simp) (pow_mem (natCast_mem _ p) _)) hl))
  obtain ⟨X, hX⟩ : ∃ X : _ → B, ∀ i, ∑ j, e j * u i j = X i := ⟨_, fun _ => rfl⟩
  have h1 (i j) := hu (u i) j
  simp only [jj_eq_toDeRham_frobenius_iterate _ (u _ _), hu2, hX] at h1
  refine ⟨X, fun i => hX i ▸ sum_mem fun j _ => mul_mem (hK.mono hn (he j)) (hu1 i j),
    fun g η hg hη hη1 i j => ?_, fun c κ hc h2 => ?_⟩
  · obtain ⟨h2, h3⟩ := h g η hg hη hη1
    have h4 : jj j (lg p R C η) = p ^ (j : ℕ) * jB p R C (lg p R C η) := by
      have e : fr (lg p R C η) = p * lg p R C η := by
        simpa [Eig] using eigenvector_teichmullerLog (norm_sharp_sub_one hη1)
      induction (j : ℕ) with
      | zero => simp [jj]
      | succ j ih =>
        rw [jj_eq_toDeRham_frobenius_iterate, Function.iterate_succ_apply, e, ← jj_eq_toDeRham_frobenius_iterate, map_mul, ih, map_natCast]
        ring
    convert sub_mem (add_mem (sub_mem (deRhamPlusAction_mem_fil g (h1 i j)) (h1 i j)) (Ideal.mul_mem_left _
      (if i.2 = j then 1 else 0) (Ideal.mem_of_dvd _ (map_dvd _ (sub_dvd_pow_sub_pow _ _ i.1)) h2)))
      (Ideal.mul_mem_left _ ((if i = i0 then 1 else 0) * (p : DeRhamPeriodRingPlus₂ p R) ^ (j : ℕ)) h3) using 1
    split_ifs <;> simp [jj_smul_eq_actP, toDeRham_smul₂, h4] <;> ring
  have h3 (i : Fin E.natDegree × Fin r) : c i = if i.1 = i0.1 then κ else 0 := by
    refine sub_eq_zero.1 (Subtype.ext (fr_injective.iterate i.2 ((hK.indep (c := fun s =>
      fr^[i.2] (c (s, i.2) - if s = i0.1 then κ else 0 : k))
        (fun s => (hK.bij.iterate _).mapsTo (Subtype.mem _)) ?_ i.1).trans (by simp))))
    have h4 (s) := sub_eq_zero.1 ((map_sub ..).symm.trans
      ((mem_fil_one (C := C)).1 (fil_anti m.succ_pos (h1 s i.2))))
    have h5 := (mem_fil_one (C := C)).1 (h2 i.2)
    simp only [map_sub, map_sum, map_mul, h4, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite,
      apply_ite (jB p R C), apply_ite (thetaP p R C), map_zero, zero_mul, mul_zero, hc,
      Finset.sum_ite_eq', ZeroMemClass.coe_zero, ite_self] at h5
    simpa [Fintype.sum_prod_type, hθ, ← jj_eq_toDeRham_frobenius_iterate, sub_mul, apply_ite (thetaP p R C), h0,
      apply_ite (jj i.2), apply_ite Subtype.val] using h5
  intro i
  have : κ = 0 := by simpa [hc] using (h3 i0).symm
  simp [h3 i, this]

theorem Pts.exists_red (Q : Type) [Field Q] [Algebra B Q] [IsFractionRing B Q] (m Λ : ℕ) {r n : ℕ}
    (hn : r ≤ n) (hϖ : ϖ ≠ 0) {s : ℤ → ℚ} (hs : ∀ i, s (i + (p ^ (n - r) : ℕ)) = s i + 1)
    (h0 : ∀ i : ℕ, 0 ≤ s i) (hΛ : ∀ i, 0 ≤ s i → 0 ≤ (p ^ (n - r) * Λ : ℕ) + i) {x : B}
    (hx : x ∈ TeichmullerRootAlgebra k ϖ n) : ∃ b : ℤ →₀ k,
      (∀ i ∈ b.support, 0 ≤ s i ∧ s i < (∑ j : Fin r, m * (E.natDegree * p ^ (r - j)) : ℕ)) ∧
      ∀ (g : G) η, (∀ x ∈ k, g • x = x) → g • ϖ = η * ϖ → sharp p R C η = 1 → ∃ z : B,
        (∀ j : Fin r, jj j z ∈ fil p R m) ∧ algebraMap B Q (TT C ϖ r) ^ Λ *
          (algebraMap B Q (g • x) - Finsupp.linearCombination k (fun i =>
            algebraMap B Q (TT C ϖ n) ^ i * algebraMap B Q (TT C η n) ^ i) b) =
          algebraMap B Q z := by
  obtain ⟨f, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ..).le hx
  choose F hF hd hξ using fun j : Fin r => hK.exists_poly j.2.le
  obtain ⟨b, z, hb, h⟩ := exists_window (F := Q)
    (monic_prod_of_monic .univ _ fun j _ => (hF j).pow m) _ _ hs h0 hΛ f
  refine ⟨b, ?_, fun g η hg hη h1 => ?_⟩
  · simpa only [natDegree_prod_of_monic _ _ fun j _ => (hF j).pow m, (hF _).natDegree_pow, hd]
      using hb
  let γ : B →ₐ[k] B := { MulSemiringAction.toRingHom G B g with commutes' x := hg x x.2 }
  have h2 (x f) : aeval (algebraMap B Q (g • x)) f = algebraMap B Q (g • aeval (R := k) x f) := by
    rw [aeval_algebraMap_apply]
    exact congrArg _ (aeval_algHom_apply γ x f)
  obtain ⟨η', hη'⟩ : η ∣ 1 := dvd_of_norm_sharp_le (C := C) (by simp [h1])
  have h3 : algebraMap B Q (TT C η r) ^ Λ * algebraMap B Q (TT C η' r) ^ Λ = 1 := by
    simp only [← mul_pow, ← map_mul, ← hη', map_one, one_pow]
  have := h (algebraMap B Q (g • TT C ϖ n)) (by
    rw [map_ne_zero_iff _ (IsFractionRing.injective ..), ← norm_ne_zero_iff, norm_smul_tiltCompletion,
      norm_ιb_teichmuller, norm_ne_zero_iff, Ne, sharp_eq_zero]
    exact fun h => hϖ (by rw [← tiltRoot_pow₃ n ϖ, h, zero_pow (NeZero.ne _)]))
  rw [pow_mul, ← map_pow _ _ (p ^ _), ← smul_pow', TT_pow _ hn, h2, h2, h2] at this
  refine ⟨g • aeval (TT C ϖ r) (∏ j, F j ^ m) * (g • aeval (TT C ϖ n) z * TT C η' r ^ Λ),
    fun j => ?_, ?_⟩
  · rw [map_mul, jj_smul_eq_actP]
    exact Ideal.mul_mem_right _ _ (deRhamPlusAction_mem_fil g (hK.prod_dvd.1 (by simp [hξ]) j))
  · simp only [smul_TT g hη, mul_comm (TT C η _), map_mul, mul_zpow, mul_pow] at this
    rw [map_mul, map_mul, ← mul_assoc, ← this, map_pow, mul_right_comm, mul_assoc (_ ^ Λ), h3, mul_one]
    rfl

theorem Pts.exists_polynomial_eq_const_add_sum_mod (Q : Type) [Field Q] [Algebra B Q] [IsFractionRing B Q] (m Λ : ℕ) {r n : ℕ}
    (hn : r ≤ n) (hϖ : ϖ ≠ 0) {s : ℤ → ℚ} (hs : ∀ i, s (i + (p ^ (n - r) : ℕ)) = s i + 1)
    (h0 : ∀ i : ℕ, 0 ≤ s i) (hΛ : ∀ i, 0 ≤ s i → 0 ≤ (p ^ (n - r) * Λ : ℕ) + i) {ι : Type}
    [Fintype ι] {x : ι → B} (hx : ∀ i, x i ∈ TeichmullerRootAlgebra k ϖ n) : ∃ b : ι → ℤ →₀ k, (∀ i, b i 0 = 0) ∧
      (∀ i, ∀ l ∈ (b i).support,
        0 ≤ s l ∧ s l < (∑ j : Fin r, m * (E.natDegree * p ^ (r - j)) : ℕ)) ∧
      (0 < m → ∀ c : ι → k, ∑ i, c i • b i = 0 →
        ∃ κ : k, ∀ j : Fin r, jj j (∑ i, (c i : B) * x i - (κ : B)) ∈ fil p R 1) ∧
      ∀ (g : G) η, (∀ x ∈ k, g • x = x) → g • ϖ = η * ϖ → sharp p R C η = 1 → ∀ i (c y : B),
        (∀ j : Fin r, jj j (g • x i - x i + y - c) ∈ fil p R m) → ∃ z y' : B, ‖y'‖ ≤ ‖y‖ ∧
          algebraMap B Q (TT C ϖ r) ^ (Λ : ℤ) * (Finsupp.linearCombination k (fun l =>
            algebraMap B Q (TT C ϖ n) ^ l * (algebraMap B Q (TT C η n) ^ l - 1)) (b i) -
              algebraMap B Q c) = algebraMap B Q ((∏ j : Fin r,
                ιb p R C (WittVector.map (rt j) (E.eval (teichmuller p ϖ))) ^ m) * z + y') := by
  choose b hb h using fun i => hK.exists_red (G := G) Q m Λ hn hϖ hs h0 hΛ (hx i)
  choose z hz e using fun i => h i 1 1 (fun _ _ => one_smul ..) (by simp) (map_one _)
  simp only [one_smul, show TT C (1 : PreTilt R p) n = 1 by simp [TT], map_one, one_zpow,
    mul_one] at e
  have key (f : ℤ → Q) (i) : Finsupp.linearCombination k f ((b i).erase 0) =
      Finsupp.linearCombination k f (b i) - algebraMap B Q (b i 0) * f 0 := by
    rw [Finsupp.erase_eq_sub_single, map_sub, Finsupp.linearCombination_single, Subring.smul_def,
      Algebra.smul_def]
  refine ⟨fun i => (b i).erase 0, by simp, fun i l hl => hb i l (by simp_all),
    fun hm c hc => ⟨∑ i, c i * b i 0, fun j => ?_⟩, fun g η hg hη h1 i c y h2 => ?_⟩
  · have h3 : TT C ϖ r ^ Λ * (∑ i, (c i : B) * x i - (∑ i, c i * b i 0 : k)) = ∑ i, c i * z i := by
      apply IsFractionRing.injective B Q
      have := congrArg (Finsupp.linearCombination k fun l : ℤ => algebraMap B Q (TT C ϖ n) ^ l) hc
      simp only [map_sum, map_smul, key] at this
      simp only [Subring.smul_def] at this
      simp only [Algebra.smul_def, map_sum, map_mul, map_sub, map_pow, ← e,
        AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, mul_sub, Finset.sum_sub_distrib,
        zpow_zero, mul_one, map_zero, mul_left_comm _ (_ ^ Λ), ← Finset.mul_sum] at this ⊢
      rw [sub_eq_zero.1 this]
    have : jj j (∑ i, (c i : B) * z i) ∈ fil p R 1 := by
      simpa using sum_mem fun i (_ : i ∈ Finset.univ) =>
        Ideal.mul_mem_left _ (jj j (c i : B)) (fil_anti hm (hz i j))
    rw [← h3, mem_fil_one (C := C), map_mul, map_mul, map_pow, map_pow, jj_eq_toDeRham_frobenius_iterate, fr_iterate_teich,
      toDeRham_apply_Ainf, thetaP_iota, ← sharp_def, map_pow] at this
    refine mem_fil_one.2 ((mul_eq_zero.1 this).resolve_left
      (pow_ne_zero _ (pow_ne_zero _ (mt sharp_eq_zero.1 fun h => hϖ ?_))))
    rw [← tiltRoot_pow₃ r ϖ, h, zero_pow (NeZero.ne _)]
  obtain ⟨z', hz', e'⟩ := h i g η hg hη h1
  obtain ⟨w, hw⟩ := (hK.prod_dvd (w := z i - z' + TT C ϖ r ^ Λ * (g • x i - x i + y - c))).2
    fun j => by
      rw [map_add, map_sub, map_mul]
      exact add_mem (sub_mem (hz i j) (hz' j)) (Ideal.mul_mem_left _ _ (h2 j))
  refine ⟨w, -(TT C ϖ r ^ Λ * y), ?_, ?_⟩
  · rw [norm_neg, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_ιb_le _))
  simp only [← hw, key, zpow_natCast, map_add, map_sub, map_mul, map_neg, map_pow, ← e, ← e']
  simp only [Finsupp.linearCombination_apply, mul_sub _ _ (1 : Q), smul_sub, Finsupp.sum_sub,
    mul_one, zpow_zero]
  ring

theorem Pts.exists_glue (m r : ℕ) (x : Fin r → DeRhamPeriodRingPlus₂ p R) (hx : ∀ j l, ∃ n, ∃ f ∈ TeichmullerRootAlgebra k ϖ n, ∃ a,
    x j - jB p R C f - p ^ l * iota p R a ∈ fil p R m) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ r, ∃ f ∈ TeichmullerRootAlgebra k ϖ n, ∃ y : B, ∀ g : G, ‖g • y - y‖ ≤ ε ∧ ∀ (c : B) (j : Fin r),
      jB p R C (fr^[j] c) = deRhamPlusAction p R g (x j) - x j →
        jj j (g • f - f + (g • y - y) - c) ∈ fil p R m := by
  obtain ⟨e, he, hu⟩ := hK.exists_idem m r
  obtain ⟨l, hl⟩ := _root_.exists_pow_lt_of_lt_one (show 0 < ε / (‖e‖ + 1) by positivity)
    (norm_p_tiltCompletion_lt_one : ‖(p : B)‖ < 1)
  choose n f hf a ha using fun j => hx j l
  choose u hu1 hu2 using fun j : Fin r => hK.exists_PT (j := j)
    (add_le_add (Finset.single_le_sum (by simp) (Finset.mem_univ j)) j.2.le) (hf j)
  refine ⟨_, le_add_self, _, sum_mem fun j (_ : j ∈ Finset.univ) =>
    mul_mem (hK.mono le_add_self (he j)) (hu1 j),
    ∑ j, e j * (p ^ l * ιb p R C (WittVector.map (rt j) (a j))), fun g => ⟨?_, fun c j hc => ?_⟩⟩
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
    rw [norm_neg, norm_smul_tiltCompletion, max_self]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun j _ => ?_
    rw [norm_mul, norm_mul, norm_pow, ← mul_div_cancel₀ ε (show ‖e‖ + 1 ≠ 0 by positivity)]
    exact mul_le_mul ((norm_le_pi_norm e j).trans (by simp))
      ((mul_le_of_le_one_right (by positivity) (norm_ιb_le _)).trans hl.le) (by positivity)
      (by positivity)
  have := sub_mem (add_mem (hu u j)
    (hu (fun j => p ^ l * ιb p R C (WittVector.map (rt j) (a j))) j)) (ha j)
  rw [jj_eq_toDeRham_frobenius_iterate _ (u j), hu2, map_mul, jj_map_root_eq_iota, map_pow, map_natCast] at this
  convert sub_mem (deRhamPlusAction_mem_fil g this) this using 1
  simp only [map_sub, map_add, jj_smul_eq_actP, jj_eq_toDeRham_frobenius_iterate _ c, hc]
  ring

end PeriodRingTheory
