import Gln.PadicHodgeTheory.DeRham.Tilt.FractionField

noncomputable section

namespace DeRhamLocal

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem exists_gal_of_fixes_eps (e : Flat p ≃+* Flat p) (h : e (epsF p) = epsF p) :
    ∃ g ∈ (chi p).ker, ∀ x, g • x = e x := FixedAux.exists_gal_of_hom (e := (e : Flat p →+* Flat p)) h
theorem mem_cycTilt_of_isIntegral {x : Flat p} (int : IsIntegral (cycTilt p) x)
    (h : ∀ g ∈ (chi p).ker, g • x = x) : x ∈ cycTilt p := FixedAux.mem_of_isIntegral int h

variable (p) in
structure Level where
  J : Subgroup (chi p).ker
  normal : J.Normal
  finiteIndex : J.FiniteIndex
  faithful : ∀ g : (chi p).ker, (∀ x : Flat p, (∀ u ∈ J, u • x = x) → g • x = x) → g ∈ J

namespace FixedAux

def algHom (g : (chi p).ker) : Flat p →ₐ[cycTilt p] Flat p :=
  { flatMap (g : PadicAbsoluteGaloisGroup₃ p) with commutes' := fun a => smul_eq_of_mem_cycTilt g.2 a.2 }

theorem isIntegral_smul (g : (chi p).ker) {x : Flat p} (int : IsIntegral (cycTilt p) x) :
    IsIntegral (cycTilt p) (g • x) := int.map (algHom g)

theorem finite_orbit {x : Flat p} (int : IsIntegral (cycTilt p) x) :
    (MulAction.orbit (chi p).ker x).Finite := by
  obtain ⟨P, mon, hP⟩ := int
  refine (P.rootSet_finite (Flat p)).subset ?_
  rintro _ ⟨g, rfl⟩
  refine Polynomial.mem_rootSet'.2 ⟨(mon.map _).ne_zero, ?_⟩
  change Polynomial.aeval (algHom g x) P = 0
  rw [Polynomial.aeval_algHom_apply, show Polynomial.aeval x P = 0 from hP, map_zero]

theorem exists_level_int (T : Finset (Flat p)) (int : ∀ x ∈ T, IsIntegral (cycTilt p) x) :
    ∃ l : Level p, (∀ u ∈ l.J, ∀ x ∈ T, u • x = x) ∧ ∀ g : (chi p).ker,
      (∀ x : Flat p, IsIntegral (cycTilt p) x → (∀ u ∈ l.J, u • x = x) → g • x = x) → g ∈ l.J := by
  let S : Subgroup (chi p).ker := ⨅ x ∈ T, MulAction.stabilizer (chi p).ker x
  have : S.FiniteIndex := Subgroup.finiteIndex_iInf' _ fun x hx => ⟨by
    rw [MulAction.index_stabilizer]
    exact Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self x) (finite_orbit (int x hx))⟩
  have mem : ∀ g, g ∈ S.normalCore ↔ ∀ b : (chi p).ker, ∀ x ∈ T, g • b⁻¹ • x = b⁻¹ • x := fun g => by
    change (∀ b, b * g * b⁻¹ ∈ S) ↔ _
    simp only [S, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff, mul_smul, eq_inv_smul_iff]
  have key : ∀ g : (chi p).ker, (∀ x : Flat p, IsIntegral (cycTilt p) x →
      (∀ u ∈ S.normalCore, u • x = x) → g • x = x) → g ∈ S.normalCore := fun g hg =>
    (mem g).2 fun b x hx => hg _ (isIntegral_smul _ (int x hx)) fun u hu => (mem u).1 hu b x hx
  refine ⟨⟨S.normalCore, inferInstance, inferInstance, fun g hg => key g fun x _ => hg x⟩,
    fun u hu x hx => ?_, key⟩
  simpa using (mem u).1 hu 1 x hx

theorem nrm_sub_le (x y : Flat p) : nrm (x - y) ≤ max (nrm x) (nrm y) := by
  rw [sub_eq_add_neg, ← nrm_neg y]; exact nrm_add_le _ _

theorem exists_int_fix (z : PadicAlgClIntegers₃ p) :
    ∃ y : Flat p, IsIntegral (cycTilt p) y ∧ ∀ g : PadicAbsoluteGaloisGroup₃ p, g • y = y → g • z = z := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (q_pos (p := p)).le q_lt_one
  have ev : ∀ᶠ n : ℕ in atTop, ∀ w ∈ MulAction.orbit (PadicAbsoluteGaloisGroup₃ p) z, ‖toC p w - toC p z‖ ≤ 𝐪 ^ n → w = z := by
    refine (eventually_all_finite (finite_orbit_padicAlgClIntegers z)).2 fun w _ => ?_
    by_cases e : w = z
    · exact .of_forall fun _ _ => e
    have pos : 0 < ‖toC p w - toC p z‖ := norm_pos_iff.2 (sub_ne_zero.2 (toPadicComplex_injective.ne e))
    exact (lim.eventually_lt_const pos).mono fun n lt le => absurd le lt.not_ge
  obtain ⟨n, hn⟩ := eventually_atTop.1 ev
  obtain ⟨x, hx⟩ := exists_sharp_eq (norm_toPadicComplex_le_one z)
  obtain ⟨y, hy, le⟩ := exists_isIntegral_near x (pow_pos (q_pos (p := p)) (p ^ n))
  refine ⟨y, hy, fun g hg => hn (n + 1) n.le_succ _ ⟨g, rfl⟩ ?_⟩
  rw [← galoisPadicComplex_toPadicComplex, ← hx, ← sharp_smul]
  apply norm_sharp_sub_sharp
  have : g • x - x = g • (x - y) - (x - y) := by rw [smul_sub, hg]; ring
  rw [this]
  exact (nrm_sub_le _ _).trans (max_le (by rwa [nrm_smul]) le)

theorem exists_lt_tiltNorm_root {x : Flat p} (ne : x ≠ 0) {c : ℝ} (lt : c < 1) : ∃ n, c < nrm (rt n x) := by
  have lt' : max c 0 < 1 := max_lt lt one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (nrm_pos ne) lt'
  refine ⟨n, (le_max_left c 0).trans_lt (lt_of_pow_lt_pow_left₀ (p ^ n) (nrm_nonneg _) ?_)⟩
  rw [← nrm_pow, root_pow₂]
  exact (pow_le_pow_of_le_one (le_max_right _ _) lt'.le
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le).trans_lt hn

section
variable {G R : Type} [Group G] [CommRing R] [MulSemiringAction G R] (J : Subgroup G) [Fintype (G ⧸ J)]

theorem exists_trace_ne_zero [IsDomain R] (M : Submonoid R)
    (faith : ∀ g : G, (∀ x ∈ M, (∀ u ∈ J, u • x = x) → g • x = x) → g ∈ J) :
    ∃ a ∈ M, (∀ u ∈ J, u • a = a) ∧ ∑ h : G ⧸ J, h.out • a ≠ 0 := by
  let B : Submonoid R :=
    { carrier := {x | x ∈ M ∧ ∀ u ∈ J, u • x = x}
      one_mem' := ⟨one_mem _, fun u _ => smul_one u⟩
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, fun u hu => by rw [smul_mul', ha.2 u hu, hb.2 u hu]⟩ }
  let φ : G ⧸ J → (B →* R) := fun h => (MulDistribMulAction.toMonoidHom R h.out).comp B.subtype
  have inj : Function.Injective φ := fun h₁ h₂ e => by
    rw [← QuotientGroup.out_eq' h₁, ← QuotientGroup.out_eq' h₂, QuotientGroup.eq]
    refine faith _ fun x hx fix => ?_
    rw [mul_smul, inv_smul_eq_iff]
    exact (DFunLike.congr_fun e ⟨x, hx, fix⟩).symm
  have li := (linearIndependent_monoidHom B R).comp φ inj
  by_contra! hz
  refine one_ne_zero (Fintype.linearIndependent_iff.1 li (fun _ => 1) ?_ ((1 : G) : G ⧸ J))
  funext a
  simp only [one_smul, Finset.sum_apply]
  exact hz a a.2.1 a.2.2

theorem smul_trace {a : R} (fix : ∀ u ∈ J, u • a = a) (g : G) :
    g • ∑ h : G ⧸ J, h.out • a = ∑ h : G ⧸ J, h.out • a := by
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun h => ?_
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul J (g • h.out)
  rw [MulAction.Quotient.mk_smul_out] at hu
  rw [MulAction.toPerm_apply, hu, smul_eq_mul, mul_smul, mul_smul, fix u u.2]

end

theorem smul_rt' (g : (chi p).ker) (n : ℕ) (x : Flat p) : g • rt n x = rt n (g • x) := smul_root₂ g.1 n x

theorem nrm_smul' (g : (chi p).ker) (x : Flat p) : nrm (g • x) = nrm x := nrm_smul g.1 x

theorem exists_trace_mem (J : Subgroup (chi p).ker) [Fintype ((chi p).ker ⧸ J)] (M : Submonoid (Flat p))
    (root : ∀ x ∈ M, ∀ n, rt n x ∈ M)
    (faith : ∀ g : (chi p).ker, (∀ x ∈ M, (∀ u ∈ J, u • x = x) → g • x = x) → g ∈ J) {c : ℝ} (lt : c < 1) :
    ∃ a ∈ M, (∀ u ∈ J, u • a = a) ∧ c < nrm (∑ h : (chi p).ker ⧸ J, h.out • a) := by
  obtain ⟨a, mem, fix, ha⟩ := exists_trace_ne_zero J M faith
  obtain ⟨n, hn⟩ := exists_lt_tiltNorm_root ha lt
  refine ⟨rt n a, root _ mem n, fun u hu => by rw [smul_rt', fix u hu], ?_⟩
  simpa only [map_sum, smul_rt'] using hn

theorem trace_mem (J : Subgroup (chi p).ker) [Fintype ((chi p).ker ⧸ J)] {a : Flat p}
    (int : IsIntegral (cycTilt p) a) (fix : ∀ u ∈ J, u • a = a) :
    ∑ h : (chi p).ker ⧸ J, h.out • a ∈ cycTilt p :=
  mem_of_isIntegral (IsIntegral.sum _ fun _ _ => isIntegral_smul _ int) fun g hg => smul_trace J fix ⟨g, hg⟩

theorem nrm_sum_le {I : Type} (s : Finset I) (f : I → Flat p) {η : ℝ} (pos : 0 ≤ η) (h : ∀ i, nrm (f i) ≤ η) :
    nrm (∑ i ∈ s, f i) ≤ η :=
  Finset.sum_induction f (fun x => nrm x ≤ η) (fun a b ha hb => (nrm_add_le a b).trans (max_le ha hb))
    (nrm_zero.trans_le pos) fun i _ => h i

end FixedAux

theorem exists_level {U : Set (PadicAbsoluteGaloisGroup₃ p)} (h : U ∈ 𝓝 (1 : PadicAbsoluteGaloisGroup₃ p)) (T : Finset (Flat p))
    (int : ∀ x ∈ T, IsIntegral (cycTilt p) x) :
    ∃ l : Level p, (∀ u ∈ l.J, (u : PadicAbsoluteGaloisGroup₃ p) ∈ U) ∧ ∀ u ∈ l.J, ∀ x ∈ T, u • x = x := by
  classical
  obtain ⟨S, hS⟩ := exists_stabilizer_subset h
  choose y hy fix using FixedAux.exists_int_fix (p := p)
  obtain ⟨l, hl, -⟩ := FixedAux.exists_level_int (T ∪ S.image y) fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · exact int x hx
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hx
      exact hy z
  exact ⟨l, fun u hu => hS _ fun a ha =>
      fix a _ (hl u hu _ (Finset.mem_union_right _ (Finset.mem_image_of_mem y ha))),
    fun u hu x hx => hl u hu x (Finset.mem_union_left _ hx)⟩
theorem Level.exists_trace (l : Level p) {c : ℝ} (lt : c < 1) :
    ∃ a : Flat p, (∀ u ∈ l.J, u • a = a) ∧ c < nrm (∑ᶠ h : (chi p).ker ⧸ l.J, h.out • a) := by
  have := l.finiteIndex
  have := Fintype.ofFinite ((chi p).ker ⧸ l.J)
  obtain ⟨a, -, fix, ha⟩ := FixedAux.exists_trace_mem l.J ⊤ (fun _ _ _ => trivial)
    (fun g hg => l.faithful g fun x => hg x trivial) lt
  exact ⟨a, fix, by rwa [finsum_eq_sum_of_fintype]⟩
theorem mem_cycTilt_of_fixed {x : Flat p} (h : ∀ g ∈ (chi p).ker, g • x = x) : x ∈ cycTilt p := by
  refine mem_cycTilt_of_near fun η pos => ?_
  have pos' : 0 < min η 1 / 2 := half_pos (lt_min pos one_pos)
  obtain ⟨x', int, le⟩ := exists_isIntegral_near x pos'
  obtain ⟨l, hl, faith⟩ := FixedAux.exists_level_int {x'} fun y hy => Finset.mem_singleton.1 hy ▸ int
  have := l.finiteIndex
  have := Fintype.ofFinite ((chi p).ker ⧸ l.J)
  obtain ⟨a, inta, fix, ha⟩ := FixedAux.exists_trace_mem l.J
    (integralClosure (cycTilt p) (Flat p)).toSubmonoid
    (fun y hy n => IsIntegral.of_pow (pow_pos (Fact.out : p.Prime).pos n) (by rw [root_pow₂]; exact hy))
    faith (c := 1 / 2) (by norm_num)
  have hu := FixedAux.trace_mem l.J inta fix
  have hw := FixedAux.trace_mem l.J (IsIntegral.mul inta int) fun u hu => by
    rw [smul_mul', fix u hu, hl u hu x' (Finset.mem_singleton_self _)]
  have near : nrm ((∑ h : (chi p).ker ⧸ l.J, h.out • a) * x - ∑ h : (chi p).ker ⧸ l.J, h.out • (a * x')) ≤
      min η 1 / 2 := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine FixedAux.nrm_sum_le _ _ pos'.le fun k => ?_
    have e : k.out • x = x := h _ k.out.2
    have : k.out • a * x - k.out • (a * x') = k.out • (a * (x - x')) := by
      rw [mul_sub, smul_sub, smul_mul' _ a x, e]
    rw [this, FixedAux.nrm_smul', nrm_mul]
    exact (mul_le_of_le_one_left (nrm_nonneg _) (nrm_le_one a)).trans le
  generalize ∑ h : (chi p).ker ⧸ l.J, h.out • a = u at ha hu near
  generalize ∑ h : (chi p).ker ⧸ l.J, h.out • (a * x') = w at hw near
  have ne : u ≠ 0 := fun e => by rw [e, FixedAux.nrm_zero] at ha; linarith
  obtain ⟨d, hd⟩ : u ∣ u * x - w := flat_dvd_iff.2 (by linarith [min_le_right η 1])
  refine ⟨x - d, mem_cycTilt_of_mul hu ne (by rwa [mul_sub, ← hd, sub_sub_cancel]), ?_⟩
  rw [hd, nrm_mul] at near
  rw [sub_sub_cancel]
  nlinarith [min_le_left η 1, nrm_nonneg d]

end DeRhamLocal
