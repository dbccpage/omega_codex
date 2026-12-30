import Gln.PadicHodgeTheory.PeriodRings.Tilt
import Gln.PadicHodgeTheory.PeriodRings.AxTheorem
import Gln.PadicHodgeTheory.PeriodRings.AlgebraicClosureEmbedding

open WittVector
noncomputable section
namespace PeriodRingTheory

theorem sum_coset {G A : Type} [Group G] [AddCommMonoid A] {N : Subgroup G} [Fintype (G ⧸ N)]
    (F : G → A) (hF : ∀ g, ∀ n ∈ N, F (g * n) = F g) (g : G) :
    ∑ γ : G ⧸ N, F (g * γ.out) = ∑ γ : G ⧸ N, F γ.out := by
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun γ => ?_
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N (g * γ.out)
  rw [← hF _ _ n.2, ← hn, MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, smul_eq_mul]

theorem exists_sum_ne_zero {k E G : Type} [Field k] [Field E] [Algebra k E] [IsGalois k E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (a : G →* Gal(E/k))
    (hst : ∀ x, IsOpen {g | a g x = x})
    {N : Subgroup G} (hN : IsOpen (N : Set G)) [Fintype (G ⧸ N)]
    (hI : ∀ g : G, (∀ x, a g x = x) → g ∈ N) (f : G ⧸ N → E) (hf : ∀ γ, f γ ≠ 0) :
    ∃ x : E, (∀ g ∈ N, a g x = x) ∧ ∑ γ, f γ * a γ.out x ≠ 0 := by
  have ha : Continuous a := by
    refine continuous_of_continuousAt_one _ fun s hs => ?_
    rw [map_one, krullTopology_mem_nhds_one_iff] at hs
    obtain ⟨L, _, hL⟩ := hs
    let b := Module.finBasis k L
    have hb : ∀ᶠ g in nhds (1 : G), ∀ i, a g (b i) = b i :=
      Filter.eventually_all.2 fun i => (hst (b i)).mem_nhds (by simp)
    refine hb.mono fun g hg => hL fun x => ?_
    exact DFunLike.congr_fun (b.ext (f₁ := (a g).toLinearMap ∘ₗ L.val.toLinearMap)
      (f₂ := L.val.toLinearMap) hg) x
  let H : ClosedSubgroup Gal(E/k) :=
    ⟨N.map a, ((N.isClosed_of_isOpen hN).isCompact.image ha).isClosed⟩
  let S := IntermediateField.fixedField H.1
  let φ (γ : G ⧸ N) : S →* E := (a γ.out : E →* E).comp (S.val : S →* E)
  have inj : Function.Injective φ := fun γ δ h => by
    obtain ⟨n, hn, e⟩ := (InfiniteGalois.fixingSubgroup_fixedField H).le
      (show a (γ.out⁻¹ * δ.out) ∈ _ from fun x => by
        rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff]
        exact (DFunLike.congr_fun h x).symm)
    have := hI (n⁻¹ * (γ.out⁻¹ * δ.out)) fun x => by
      rw [map_mul, map_inv, e, inv_mul_cancel, AlgEquiv.one_apply]
    rw [← γ.out_eq', ← δ.out_eq', QuotientGroup.eq]
    exact (N.mul_mem_cancel_left (N.inv_mem hn)).1 this
  by_contra! hc
  refine hf ((1 : G) : G ⧸ N) (Fintype.linearIndependent_iff.1
    ((linearIndependent_monoidHom S E).comp φ inj) f (funext fun x => ?_) _)
  simpa [φ] using hc x fun g hg => x.2 ⟨_, g, hg, rfl⟩

variable (p : ℕ) [Fact p.Prime] (O K : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "Ω" => AlgebraicClosure K
local notation "R" => AlgClosureIntegers O K
local notation "C" => CompletedAlgebraicClosure O K
local notation "κ" => IsLocalRing.ResidueField O

abbrev tiltGaloisAction₂ (g : GalK K) : PreTilt R p →+* PreTilt R p :=
  tiltMap p R (MulSemiringAction.toRingHom (GalK K) R g)

instance : Algebra κ (PreTilt R p) := (resSec p O K).toAlgebra

instance : SMulCommClass (GalK K) κ (PreTilt R p) :=
  ⟨fun g a x => (smul_mul' g _ x).trans (congrArg (· * _) ((witt_spec p O K).1 g a))⟩

instance : IsDomain (PreTilt R p) := isDomain_tilt C

abbrev kbar : Subalgebra κ (PreTilt R p) := integralClosure κ (PreTilt R p)

instance : Field (kbar p O K) :=
  (isField_of_isIntegral_of_isField' (Field.toIsField κ)).toField

instance : IsAlgClosed (kbar p O K) := .of_exists_root _ fun P hm hi => by
  obtain ⟨x, hx⟩ := exists_root_tilt C (P.map (algebraMap _ (PreTilt R p))) (hm.map _)
    (by rw [hm.natDegree_map]; exact hi.natDegree_pos)
  have h : Polynomial.aeval x P = 0 := by rwa [← Polynomial.eval_map_algebraMap]
  let y : kbar p O K := ⟨x, isIntegral_trans x ⟨P, hm, h⟩⟩
  exact ⟨y, Subtype.ext ((Polynomial.aeval_algebraMap_apply (PreTilt R p) y P).symm.trans h)⟩

variable {p O K}

theorem norm_sharp_kbar {x : PreTilt R p} (h : x ∈ kbar p O K) (h0 : x ≠ 0) :
    ‖sharp p R C x‖ = 1 := by
  let y : kbar p O K := ⟨x, h⟩
  have h1 : x * (y⁻¹).1 = 1 :=
    congrArg Subtype.val (mul_inv_cancel₀ (a := y) fun e => h0 (congrArg Subtype.val e))
  have h2 : ‖sharp p R C x‖ * ‖sharp p R C (y⁻¹).1‖ = 1 := by
    rw [← norm_mul, ← map_mul, h1, map_one, norm_one]
  nlinarith [(norm_sharp_le (y⁻¹).1 : ‖sharp p R C _‖ ≤ 1),
    (norm_sharp_le x : ‖sharp p R C _‖ ≤ 1), norm_nonneg (sharp p R C x)]

theorem norm_sub_lt_trans {a b c : C} (h : ‖a - b‖ < 1) (h' : ‖b - c‖ < 1) : ‖a - c‖ < 1 := by
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h h')

theorem norm_theta_sub_lt (a : Ainf p R) : ‖theta p R C a - sharp p R C (constantCoeff a)‖ < 1 :=
  (norm_theta_sub_sharp a).trans_lt (isC p).norm_p

theorem norm_sharp_sub_lt {x y : PreTilt R p} :
    ‖sharp p R C (x - y)‖ < 1 ↔ ‖sharp p R C x - sharp p R C y‖ < 1 := by
  have h := norm_theta_sub_lt (teichmuller p x - teichmuller p y)
  simp only [map_sub, ← sharp_def, constantCoeff_apply, teichmuller_coeff_zero] at h
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · simpa using norm_sub_lt_trans h (c := 0) (by simpa using h')
  · simpa using norm_sub_lt_trans ((norm_sub_rev _ _).trans_lt h) (c := 0) (by simpa using h')

theorem kbar_eq_of_near {x y : PreTilt R p} (hx : x ∈ kbar p O K) (hy : y ∈ kbar p O K)
    (h : ‖sharp p R C x - sharp p R C y‖ < 1) : x = y := by
  by_contra hne
  exact (norm_sharp_sub_lt.2 h).ne (norm_sharp_kbar (sub_mem hx hy) (sub_ne_zero.2 hne))

theorem exists_kbar_near (c : C) (h : ‖c‖ ≤ 1) : ∃ x ∈ kbar p O K, ‖c - sharp p R C x‖ < 1 := by
  let M : Ideal (PreTilt R p) :=
    { carrier := {x | ‖sharp p R C x‖ < 1}
      zero_mem' := by simp [sharp_zero]
      add_mem' := fun ha hb => (norm_sharp_add_le _ _).trans_lt (max_lt ha hb)
      smul_mem' := fun a x hx => by
        simpa using mul_lt_one_of_nonneg_of_lt_one_right (norm_sharp_le a) (norm_nonneg _) hx }
  have hM : ∀ x, x ∈ M ↔ ‖sharp p R C x‖ < 1 := fun _ => .rfl
  have : M.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 (by simp [hM]), fun {a b} hab => by
    by_contra! hc
    simp only [hM, map_mul, norm_mul, not_lt] at hab hc
    exact (one_le_mul_of_one_le_of_one_le hc.1 hc.2).not_gt hab⟩
  have : Algebra.IsIntegral κ (PreTilt R p ⧸ M) := ⟨fun y => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr⟩ := exists_algClosureIntegers_near (norm_sharp_le y : ‖sharp p R C y‖ ≤ 1) one_pos
    obtain ⟨z, hz⟩ : ∃ z, sharp p R C z = toC O K r := exists_sharp _ (norm_toCompletion_le_one_iff.2 r.2)
    rw [Ideal.Quotient.eq.2 ((hM _).2 (norm_sharp_sub_lt.2 (hz ▸ hr)))]
    obtain ⟨P, hP, h⟩ := isIntegral_emb (p := p) r
    have h1 : theta p R C (P.eval₂ (WittVector.map (resSec p O K)) (teichmuller p z)) = 0 := by
      have := congrArg (thetaP p R C) h
      rw [Polynomial.hom_eval₂, map_zero, thetaP_emb, ← hz] at this
      rw [Polynomial.hom_eval₂, ← this]
      congr 1
      exact RingHom.ext fun w => (thetaP_iota _).symm
    have h2 := norm_theta_sub_lt (P.eval₂ (WittVector.map (resSec p O K)) (teichmuller p z))
    rw [h1, zero_sub, norm_neg, ← hM, ← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂,
      Polynomial.hom_eval₂] at h2
    exact ⟨P.map constantCoeff, hP.map _, by rw [Polynomial.eval₂_map]; exact h2⟩⟩
  have : Algebra.IsIntegral (kbar p O K) (PreTilt R p ⧸ M) := .tower_top κ
  obtain ⟨y, rfl⟩ : ∃ y, sharp p R C y = c := exists_sharp c h
  obtain ⟨x, hx⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := kbar p O K)).2
    (Ideal.Quotient.mk M y)
  exact ⟨x, x.2, norm_sharp_sub_lt.1 (Ideal.Quotient.eq.1 hx.symm)⟩

theorem smul_kbar {g : GalK K} (hg : g ∈ inertia O K) {x : PreTilt R p} (hx : x ∈ kbar p O K) :
    g • x = x := by
  refine kbar_eq_of_near (g • (⟨x, hx⟩ : kbar p O K)).2 hx ?_
  exact (congrArg (‖· - _‖) (sharp_smul g x)).trans_lt (hg _ (norm_sharp_le _))

theorem mem_inertia_of_kbar {g : GalK K} (h : ∀ x : kbar p O K, g • x = x) : g ∈ inertia O K := by
  intro c hc
  obtain ⟨x, hx, hc⟩ := exists_kbar_near (p := p) c hc
  have hg : g • x = x := congrArg Subtype.val (h ⟨x, hx⟩)
  refine norm_sub_lt_trans ?_ ((norm_sub_rev _ _).trans_lt hc)
  rwa [← hg, sharp_smul, ← smul_sub, norm_gal]

theorem isOpen_stabilizer_kbar (x : kbar p O K) :
    IsOpen (MulAction.stabilizer (GalK K) x : Set (GalK K)) := by
  obtain ⟨r, hr⟩ := exists_toCompletion_near (sharp p R C x) one_pos
  refine Subgroup.isOpen_mono (fun g (hg : g r = r) => ?_) (stabilizer_isOpen_of_isIntegral r)
  refine Subtype.ext (kbar_eq_of_near (g • x).2 x.2
    (norm_sub_lt_trans ?_ ((norm_sub_rev _ _).trans_lt hr)))
  rw [← hg, ← smul_toCompletion]
  change ‖sharp p R C (g • x.1) - _‖ < 1
  rwa [sharp_smul, ← smul_sub, norm_gal]

instance : (inertia O K).Normal where
  conj_mem n hn g c hc := by
    rw [← norm_gal g⁻¹, smul_sub, mul_smul, mul_smul, inv_smul_smul]
    exact hn _ (by rwa [norm_gal])

include p in
theorem isClosed_inertia : IsClosed (inertia O K : Set (GalK K)) := by
  have : inertia O K = ⨅ x : kbar p O K, MulAction.stabilizer (GalK K) x :=
    le_antisymm (le_iInf fun x g hg => Subtype.ext (smul_kbar hg x.2))
      fun g hg => mem_inertia_of_kbar (Subgroup.mem_iInf.1 hg)
  rw [this, Subgroup.coe_iInf]
  exact isClosed_iInter fun x => Subgroup.isClosed_of_isOpen _ (isOpen_stabilizer_kbar x)

theorem exists_kbar_sum {U : Subgroup (GalK K)} (hU : IsOpen (U : Set (GalK K))) {N : Subgroup U}
    (hN : IsOpen (N : Set U)) [Fintype (U ⧸ N)] (hI : ∀ g : U, g.1 ∈ inertia O K → g ∈ N)
    (f : U ⧸ N → kbar p O K) (hf : ∀ γ, f γ ≠ 0) :
    ∃ x : kbar p O K, (∀ g ∈ N, g.1 • x = x) ∧ ∑ γ, f γ * γ.out.1 • x ≠ 0 := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  have : IsAlgClosure κ (kbar p O K) := ⟨inferInstance, inferInstance⟩
  have : IsGalois κ (kbar p O K) := {}
  exact exists_sum_ne_zero ((MulSemiringAction.toAlgAut (GalK K) κ (kbar p O K)).comp U.subtype)
    (fun x => ((isOpen_stabilizer_kbar x).preimage (continuous_subtype_val (p := (· ∈ U))) :)) hN
    (fun g hg => hI g (mem_inertia_of_kbar hg)) f hf

theorem norm_eq_of_sub_lt {a b : C} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at this

include p in
theorem exists_norm_eq_fixed {U : Subgroup (GalK K)} (hU : IsOpen (U : Set (GalK K))) {c : C}
    (h0 : c ≠ 0) (h : ∀ g ∈ U ⊓ inertia O K, g • c = c) :
    ∃ z : Ω, (∀ g ∈ U, g z = z) ∧ ‖toC O K z‖ = ‖c‖ := by
  obtain ⟨A, hA, hax⟩ := ax p O K
  have hc := norm_pos_iff.2 h0
  obtain ⟨y, hy, hcy⟩ := hax _ c (‖c‖ / (2 * A)) (by positivity) fun g hg => by
    rw [h g hg, sub_self, norm_zero]
    positivity
  have hyc : ‖toC O K y‖ = ‖c‖ := norm_eq_of_sub_lt <| ((norm_sub_rev _ _).trans_le hcy).trans_lt <| by
    field_simp
    norm_num
  have hy0 : toC O K y ≠ 0 := norm_pos_iff.1 (hyc ▸ hc)
  let N := MulAction.stabilizer U y
  have hN : IsOpen (N : Set U) :=
    (stabilizer_isOpen_of_isIntegral (K := K) y).preimage continuous_subtype_val
  have := U.quotient_finite_of_isOpen' N hU hN
  have := Fintype.ofFinite (U ⧸ N)
  have hu : ∀ γ : U ⧸ N, ‖γ.out.1 • toC O K y / toC O K y‖ = 1 := fun γ => by
    rw [norm_div, norm_gal, div_self (norm_ne_zero_iff.2 hy0)]
  choose e he hue using fun γ => exists_kbar_near (p := p) _ (hu γ).le
  obtain ⟨x, hx, hs⟩ := exists_kbar_sum hU hN (fun g hg => hy ⟨g, g.2, hg⟩) (fun γ => ⟨e γ, he γ⟩)
    fun γ h => by simpa [show e γ = 0 from congrArg Subtype.val h, sharp_zero, hu γ] using hue γ
  let F (g : U) : C := g.1 • (toC O K y * sharp p R C x)
  have hF : ∀ g, ∀ n ∈ N, F (g * n) = F g := fun g n hn => by
    have h1 : n.1 • toC O K y = toC O K y := (smul_toCompletion _ _).trans (congrArg _ hn)
    have h2 : n.1 • sharp p R C x = sharp p R C x :=
      (sharp_smul _ _).symm.trans (congrArg _ (congrArg Subtype.val (hx n hn)))
    simp only [F, Subgroup.coe_mul, mul_smul, smul_mul' n.1, h1, h2]
  have hfix : ∀ g ∈ U, g • ∑ γ : U ⧸ N, F γ.out = ∑ γ : U ⧸ N, F γ.out := fun g hg => by
    refine .trans ?_ (sum_coset F hF ⟨g, hg⟩)
    simp only [F, Subgroup.coe_mul, mul_smul, Finset.smul_sum]
  obtain ⟨z, hz⟩ := exists_eq_of_fixed p U hU hfix
  refine ⟨z, fun g hg => (toC O K).injective (by rw [← smul_toCompletion, ← hz, hfix g hg]), ?_⟩
  have h1 := norm_theta_sub_lt (∑ γ : U ⧸ N, teichmuller p (e γ * γ.out.1 • x.1))
  have h2 : ‖toC O K z / toC O K y -
      theta p R C (∑ γ : U ⧸ N, teichmuller p (e γ * γ.out.1 • x.1))‖ < 1 := by
    rw [← hz, map_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    obtain ⟨γ, -, hγ⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty
      fun γ : U ⧸ N => F γ.out / toC O K y - theta p R C (teichmuller p (e γ * γ.out.1 • x.1))
    refine hγ.trans_lt ?_
    rw [← sharp_def, map_mul, sharp_smul]
    simp only [F, smul_mul', mul_div_right_comm, ← sub_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hue γ)
      ((norm_gal _ _).trans_le (norm_sharp_le _))
  have h3 := norm_sharp_kbar (Subtype.property _) fun h => hs (Subtype.ext h)
  simp only [map_sum constantCoeff, constantCoeff_apply, teichmuller_coeff_zero] at h1
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul] at h3
  have h4 := (norm_eq_of_sub_lt ((norm_sub_lt_trans h2 h1).trans_eq h3.symm)).trans h3
  rwa [norm_div, hyc, div_eq_one_iff_eq hc.ne'] at h4

include p in
theorem exists_unif (U : Subgroup (GalK K)) (hU : IsOpen (U : Set (GalK K))) :
    ∃ π : Ω, (∀ g ∈ U, g π = π) ∧ π ≠ 0 ∧ ‖toC O K π‖ < 1 ∧ ∀ c : C, c ≠ 0 →
      (∀ g ∈ U ⊓ inertia O K, g • c = c) → ∃ n : ℤ, ‖c‖ = ‖toC O K π‖ ^ n := by
  let L := IntermediateField.fixedField U
  have : FiniteDimensional K L := (InfiniteGalois.isOpen_iff_finite L).1
    (Subgroup.isOpen_mono ((IntermediateField.le_iff_le U L).1 le_rfl) hU)
  obtain ⟨r, hr0, hr1, hr⟩ := exists_norm_zpow (O := O) L
  let S : AddSubgroup ℤ :=
    { carrier := {n | ∃ x ∈ L, ‖toC O K x‖ = r ^ n}
      zero_mem' := ⟨1, one_mem _, by simp⟩
      add_mem' := fun ⟨x, hx, a⟩ ⟨y, hy, b⟩ =>
        ⟨x * y, mul_mem hx hy, by rw [map_mul, norm_mul, a, b, zpow_add₀ hr0.ne']⟩
      neg_mem' := fun ⟨x, hx, a⟩ => ⟨x⁻¹, inv_mem hx, by rw [map_inv₀, norm_inv, a, zpow_neg]⟩ }
  have hp0 : (p : Ω) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, hm⟩ := hr p (natCast_mem _ _) hp0
  obtain ⟨b, hb⟩ := Int.subgroup_cyclic S
  rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hb
  have ha0 : (0 : ℤ) < b.natAbs := Int.natCast_pos.2 <| Nat.pos_of_ne_zero fun h => by
    have : m = 0 := by simpa [h] using hb.le (show m ∈ S from ⟨p, natCast_mem _ _, hm⟩)
    exact (isC p (O := O) (K := K)).norm_p.ne (by simpa [this] using hm)
  generalize (b.natAbs : ℤ) = a at hb ha0
  obtain ⟨π, hπ, hn⟩ : a ∈ S := hb ▸ AddSubgroup.mem_zmultiples a
  refine ⟨π, fun g hg => hπ ⟨g, hg⟩, fun h => (zpow_pos hr0 a).ne (by simpa [h] using hn),
    hn ▸ zpow_lt_one₀ hr0 hr1 ha0, fun c h0 hc => ?_⟩
  obtain ⟨z, hz, e⟩ := exists_norm_eq_fixed (p := p) hU h0 hc
  obtain ⟨n, hn'⟩ := hr z (fun g => hz g g.2) fun h => h0 (by simpa [h] using e.symm)
  obtain ⟨j, rfl⟩ := hb.le (show n ∈ S from ⟨z, fun g => hz g g.2, hn'⟩)
  exact ⟨j, by rw [← e, hn', hn, ← zpow_mul, mul_comm]; rfl⟩

theorem mem_kbar_of_fixed (U : Subgroup (GalK K)) (hU : IsOpen (U : Set (GalK K)))
    {x : PreTilt R p} (h : ∀ g ∈ U ⊓ inertia O K, tiltGaloisAction₂ p O K g x = x) : x ∈ kbar p O K := by
  obtain ⟨y, hy, hxy⟩ := exists_kbar_near (p := p) (sharp p R C x) (norm_sharp_le x)
  obtain ⟨π, -, hπ0, hπ, hU⟩ := exists_unif (p := p) (O := O) U hU
  suffices x - y = 0 from sub_eq_zero.1 this ▸ hy
  by_contra h0
  replace hxy := norm_sharp_sub_lt.2 hxy
  have hpos := norm_pos_iff.2 (show sharp p R C (x - y) ≠ 0 from mt sharp_eq_zero.1 h0)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hπ
  have h1 : ‖sharp p R C (rt n (x - y))‖ ^ p ^ n = ‖sharp p R C (x - y)‖ := by
    rw [← norm_pow, ← map_pow, tiltRoot_pow₃]
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨m, hm⟩ := hU (sharp p R C (rt n (x - y))) (fun e => hpos.ne (by rw [← h1, e, norm_zero, zero_pow (by positivity)]))
    fun g hg => by
      rw [← sharp_smul]
      refine congrArg _ ((iterateFrobeniusEquiv _ p n).injective ?_)
      simp only [iterateFrobeniusEquiv_def, ← smul_pow', tiltRoot_pow₃, smul_sub, smul_kbar hg.2 hy]
      exact congrArg (· - y) (h g hg)
  have hπ' : 0 < ‖toC O K π‖ := by simpa using hπ0
  rw [hm, ← zpow_natCast, ← zpow_mul] at h1
  rw [← h1, zpow_lt_one_iff_right_of_lt_one₀ hπ' hπ] at hxy
  rw [← h1, ← zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ hπ' hπ] at hn
  have : (n : ℤ) < (p ^ n : ℕ) := by exact_mod_cast Nat.lt_pow_self hp
  have : 0 < m := pos_of_mul_pos_left hxy (Int.natCast_nonneg _)
  nlinarith

theorem mem_kbar {x : PreTilt R p} : x ∈ kbar p O K ↔ ∀ g ∈ inertia O K, tiltGaloisAction₂ p O K g x = x :=
  ⟨fun h _ hg => smul_kbar hg h, fun h => mem_kbar_of_fixed ⊤ isOpen_univ fun g hg => h g hg.2⟩

end PeriodRingTheory
