import Gln.Reciprocity.LocalLanglands.Compatibility.Interface
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory.RankOneCase
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction LocalLanglandsCorrespondence
open CharactersWithLocalConditions (Fld Gal G Zb)
open AutomorphyLiftingStatement (Off)
open AutomorphicTensorProduct (CF Isob satI SphI twI cf und)
variable {k : Fld} [NumberField k]

theorem ex_prime (v : AutomorphicTensorProduct.Pl k) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := by
  have hn := Ideal.absNorm_mem v.asIdeal
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  generalize Ideal.absNorm v.asIdeal = n at hn h1 h0
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have pp := Nat.minFac_prime h1
    rw [hm, Nat.cast_mul] at hn
    rcases v.isPrime.mem_or_mem hn with h | h
    · exact ⟨_, pp, h⟩
    · have m0 : m ≠ 0 := fun e => h0 (by rw [hm, e, mul_zero])
      have m1 : m ≠ 1 := fun e => by
        rw [e, Nat.cast_one] at h
        exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
      exact ih m (by nlinarith [pp.two_le, Nat.pos_of_ne_zero m0]) h m1 m0
theorem off_of_ev {Q : AutomorphicTensorProduct.Pl k → Prop} (h : ∀ᶠ v in cofinite, Q v) :
    ∃ B : Finset ℕ, ∀ P hP, Off B P → Q (PolarisedDeformation.pt k P hP).v := by
  choose p pp hp using ex_prime (k := k)
  have hf : {v | ¬ Q v}.Finite := Filter.eventually_cofinite.1 h
  refine ⟨hf.toFinset.image p, fun P hP o => ?_⟩
  by_contra q
  have m : (PolarisedDeformation.pt k P hP).v ∈ hf.toFinset := hf.mem_toFinset.2 q
  refine o _ (Finset.mem_image_of_mem p m) (pp _) ?_
  exact (LB.mem_pt (k := k) (hP := hP)).1 (hp _)
theorem place_pt_ptV (v : AutomorphicTensorProduct.Pl k) : (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max).v = v :=
  IsDedekindDomain.HeightOneSpectrum.ext (ptV k v).ov
theorem ev_of_off {Q : AutomorphicTensorProduct.Pl k → Prop} {B : Finset ℕ} (h : ∀ P hP, Off B P → Q (PolarisedDeformation.pt k P hP).v) : ∀ᶠ v in cofinite, Q v :=
  (LB.PrimesOverFinset₂ k B).eventually_cofinite_notMem.mono fun v hv => by
    have := h _ (ptV k v).max (LB.not_mem_badPlaces_iff.1 hv)
    rwa [place_pt_ptV] at this
theorem sph_ev (I : AutomorphicTensorProduct.In) (A : Isob k) : ∀ᶠ v in cofinite, SphI A v := by
  induction A using Multiset.induction_on with
  | empty => exact .of_forall fun v π m => by simp at m
  | cons π A ih =>
    rcases isEmpty_or_nonempty (AutomorphicTensorProduct.Pl k) with e | ⟨⟨v⟩⟩
    · exact .of_forall fun v => e.elim v
    filter_upwards [ih, (I.glob k _ π.f v π.2).2.2.2.2.2.2.2.2.2.2.2.2] with v a b ρ m
    rcases Multiset.mem_cons.1 m with rfl | m
    exacts [b, a ρ m]
theorem real_unique (I : AutomorphicTensorProduct.In) {A A' : Isob k} {Θ : Ideal Zb → G → ℂ} (h : LocalLanglandsCorrespondence.Real A Θ) (h' : LocalLanglandsCorrespondence.Real A' Θ) : A = A' := by
  obtain ⟨u, B, hB⟩ := h
  obtain ⟨u', B', hB'⟩ := h'
  refine I.smo k A A' u u' (ev_of_off (Q := fun v => satI A v = satI A' v) (B := B ∪ B') fun P hP o => psum_inj fun m => ?_)
  obtain ⟨f, d, -⟩ := LocalCoefficients.wlf.weil.phi (PolarisedDeformation.pt k P hP)
  have dm : deg k P (Phi k P ^ m) = -(m : ℤ) :=
    (deg_pow LocalCoefficients.wlf.weil (PolarisedDeformation.pt k P hP) f m).trans (by rw [d]; ring)
  have e := (hB P hP (fun p a => o p (Finset.mem_union_left _ a)) (Phi k P ^ m) (pow_mem f m)).symm.trans
    (hB' P hP (fun p a => o p (Finset.mem_union_right _ a)) (Phi k P ^ m) (pow_mem f m))
  simpa only [dm, neg_neg, zpow_natCast] using e
theorem hq_eq_chQ_loc (χ : Hecke k) {P : Ideal Zb} (hP : P.IsMaximal) : hq χ P = chQ (PolarisedDeformation.pt k P hP) (χ.loc _) := dif_pos hP
theorem q_pt (P : Ideal Zb) (hP : P.IsMaximal) : (PolarisedDeformation.pt k P hP).q = (ptV k (PolarisedDeformation.pt k P hP).v).q :=
  (LocalCoefficients.wlf.weil.phi (PolarisedDeformation.pt k P hP)).2.2.2.trans (LocalCoefficients.wlf.weil.phi (ptV k (PolarisedDeformation.pt k P hP).v)).2.2.2.symm
theorem nu_pt (P : Ideal Zb) (hP : P.IsMaximal) (z : ℂ) : nu (PolarisedDeformation.pt k P hP) z = (nu (ptV k (PolarisedDeformation.pt k P hP).v) z :) :=
  MonoidHom.ext fun a => Units.ext (congrArg (fun q : ℕ => (q : ℂ) ^ (-(WeilDeligneTheory.F.od a : ℂ) * z)) (q_pt P hP))
theorem artin (χ : Hecke k) (f : IsOfFinOrder χ.χ) : ∃ (l : Gal k →* ℂˣ) (N : Fld), FiniteDimensional ℚ N ∧
    (∀ g : Gal k, (g : G) ∈ Gal N → l g = 1) ∧ ∀ P hP, restrictConjCharacter (PolarisedDeformation.pt k P hP).W 1 (subgroupExtendByZero₃ fun g => (l g : ℂ)) = hq χ P := by
  obtain ⟨r, r0, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 f
  obtain ⟨l, N, fN, hN, a⟩ := PotentialAutomorphyCyclicTowers.exists_artinCharacter_of_finite_order LocalCoefficients.wlf χ r0 fun x => DFunLike.congr_fun hr x
  refine ⟨l, N, fN, hN, fun P hP => ?_⟩
  have c : Continuous l := continuous_of_continuousAt_one l (continuousAt_const.congr (f := fun _ => 1) (by
    filter_upwards [((CharactersWithLocalConditions.isOpen_Gal N).preimage continuous_subtype_val).mem_nhds (one_mem (Gal N))] with g hg
    exact (hN g hg).symm))
  rw [hq_eq_chQ_loc χ hP]
  funext g
  by_cases hg : g ∈ (PolarisedDeformation.pt k P hP).W
  · have g2 : g ∈ Gal k := ((LocalCoefficients.wlf.weil.le (PolarisedDeformation.pt k P hP)).2 hg).2
    have h3 : ∀ b, IsLocalIdeleAtFinitePlace (k := k) (PolarisedDeformation.pt k P hP).v b (localIdeleEmbedding₂ (K := k) (PolarisedDeformation.pt k P hP).v b) := fun b =>
      ⟨rfl, ev_update_self _ 1 b.val, fun w hw => ev_update_ne hw 1 b.val⟩
    have h4 := (LocalCoefficients.wlf.hecke.spec k ℂˣ l c).2.2.2 (PolarisedDeformation.pt k P hP).v P hP (PolarisedDeformation.pt k P hP).ov ⟨g, hg⟩ ⟨g, g2⟩ _ rfl (h3 _)
    have h5 : χ.loc (PolarisedDeformation.pt k P hP).v (weilReciprocityMap (PolarisedDeformation.pt k P hP) ⟨g, hg⟩) = l ⟨g, g2⟩ := (χ.loc_apply _ _).trans ((a _).trans h4)
    rw [chQ, restrictConjCharacter, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ hg]
    simp only [inv_one, one_mul, mul_one]
    exact (subgroupExtendByZero_of_mem₂ _ g2).trans (congrArg Units.val h5.symm)
  · rw [chQ, restrictConjCharacter, subgroupExtendByZero_of_not_mem _ hg, subgroupExtendByZero_of_not_mem _ hg]
theorem unitary_hecke_mul₂ {a b : Hecke k} (ha : UH a) (hb : UH b) : UH (a.mul b) := fun x => by
  show ‖((a.χ x * b.χ x : ℂˣ) : ℂ)‖ = 1
  rw [Units.val_mul, norm_mul, ha x, hb x, one_mul]
theorem loc_mul (a b : Hecke k) (v) : (a.mul b).loc v = a.loc v * b.loc v := MonoidHom.ext fun x => LocalCoefficients.Lift.mul_loc a b v x
theorem loc_one (v) : (Hecke.one k).loc v = 1 := MonoidHom.ext fun x => (Hecke.one k).loc_apply v x
theorem chQ_mul_apply (x : Pt) (a b : Chr x) (g : G) : chQ x (a * b) g = chQ x a g * chQ x b g := by
  by_cases hg : g ∈ x.W
  · simp only [chQ, subgroupExtendByZero_of_mem₂ _ hg, MonoidHom.mul_apply, Units.val_mul]
  · simp only [chQ, subgroupExtendByZero_of_not_mem _ hg, mul_zero]
theorem heckeCharacterValue_mul (a b : Hecke k) {P : Ideal Zb} (hP : P.IsMaximal) (g : G) : hq (a.mul b) P g = hq a P g * hq b P g :=
  (congrFun ((hq_eq_chQ_loc _ hP).trans (congrArg (chQ (PolarisedDeformation.pt k P hP)) (loc_mul a b _))) g).trans
    ((chQ_mul_apply _ _ _ g).trans (congrArg₂ (· * ·) (congrFun (hq_eq_chQ_loc a hP) g).symm (congrFun (hq_eq_chQ_loc b hP) g).symm))
theorem hq_ne (a : Hecke k) {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∈ (PolarisedDeformation.pt k P hP).W) : hq a P g ≠ 0 := fun e =>
  Units.ne_zero _ (((congrFun (hq_eq_chQ_loc a hP) g).trans (subgroupExtendByZero_of_mem₂ _ hg)).symm.trans e)
theorem hq_eq_zero_of_notMem (a : Hecke k) {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∉ (PolarisedDeformation.pt k P hP).W) : hq a P g = 0 :=
  (congrFun (hq_eq_chQ_loc a hP) g).trans (subgroupExtendByZero_of_not_mem _ hg)
theorem nrm_val (x : Pt) (z : ℂ) {g : G} (hg : g ∈ x.W) {q : ℂ} {t : Multiset ℂ} (e : q = x.q) (ht : t = {q ^ (-z)}) :
    (WeilDeligneTheory.triv x.W * nrm x.k x.P z) g = (t.map (· ^ (-deg x.k x.P g))).sum := by
  rw [ht, e, Multiset.map_singleton, Multiset.sum_singleton, Pi.mul_apply, WeilDeligneTheory.triv, subgroupExtendByZero_of_mem₂ _ hg, one_mul, nrm, ← Complex.cpow_int_mul]
  congr 1
  push_cast
  ring
theorem fin_of_pow {x : Pt} {μ : Chr x} {N : ℕ} (hN : 0 < N) (h : ∀ g ∈ x.W, chQ x μ g ^ N = 1) : IsOfFinOrder μ :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, MonoidHom.ext fun u => by
    obtain ⟨w, rfl⟩ := LocalCoefficients.wlf.rc.surj x u
    have := h w w.2
    simp only [chQ, subgroupExtendByZero_of_mem₂ _ w.2] at this
    exact Units.ext (by simpa using this)⟩
def ch1 (w₀ : AutomorphicTensorProduct.Pl k) (c : Chr (ptV k w₀)) (w : AutomorphicTensorProduct.Pl k) : Chr (ptV k w) := if h : w = w₀ then h ▸ c else 1
theorem ch1_self (w₀ : AutomorphicTensorProduct.Pl k) (c : Chr (ptV k w₀)) : ch1 w₀ c w₀ = c := dif_pos rfl
theorem ch1_ne {w₀ w : AutomorphicTensorProduct.Pl k} (c : Chr (ptV k w₀)) (h : w ≠ w₀) : ch1 w₀ c w = 1 := dif_neg h
theorem continuous_ch1_and_isOfFinOrder {w₀ : AutomorphicTensorProduct.Pl k} {c : Chr (ptV k w₀)} (hc : Continuous c) (hf : IsOfFinOrder c) (w : AutomorphicTensorProduct.Pl k) :
    Continuous (ch1 w₀ c w) ∧ IsOfFinOrder (ch1 w₀ c w) := by
  by_cases h : w = w₀
  · subst h; rw [ch1_self]; exact ⟨hc, hf⟩
  · rw [ch1_ne c h]; exact ⟨continuous_const, IsOfFinOrder.one⟩

end LocalLanglandsTheory.RankOneCase
