import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedLimits
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace WeightStepValidity
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

theorem parameterValue_eq_algebraMap (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) (hA : RingAndLocalBaseConditions b x) (n : Fin r → ℕ) (i : Fin r) :
    parameterValues b.A.R b.ϖ' x.c₁ n i = algebraMap (OE E) b.A.R (x.ϖ ^ x.c₁ * (n i : OE E)) := by
  unfold parameterValues
  rw [hA.hϖ, ← hA.alg]
  congr 1
  simp [map_mul, map_pow, map_natCast]

theorem ends_eq {b : WeightChangeBaseData E L D Q J S r Λp} {x : Cx D Λp} (hA : RingAndLocalBaseConditions b x) {s : WeightChangeData₂ b} {k : ℕ}
    (h : s.Pre x k) (e : Fin 2) (i : Fin r) :
    (if e = 0 then s.C.Lf.e₀ i else s.C.Lf.e₁ i) = algebraMap (OE E) b.A.R (s.R.dg e (s.R.σR i)) := by
  have hE : (if e = 0 then s.C.Lf.e₀ i else s.C.Lf.e₁ i) = parameterValues b.A.R b.ϖ' x.c₁ (s.R.nE e) i := by
    rw [← h.C.ends e]; split_ifs <;> rfl
  rw [hE, parameterValue_eq_algebraMap b x hA, h.R.σv]

theorem alg_inj (b : WeightChangeBaseData E L D Q J S r Λp) {o o' : OE E}
    (h : algebraMap (OE E) b.A.R o = algebraMap (OE E) b.A.R o') : o = o' := by
  have e : ∀ a : OE E, (MvPowerSeries.constantCoeff : b.A.R →+* OE E) (algebraMap (OE E) b.A.R a) = a := fun a => rfl
  rw [← e o, ← e o', h]

theorem step_depth_lower_bound {x : Cx D Λp} {k : ℕ} (hk : k ≤ x.Kn) (hc : (x.Kn + 6) * x.bb + 4 ≤ x.c) :
    4 * x.bb + 4 ≤ x.cs k := by
  have h1 : (k + 6) * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
  have h2 : (k + 6) * x.bb = (k + 1) * x.bb + 5 * x.bb := by ring
  unfold Cx.cs; omega

theorem c_of {x : Cx D Λp} (hc : (x.Kn + 6) * x.bb + 4 ≤ x.c) : 4 * x.bb + 4 ≤ x.c := by
  have h1 : 4 * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
  omega

theorem weightSet_ok_of_pre (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) (hN : Need b x) (s : WeightChangeData₂ b) (k : ℕ)
    (h : s.Pre x k) : (s.W x k).Ok := by
  have hfo := hN.H.fo s.R.ν₀ 0 x.c (c_of hN.A.ck.1) hN.A.ck.2
  have hη : ∀ i j, s.G.aE (b.𝒜.η i j) = s.G.g' (b.Z.η i j) := by
    intro i j
    have h1 : b.sA (MvPowerSeries.X i) = b.𝒜.η i j := (hfo.sη i j).2
    have h2 : b.sZ (MvPowerSeries.X i) = b.Z.η i j := (hfo.sη i j).1
    rw [← h1, h.G.sE, h2]
  have huc : s.R.uc ≠ 0 := by
    intro h0
    apply h.R.ne 0 b.LocalRingAtRank.t0c
    show ((s.R.uc : OE E) : Ql l) = 0
    rw [h0]; simp
  refine
  { fd := hN.A.fd
    unif := hfo.unif
    cN := ⟨step_depth_lower_bound h.hk hN.A.ck.1, le_trans (Nat.sub_le _ _) hN.A.ck.2, hfo.cN.2.2⟩
    disc := hfo.disc
    push := h.G.push
    pushU := h.G.pushU
    quasiProjective := h.G.quasiProjective
    aη := hη
    aσ := fun i => ?_
    ae := fun e i => ?_
    tanK := h.R.tanK
    k1 := h.R.k1
    operatorEqImage := fun t => rfl
    rtU := h.R.rtU
    rtExt := h.R.rtExt
    aO := fun o => s.G.aE.commutes o
    ec := fun e i => ends_eq hN.A h e i
    hu := ⟨rfl, huc⟩
    aU := ?_
    adjoin_dense₂ := ?_
    refX := ?_
    curve := h.G.curve }
  · show s.G.aE (s.C.Lf.σ i) = s.G.f' (s.R.σR i)
    rw [h.C.hσ]; exact h.G.aσ i
  · show s.G.aE (if e = 0 then s.C.Lf.e₀ i else s.C.Lf.e₁ i) = _
    rw [ends_eq hN.A h e i]; exact s.G.aE.commutes _
  · show s.G.aE (slopeElement b s.R.uc) = s.G.f' (s.R.bR b.LocalRingAtRank.t0c)
    rw [h.R.uy]; unfold slopeElement
    simp [map_mul, map_add, h.G.ay]
  · show ∀ (a : b.A.R) (K : ℕ), ∃ a' ∈ Algebra.adjoin (OE E) ((Set.range fun ib : Fin q × Fin 1 => b.𝒜.η ib.1 ib.2) ∪
      Set.range s.C.Lf.σ ∪ {b.y}), a - a' ∈ maximalIdeal b.A.R ^ K
    rw [h.C.hσ]; exact hN.A.adjoin_dense₂ s.R.a
  · intro e he y p β hy hRef hβ hρ hσ'
    have he' : e ∈ s.C.Lf.Cls := he
    rw [h.C.cls] at he'
    obtain ⟨n, hG, rfl⟩ := he'
    have hex : ∃ n' : Fin r → ℕ, (∀ ε, Antitone (wtN s.R.ν₀.1 s.R.dir n' ε)) ∧
        parameterValues b.A.R b.ϖ' x.c₁ n = parameterValues b.A.R b.ϖ' x.c₁ n' := ⟨n, hG.1, rfl⟩
    have hR2 : b.Pd.IsLimitOfRefinedPoints (IsDominatedWeight (wtN s.R.ν₀.1 s.R.dir hex.choose)) (wtN s.R.ν₀.1 s.R.dir hex.choose)
        (y : D.R₀.R →+* Ql l) (fun t => p (s.R.bR t)) := by
      have h3 : StepRefinementRelation b (s.R.μc x (parameterValues b.A.R b.ϖ' x.c₁ n)) y (fun t => p (s.R.bR t)) := hRef
      unfold StepRefinementRelation WeightChangeLocalGaloisData.μc at h3
      rw [dif_pos hex] at h3
      exact h3
    refine h.R.refX hex.choose y p β hex.choose_spec.1 hR2 hβ hρ fun i => ?_
    obtain ⟨o, ho, hp⟩ := hσ' i
    have h4 : parameterValues b.A.R b.ϖ' x.c₁ hex.choose i = algebraMap (OE E) b.A.R o := by
      rw [← hex.choose_spec.2]; exact ho
    rw [parameterValue_eq_algebraMap b x hN.A] at h4
    exact hp.trans (congrArg (fun o : OE E => ((o : OE E) : Ql l)) (alg_inj b h4).symm)

theorem acc_of (hAcc : ChangeOfWeight.T.PowerSeriesAccumulation) (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) (hN : Need b x) (s : WeightChangeData₂ b)
    (k : ℕ) (h : s.Pre x k) : WeightAccumulationHypothesis (s.W x k) := by
  have hfo := hN.H.fo s.R.ν₀ 0 x.c (c_of hN.A.ck.1) hN.A.ck.2
  intro sf t M ht f hf
  have := b.LM.ft
  obtain ⟨n, y, hG, hlt, hd, hy⟩ := hAcc l E x.ϖ b.LM.Emb Rank.r r s.C.h x.c₁ s.R.Sv s.R.ν₀.1 s.R.dir
    (s.R.nE sf) t M hN.A.fd hfo.unif s.R.ν₀.2 h.R.off h.R.str ht f hf
  refine ⟨fun i => x.ϖ ^ x.c₁ * (n i : OE E), y, ?_, fun i hi => ?_, fun j i hij => ?_, hy⟩
  · show (fun i => algebraMap (OE E) b.A.R (x.ϖ ^ x.c₁ * (n i : OE E))) ∈ s.C.Lf.Cls
    rw [h.C.cls]
    exact ⟨n, hG, funext fun i => (parameterValue_eq_algebraMap b x hN.A n i).symm⟩
  · show x.ϖ ^ x.c₁ * (n i : OE E) = s.R.dg sf (s.R.σR i)
    rw [h.R.σv, hlt i hi]
  · show x.ϖ ^ x.c₁ * (n i : OE E) - s.R.dg sf (s.R.σR i) = x.ϖ ^ M * _
    rw [h.R.σv]; exact hd j i hij

end WeightStepValidity
end UnitaryCusps

namespace ChangeOfWeight.WeightChangeSteps
theorem weightStep_valid_of_accumulation (hAcc : ChangeOfWeight.T.PowerSeriesAccumulation) : T.StepSettingValid := by
  intro _ l _ E L _ _ q D Q J S r Λp b x hN s k h
  exact ⟨UnitaryCusps.WeightStepValidity.weightSet_ok_of_pre b x hN s k h, UnitaryCusps.WeightStepValidity.acc_of hAcc b x hN s k h⟩
end ChangeOfWeight.WeightChangeSteps
end
end
section

open scoped Classical
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter Topology
open IwahoriModel (Rank)

noncomputable section
namespace UnitaryCusps.WeightStepGenericity
variable {l : ℕ} [Fact l.Prime] {S : Type} [Fintype S] (T : Finset S) (x : S → Ql l) {m : ℕ}

def monoPart (lam : S → Fin m → ℤ) (k : ℕ) : Ql l :=
  ∏ e ∈ T, x e ^ (∑ a ∈ Finset.univ.filter (fun a : Fin m => a.val < k), lam e a.rev)
def stepRat (lam : S → Fin m → ℤ) (a : Fin m) : Ql l := ∏ e ∈ T, x e ^ lam e a.rev
def uVal (lam : S → Fin m → ℤ) (w : ℕ → Ql l) (k : ℕ) : Ql l := w k * monoPart T x lam k
def GenCond (q : Ql l) (lam : S → Fin m → ℤ) (w : ℕ → Ql l) : Prop :=
  (∀ k ≤ m, uVal T x lam w k ≠ 0) ∧ ∀ a < m, ∀ b < m, a ≠ b →
    q ^ a * uVal T x lam w (a + 1) / uVal T x lam w a ≠ q * (q ^ b * uVal T x lam w (b + 1) / uVal T x lam w b)
def valRat (q : Ql l) (v : Fin (m + 1) → Ql l) (a : Fin m) : Ql l := q ^ (a : ℕ) * (v a.succ / v a.castSucc)

variable {T x}

theorem monoPart_ne (hx : ∀ e ∈ T, x e ≠ 0) (lam : S → Fin m → ℤ) (k : ℕ) : monoPart T x lam k ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun e he => zpow_ne_zero _ (hx e he)

theorem stepRat_ne (hx : ∀ e ∈ T, x e ≠ 0) (lam : S → Fin m → ℤ) (a : Fin m) : stepRat T x lam a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun e he => zpow_ne_zero _ (hx e he)

theorem monoPart_succ (hx : ∀ e ∈ T, x e ≠ 0) (lam : S → Fin m → ℤ) (a : ℕ) (ha : a < m) :
    monoPart T x lam (a + 1) = monoPart T x lam a * stepRat T x lam ⟨a, ha⟩ := by
  unfold monoPart stepRat
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e he => ?_
  rw [← zpow_add₀ (hx e he)]
  congr 1
  have hs : Finset.univ.filter (fun a' : Fin m => a'.val < a + 1) =
      insert ⟨a, ha⟩ (Finset.univ.filter (fun a' : Fin m => a'.val < a)) := by
    ext a'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hs, Finset.sum_insert (by simp), add_comm]

theorem ratio (hx : ∀ e ∈ T, x e ≠ 0) {lam : S → Fin m → ℤ} {w : ℕ → Ql l} (q : Ql l) {a : ℕ} (hw : w a ≠ 0)
    (ha : a < m) : q ^ a * uVal T x lam w (a + 1) / uVal T x lam w a =
      valRat q (fun k : Fin (m + 1) => w k) ⟨a, ha⟩ * stepRat T x lam ⟨a, ha⟩ := by
  have hP := monoPart_ne hx lam a
  have hR := stepRat_ne hx lam ⟨a, ha⟩
  unfold uVal valRat
  rw [monoPart_succ hx lam a ha]
  show q ^ a * (w (a + 1) * (monoPart T x lam a * stepRat T x lam ⟨a, ha⟩)) / (w a * monoPart T x lam a) =
    q ^ a * (w (a + 1) / w a) * stepRat T x lam ⟨a, ha⟩
  field_simp

theorem gc_of (hx : ∀ e ∈ T, x e ≠ 0) {q : Ql l} {lam : S → Fin m → ℤ} {w : ℕ → Ql l} (hw : ∀ k ≤ m, w k ≠ 0)
    (h : ∀ a b : Fin m, a ≠ b → valRat q (fun k : Fin (m + 1) => w k) a * stepRat T x lam a ≠
      q * (valRat q (fun k : Fin (m + 1) => w k) b * stepRat T x lam b)) : GenCond T x q lam w := by
  refine ⟨fun k hk => mul_ne_zero (hw k hk) (monoPart_ne hx lam k), fun a ha b hb hab => ?_⟩
  rw [ratio hx q (hw a ha.le) ha, ratio hx q (hw b hb.le) hb]
  exact h _ _ fun h' => hab (congrArg Fin.val h')

theorem gc_pair (hx : ∀ e ∈ T, x e ≠ 0) {q : Ql l} {lam : S → Fin m → ℤ} {w : ℕ → Ql l} (h : GenCond T x q lam w)
    (a b : Fin m) (hab : a ≠ b) : valRat q (fun k : Fin (m + 1) => w k) a * stepRat T x lam a ≠
      q * (valRat q (fun k : Fin (m + 1) => w k) b * stepRat T x lam b) := by
  have hw : ∀ k ≤ m, w k ≠ 0 := fun k hk => left_ne_zero_of_mul (h.1 k hk)
  have := h.2 a a.2 b b.2 fun h' => hab (Fin.ext h')
  rwa [ratio hx q (hw a a.2.le) a.2, ratio hx q (hw b b.2.le) b.2] at this

theorem stepRat_mul_eq_prod_mul (hx : ∀ e ∈ T, x e ≠ 0) (lam lam₀ : S → Fin m → ℤ) (a b : Fin m) :
    stepRat T x lam a * stepRat T x lam₀ b = (∏ e ∈ T, x e ^ ((lam e a.rev - lam₀ e a.rev) - (lam e b.rev - lam₀ e b.rev))) *
      (stepRat T x lam₀ a * stepRat T x lam b) := by
  unfold stepRat
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e he => ?_
  rw [← zpow_add₀ (hx e he), ← zpow_add₀ (hx e he), ← zpow_add₀ (hx e he)]
  congr 1
  ring

theorem normProd (h1 : ∀ e ∈ T, ‖x e‖ ≤ 1) (d : S → ℤ) (hd : ∀ e ∈ T, 0 ≤ d e) {e' : S} (he' : e' ∈ T) :
    ‖∏ e ∈ T, x e ^ d e‖ ≤ ‖x e'‖ ^ (d e').toNat := by
  have hf : ∀ e ∈ T, ‖x e ^ d e‖ = ‖x e‖ ^ (d e).toNat := fun e he => by
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (hd e he)
    rw [hk]; simp [norm_pow]
  rw [norm_prod, ← Finset.mul_prod_erase T _ he', hf e' he']
  refine mul_le_of_le_one_right (by positivity) (Finset.prod_le_one₀ (fun e _ => norm_nonneg _) fun e he => ?_)
  have he2 := Finset.mem_of_mem_erase he
  rw [hf e he2]; exact pow_le_one₀ (norm_nonneg _) (h1 e he2)

theorem prod_inv (hx : ∀ e ∈ T, x e ≠ 0) (d : S → ℤ) :
    (∏ e ∈ T, x e ^ d e) * ∏ e ∈ T, x e ^ (-d e) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun e he => by rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (hx e he))]

theorem normInt (z : ℤ) (N : ℕ) (h : ‖(z : Ql l)‖ ≤ (l : ℝ) ^ (-(N : ℤ))) : (l : ℤ) ^ N ∣ z := by
  have e2 : ‖(z : Ql l)‖ = ‖(z : ℚ_[l])‖ := by
    rw [← PadicAlgCl.norm_extends l (z : ℚ_[l])]; simp
  rw [e2] at h
  exact (Padic.norm_int_le_pow_iff_dvd z N).1 h


theorem near (hx : ∀ e ∈ T, x e ≠ 0 ∧ ‖x e‖ < 1) {q : Ql l} (hq : q ≠ 0) (lam₀ : S → Fin m → ℤ) (w₀ : ℕ → Ql l)
    (h₀ : GenCond T x q lam₀ w₀) : ∃ ε > (0 : ℝ), ∀ lam : S → Fin m → ℤ, (∀ e, Antitone (lam e)) → ∀ w : ℕ → Ql l,
      (∀ e i, ‖((lam e i - lam₀ e i : ℤ) : Ql l)‖ ≤ ε) → (∀ k, ‖w k - w₀ k‖ ≤ ε) → GenCond T x q lam w := by
  have hx0 : ∀ e ∈ T, x e ≠ 0 := fun e he => (hx e he).1
  have hw₀ : ∀ k ≤ m, w₀ k ≠ 0 := fun k hk => left_ne_zero_of_mul (h₀.1 k hk)
  have hp₀ := gc_pair hx0 h₀
  set v₀ : Fin (m + 1) → Ql l := fun k => w₀ k with hv₀
  have hv₀ne : ∀ k : Fin (m + 1), v₀ k ≠ 0 := fun k => hw₀ k (Nat.lt_succ_iff.1 k.2)
  have hc : ∀ a : Fin m, ContinuousAt (fun v : Fin (m + 1) → Ql l => valRat q v a) v₀ := fun a =>
    continuousAt_const.mul ((continuous_apply _).continuousAt.div (continuous_apply _).continuousAt (hv₀ne _))
  have hA₀ : ∀ a : Fin m, valRat q v₀ a ≠ 0 := fun a =>
    mul_ne_zero (pow_ne_zero _ hq) (div_ne_zero (hv₀ne _) (hv₀ne _))
  have ev : ∀ᶠ v in 𝓝 v₀, (∀ k, v k ≠ 0) ∧ (∀ a b : Fin m, a ≠ b →
      valRat q v a * stepRat T x lam₀ a ≠ q * (valRat q v b * stepRat T x lam₀ b)) ∧
      ∀ a, ‖valRat q v a‖ < 2 * ‖valRat q v₀ a‖ ∧ ‖valRat q v₀ a‖ < 2 * ‖valRat q v a‖ := by
    refine (Filter.eventually_all.2 fun k => (continuous_apply k).continuousAt.eventually_ne (hv₀ne k)).and
      ((Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_).and (Filter.eventually_all.2 fun a => ?_))
    · by_cases hab : a = b
      · exact Filter.Eventually.of_forall fun v h => absurd hab h
      · have hc2 : ContinuousAt (fun v => valRat q v a * stepRat T x lam₀ a - q * (valRat q v b * stepRat T x lam₀ b)) v₀ :=
          ((hc a).mul continuousAt_const).sub (continuousAt_const.mul ((hc b).mul continuousAt_const))
        filter_upwards [hc2.eventually_ne (sub_ne_zero.2 (hp₀ a b hab))] with v hv _
        exact sub_ne_zero.1 hv
    · have hn := (hc a).norm
      have hpos : 0 < ‖valRat q v₀ a‖ := norm_pos_iff.2 (hA₀ a)
      exact ((hn.eventually (gt_mem_nhds (by linarith : ‖valRat q v₀ a‖ < 2 * ‖valRat q v₀ a‖))).and
        (hn.eventually (lt_mem_nhds (by linarith : ‖valRat q v₀ a‖ / 2 < ‖valRat q v₀ a‖)))).mono
        fun v h => ⟨h.1, by linarith [h.2]⟩
  obtain ⟨ε₁, hε₁, hev⟩ := Metric.eventually_nhds_iff.1 ev
  have hpos1 : ∀ a, 0 < ‖valRat q v₀ a * stepRat T x lam₀ a‖ := fun a =>
    norm_pos_iff.2 (mul_ne_zero (hA₀ a) (stepRat_ne hx0 lam₀ a))
  have hpos2 : ∀ b, 0 < ‖q * (valRat q v₀ b * stepRat T x lam₀ b)‖ := fun b =>
    norm_pos_iff.2 (mul_ne_zero hq (mul_ne_zero (hA₀ b) (stepRat_ne hx0 lam₀ b)))
  have evn : ∀ᶠ n : ℕ in atTop, ∀ e ∈ T, ∀ a b : Fin m,
      4 * ‖valRat q v₀ a * stepRat T x lam₀ a‖ * ‖x e‖ ^ n < ‖q * (valRat q v₀ b * stepRat T x lam₀ b)‖ ∧
      4 * ‖q * (valRat q v₀ b * stepRat T x lam₀ b)‖ * ‖x e‖ ^ n < ‖valRat q v₀ a * stepRat T x lam₀ a‖ := by
    refine Filter.eventually_all.2 fun e => ?_
    by_cases he : e ∈ T
    · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (x e)) (hx e he).2
      refine (Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_).mono fun n h _ => h
      have t1 := ht.const_mul (4 * ‖valRat q v₀ a * stepRat T x lam₀ a‖)
      have t2 := ht.const_mul (4 * ‖q * (valRat q v₀ b * stepRat T x lam₀ b)‖)
      rw [mul_zero] at t1 t2
      exact (t1.eventually (gt_mem_nhds (hpos2 b))).and (t2.eventually (gt_mem_nhds (hpos1 a)))
    · exact Filter.Eventually.of_forall fun n h => absurd h he
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 evn
  have hl1 : (1 : ℤ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have evN : ∀ᶠ N : ℕ in atTop, (n₀ : ℤ) ≤ (l : ℤ) ^ N ∧ ∀ e i j, lam₀ e i - lam₀ e j < (l : ℤ) ^ N := by
    have ht := tendsto_pow_atTop_atTop_of_one_lt hl1
    exact (ht.eventually (eventually_ge_atTop _)).and (Filter.eventually_all.2 fun e => Filter.eventually_all.2
      fun i => Filter.eventually_all.2 fun j => ht.eventually (eventually_gt_atTop _))
  obtain ⟨N, hN1, hN2⟩ := evN.exists
  have hlN : (0 : ℤ) < (l : ℤ) ^ N := by positivity
  refine ⟨min (ε₁ / 2) ((l : ℝ) ^ (-(N : ℤ))), lt_min (by linarith) (zpow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _), ?_⟩
  intro lam hlam w hlw hww
  have hdv : ∀ e i, (l : ℤ) ^ N ∣ lam e i - lam₀ e i := fun e i => normInt _ _ ((hlw e i).trans (min_le_right _ _))
  obtain ⟨hwne, hpair, hnorm⟩ := hev (y := fun k : Fin (m + 1) => w k) (by
    refine lt_of_le_of_lt ((dist_pi_le_iff (by linarith)).2 fun k => ?_) (half_lt_self hε₁)
    rw [dist_eq_norm]; exact (hww k).trans (min_le_left _ _))
  refine gc_of hx0 (fun k hk => hwne ⟨k, Nat.lt_succ_of_le hk⟩) fun a b hab heq => ?_
  set vw : Fin (m + 1) → Ql l := fun k => w k
  set d : S → ℤ := fun e => (lam e a.rev - lam₀ e a.rev) - (lam e b.rev - lam₀ e b.rev) with hd
  have hid : stepRat T x lam a * stepRat T x lam₀ b = (∏ e ∈ T, x e ^ d e) * (stepRat T x lam₀ a * stepRat T x lam b) :=
    stepRat_mul_eq_prod_mul hx0 lam lam₀ a b
  have hRb := stepRat_ne hx0 lam b
  have key : valRat q vw a * (∏ e ∈ T, x e ^ d e) * stepRat T x lam₀ a = q * (valRat q vw b * stepRat T x lam₀ b) := by
    apply mul_right_cancel₀ hRb
    calc valRat q vw a * (∏ e ∈ T, x e ^ d e) * stepRat T x lam₀ a * stepRat T x lam b
        = valRat q vw a * (stepRat T x lam a * stepRat T x lam₀ b) := by rw [hid]; ring
      _ = (valRat q vw a * stepRat T x lam a) * stepRat T x lam₀ b := by ring
      _ = q * (valRat q vw b * stepRat T x lam b) * stepRat T x lam₀ b := by rw [heq]
      _ = q * (valRat q vw b * stepRat T x lam₀ b) * stepRat T x lam b := by ring
  have hddv : ∀ e, (l : ℤ) ^ N ∣ d e := fun e => dvd_sub (hdv e _) (hdv e _)
  by_cases hall : ∀ e ∈ T, d e = 0
  · have h1 : (∏ e ∈ T, x e ^ d e) = 1 := Finset.prod_eq_one fun e he => by rw [hall e he, zpow_zero]
    rw [h1, mul_one] at key
    exact hpair a b hab key
  simp only [not_forall, exists_prop] at hall
  obtain ⟨e', he', hde'⟩ := hall
  have hrev : a.rev ≠ b.rev := fun h => hab (Fin.rev_injective h)
  have hx1 : ∀ e ∈ T, ‖x e‖ ≤ 1 := fun e he => (hx e he).2.le
  rcases lt_or_gt_of_ne hrev with hlt | hlt
  · have hnn : ∀ e, 0 ≤ d e ∧ (d e ≠ 0 → (l : ℤ) ^ N ≤ d e) := fun e => by
      have h1 := hlam e hlt.le
      have h2 := hN2 e a.rev b.rev
      obtain ⟨c, hc⟩ := hddv e
      have h3 : -(l : ℤ) ^ N < d e := by simp only [hd]; linarith
      rw [hc] at h3 ⊢
      have h4 : -1 < c := by nlinarith
      refine ⟨mul_nonneg hlN.le (by omega), fun h5 => ?_⟩
      have : c ≠ 0 := by rintro rfl; simp at h5
      have : 1 ≤ c := by omega
      nlinarith
    have hb := normProd hx1 d (fun e _ => (hnn e).1) he'
    have hn := hn₀ (d e').toNat (by have := (hnn e').2 hde'; omega) e' he' a b
    have key' := congrArg norm key
    simp only [norm_mul] at hn key'
    have e1 : ‖valRat q vw a‖ * ‖∏ e ∈ T, x e ^ d e‖ * ‖stepRat T x lam₀ a‖ ≤
        (2 * ‖valRat q v₀ a‖) * ‖x e'‖ ^ (d e').toNat * ‖stepRat T x lam₀ a‖ := by
      gcongr; exact (hnorm a).1.le
    have e2 : ‖q‖ * (‖valRat q v₀ b‖ / 2 * ‖stepRat T x lam₀ b‖) ≤ ‖q‖ * (‖valRat q vw b‖ * ‖stepRat T x lam₀ b‖) := by
      gcongr; linarith [(hnorm b).2]
    linarith [hn.1]
  · have hnp : ∀ e, 0 ≤ -d e ∧ (d e ≠ 0 → (l : ℤ) ^ N ≤ -d e) := fun e => by
      have h1 := hlam e hlt.le
      have h2 := hN2 e b.rev a.rev
      obtain ⟨c, hc⟩ := hddv e
      have h3 : -(l : ℤ) ^ N < -d e := by simp only [hd]; linarith
      rw [hc] at h3 ⊢
      have h4 : c < 1 := by nlinarith
      have h4' : c ≤ 0 := by omega
      refine ⟨by nlinarith, fun h5 => ?_⟩
      have : c ≠ 0 := by rintro rfl; simp at h5
      have : c ≤ -1 := by omega
      nlinarith
    have hb := normProd hx1 (fun e => -d e) (fun e _ => (hnp e).1) he'
    beta_reduce at hb
    have hn := hn₀ (-d e').toNat (by have := (hnp e').2 hde'; omega) e' he' a b
    have key2 : valRat q vw a * stepRat T x lam₀ a = q * (valRat q vw b * stepRat T x lam₀ b) * ∏ e ∈ T, x e ^ (-d e) := by
      rw [← key]
      have := prod_inv hx0 d
      linear_combination -(valRat q vw a * stepRat T x lam₀ a) * this
    have key' := congrArg norm key2
    simp only [norm_mul] at hn key'
    have e1 : ‖q‖ * (‖valRat q vw b‖ * ‖stepRat T x lam₀ b‖) * ‖∏ e ∈ T, x e ^ (-d e)‖ ≤
        ‖q‖ * ((2 * ‖valRat q v₀ b‖) * ‖stepRat T x lam₀ b‖) * ‖x e'‖ ^ (-d e').toNat := by
      gcongr; exact (hnorm b).1.le
    have e2 : ‖valRat q v₀ a‖ / 2 * ‖stepRat T x lam₀ a‖ ≤ ‖valRat q vw a‖ * ‖stepRat T x lam₀ a‖ := by
      gcongr; linarith [(hnorm a).2]
    linarith [hn.2]


theorem norm_lt_of_not_unit {E : Cf l} (y : OE E) (h : ¬ IsUnit y) : ‖(y : Ql l)‖ < 1 := by
  have hm := Subring.mem_inf.1 y.2
  have hy1 : ‖(y : Ql l)‖ ≤ 1 := by
    have h2 : Valued.v (y : Ql l) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 hm.2
    rw [PadicAlgCl.valuation_def] at h2; exact_mod_cast h2
  by_contra hge
  have heq : ‖(y : Ql l)‖ = 1 := le_antisymm hy1 (not_lt.1 hge)
  have hy0 : (y : Ql l) ≠ 0 := fun h0 => by rw [h0, norm_zero] at heq; exact zero_ne_one heq
  have hinv : (y : Ql l)⁻¹ ∈ OE E := by
    refine Subring.mem_inf.2 ⟨E.inv_mem hm.1, ?_⟩
    show Valued.v (y : Ql l)⁻¹ ≤ 1
    rw [PadicAlgCl.valuation_def]
    exact_mod_cast (show ‖(y : Ql l)⁻¹‖ ≤ 1 by rw [norm_inv, heq, inv_one])
  exact h ⟨⟨y, ⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hy0), Subtype.ext (inv_mul_cancel₀ hy0)⟩, rfl⟩

theorem phi_inj {p : ℕ} [Fact p.Prime] {O E' : Type} [CommRing O] [Field E'] [Algebra O E'] [Algebra ℚ_[p] E']
    {O' : Subring E'} {LB : ChangeOfWeight.LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E'} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LC) {δ δ' : LB.IwahoriTorusMonoid}
    (h : (D.φ δ : LC.G LB.m) = D.φ δ') : δ = δ' := by
  apply Subtype.ext
  ext i j
  apply D.op.injective
  funext v
  apply Subtype.ext
  rw [← D.φ_eq δ v i j, ← D.φ_eq δ' v i j, h]

theorem gc_congr {l : ℕ} [Fact l.Prime] {S : Type} [Fintype S] {T : Finset S} {x : S → Ql l} {m : ℕ} {q : Ql l}
    {lam : S → Fin m → ℤ} {w w' : ℕ → Ql l} (h : GenCond T x q lam w) (hw : ∀ k ≤ m, w' k = w k) :
    GenCond T x q lam w' := by
  have hu : ∀ k ≤ m, uVal T x lam w' k = uVal T x lam w k := fun k hk => by unfold uVal; rw [hw k hk]
  refine ⟨fun k hk => (hu k hk).symm ▸ h.1 k hk, fun a ha b hb hab => ?_⟩
  rw [hu (a + 1) ha, hu a ha.le, hu (b + 1) hb, hu b hb.le]
  exact h.2 a ha b hb hab

theorem embedding_uniformizer_ne_zero_and_norm_lt_one {l : ℕ} [Fact l.Prime] {E : Cf l} {O' : Subring E} {LB : ChangeOfWeight.LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime l (OE E) E}
    (D : PhiModuleTheory.D.LocalDataDictionary O' LB LC) (e : LB.Emb) :
    (((LB.τ e LB.ϖp : O') : E) : Ql l) ≠ 0 ∧ ‖(((LB.τ e LB.ϖp : O') : E) : Ql l)‖ < 1 := by
  have h1 := D.τ_eq e LB.ϖp
  rw [D.op_ϖ] at h1
  obtain ⟨y, hy⟩ := LC.τint (D.em e) _ (LC.mem (LC.pl (D.em e))).1
  have hnu := LC.τϖ (D.em e) y hy
  have hne : LC.τ (D.em e) (LC.ϖ (LC.pl (D.em e)) : LC.K _) ≠ 0 := (map_ne_zero _).2 (Units.ne_zero _)
  have hyx : (((LB.τ e LB.ϖp : O') : E) : Ql l) = (y : Ql l) := by rw [h1, ← hy]; rfl
  refine ⟨fun h0 => hne ?_, hyx ▸ norm_lt_of_not_unit y hnu⟩
  rw [← h1]; exact Subtype.ext h0

theorem absNorm_ne {l : ℕ} [Fact l.Prime] {K : Type} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : (Ideal.absNorm v.asIdeal : Ql l) ≠ 0 :=
  Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)

section
open ChangeOfWeight ArithmeticGroupCohomology
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}

theorem genericU_iff (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (lam : LB.Emb → Fin LB.m → ℤ) (val : LB.IwahoriDoubleCoset₃ → Ql l) :
    IsGenericOperatorValues W lam val ↔ ∀ (v : W.LA.V) (δ : ℕ → LB.IwahoriTorusMonoid), (∀ k ≤ LB.m, (W.D.φ (δ k) : W.LA.G LB.m) =
      W.LA.tor fun v' a => if v' = v ∧ a.val < k then 1 else 0) →
      GenCond (Finset.univ.filter fun e => W.LA.pl (W.D.em e) = v) (fun e => (((LB.τ e LB.ϖp : O') : E) : Ql l))
        (Ideal.absNorm (W.pa v).asIdeal : Ql l) lam (fun k => val (LB.cls (δ k))) := Iff.rfl

theorem genericU_of_near (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (lam₀ : LB.Emb → Fin LB.m → ℤ) (val₀ : LB.IwahoriDoubleCoset₃ → Ql l)
    (h₀ : IsGenericOperatorValues W lam₀ val₀) : ∃ ε > (0 : ℝ), ∀ lam : LB.Emb → Fin LB.m → ℤ, (∀ e, Antitone (lam e)) →
      ∀ val : LB.IwahoriDoubleCoset₃ → Ql l, (∀ e i, ‖((lam e i - lam₀ e i : ℤ) : Ql l)‖ ≤ ε) → (∀ t, ‖val t - val₀ t‖ ≤ ε) →
      IsGenericOperatorValues W lam val := by
  have hxe := fun e => embedding_uniformizer_ne_zero_and_norm_lt_one W.D e
  have h0' := (genericU_iff W lam₀ val₀).1 h₀
  have hv : ∀ v : W.LA.V, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ lam : LB.Emb → Fin LB.m → ℤ, (∀ e, Antitone (lam e)) →
      ∀ val : LB.IwahoriDoubleCoset₃ → Ql l, (∀ e i, ‖((lam e i - lam₀ e i : ℤ) : Ql l)‖ ≤ ε) → (∀ t, ‖val t - val₀ t‖ ≤ ε) →
      ∀ δ : ℕ → LB.IwahoriTorusMonoid, (∀ k ≤ LB.m, (W.D.φ (δ k) : W.LA.G LB.m) =
        W.LA.tor fun v' a => if v' = v ∧ a.val < k then 1 else 0) →
      GenCond (Finset.univ.filter fun e => W.LA.pl (W.D.em e) = v) (fun e => (((LB.τ e LB.ϖp : O') : E) : Ql l))
        (Ideal.absNorm (W.pa v).asIdeal : Ql l) lam (fun k => val (LB.cls (δ k))) := by
    intro v
    by_cases hex : ∃ δ : ℕ → LB.IwahoriTorusMonoid, ∀ k ≤ LB.m, (W.D.φ (δ k) : W.LA.G LB.m) =
        W.LA.tor fun v' a => if v' = v ∧ a.val < k then 1 else 0
    · obtain ⟨δv, hδv⟩ := hex
      obtain ⟨εv, hεv, hnear⟩ := near (fun e _ => hxe e) (absNorm_ne (W.pa v)) lam₀
        (fun k => val₀ (LB.cls (δv k))) (h0' v δv hδv)
      filter_upwards [Ioo_mem_nhdsGT hεv] with ε hε lam hlam val hl hu δ hδ
      have hag : ∀ k ≤ LB.m, δ k = δv k := fun k hk => phi_inj W.D ((hδ k hk).trans (hδv k hk).symm)
      exact gc_congr (hnear lam hlam (fun k => val (LB.cls (δv k)))
        (fun e i => (hl e i).trans hε.2.le) (fun k => (hu _).trans hε.2.le)) fun k hk => by rw [hag k hk]
    · exact Filter.Eventually.of_forall fun ε lam _ val _ _ δ hδ => absurd ⟨δ, hδ⟩ hex
  obtain ⟨ε, hε, hε0⟩ := ((Filter.eventually_all.2 hv).and
    (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi 0)).exists
  exact ⟨ε, hε0, fun lam hlam val hl hu => (genericU_iff W lam val).2 fun v δ hδ => hε v lam hlam val hl hu δ hδ⟩
end

end UnitaryCusps.WeightStepGenericity

namespace ChangeOfWeight.WeightChangeSteps

theorem genNear_of : T.GenNear := by
  intro _ l _ E L _ _ q D Q J S r Λp b x _ lam₀ u₀ h₀
  obtain ⟨ε, hε, h⟩ := UnitaryCusps.WeightStepGenericity.genericU_of_near b.W lam₀.1 u₀ h₀
  exact ⟨ε, hε, fun lam u hl hu => h lam.1 lam.2 u hl hu⟩

end ChangeOfWeight.WeightChangeSteps
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace WeightStepEnds
open ChangeOfWeight

theorem x_mem_max {σ R : Type} [CommRing R] [Nontrivial R] [IsLocalRing (MvPowerSeries σ R)] (i : σ) :
    (MvPowerSeries.X i : MvPowerSeries σ R) ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ R) := by
  rw [IsLocalRing.mem_maximalIdeal]
  intro hu
  have h0 := hu.map (MvPowerSeries.constantCoeff (σ := σ) (R := R))
  rw [MvPowerSeries.constantCoeff_X] at h0
  exact not_isUnit_zero h0

theorem kill_of_iso {A O N X : Type} [CommRing A] [CommRing O] [AddCommGroup N] [Module O N] [Algebra O A]
    [AddCommGroup X] [Module A X] {I : Ideal A} (ε : X ≃+ (N →ₗ[O] A ⧸ I))
    (hε : ∀ (a : A) x f, ε (a • x) f = Ideal.Quotient.mk I a * ε x f) {y : A} (hy : y ∈ I) (w : X) : y • w = 0 := by
  apply ε.injective
  rw [map_zero]
  ext f
  rw [hε, Ideal.Quotient.eq_zero_iff_mem.mpr hy, zero_mul]
  rfl

theorem sup_of_good {T : Type} [CommRing T] {Ob : Type 1} {𝒦 : ChangeOfWeight.DeltaFunctor T Ob} {V : Ob} {m : Ideal T} {δ : ℕ}
    (h : ChangeOfWeight.Good 𝒦 V m δ) : ∃ (P : Ideal T) (_ : P.IsPrime), P ≤ m ∧ 𝒦.Sup P V := by
  obtain ⟨ξ, hξ, hle, -, -, hchi⟩ := h
  refine ⟨ξ, hξ, hle, ?_⟩
  by_contra hn
  apply hchi
  unfold DeltaFunctor.chi alternatingLength
  apply Finset.sum_eq_zero
  intro j _
  have : lgP ξ (𝒦.K j V) = 0 := by
    by_contra h'
    exact hn ⟨j, h'⟩
  simp [this]

theorem unit_p {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
    (𝔇 : ChangeOfWeight.PatchedFunctor A Δ Tp U) (p : ℕ) : IsUnit ((p : ℕ) : 𝔇.Tr p) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := 𝔇.Tr p) ((p : ℕ) : ∀ n, 𝔇.H n)
  simpa [map_natCast] using this

section
open ChangeOfWeight ChangeOfWeight.WeightChangeSteps
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  {b : WeightChangeBaseData E L D Q J S r Λp} {x : Cx D Λp} {s : WeightChangeData₂ b}

theorem supEnds (hpc : ∀ e, PlainConeAtStandardModule b x s.R.uc s.C.𝒦 (s.R.lam e) (s.R.av e)) :
    ∀ (e : Fin 2) (z' : Tr b →+* Ql l) (P' : Ideal (Tr b)) (_ : P'.IsPrime), P' ≤ RingHom.ker z' →
      s.C.𝒦.Sup P' (s.R.EndCoefficientModule e) → ∃ (z : Tr b →+* Ql l) (P : Ideal (Tr b)) (_ : P.IsPrime), (PlainSetting b x).HeckeValuesAgree z' z ∧
        (∀ t, z (b.𝒜.𝔇.utT l t) = z' (b.𝒜.𝔇.utT l t)) ∧ P ≤ RingHom.ker z ∧ b.𝒜.𝒦₀.Sup P (s.R.EndCoefficientVariant e) ∧
        ringKrullDim (Tr b ⧸ P') ≤ ringKrullDim (Tr b ⧸ P) := by
  intro e z' P' hP' hle hsup
  have hq : ∃ (P : Ideal (Tr b)) (_ : P.IsPrime), P ≤ RingHom.ker z' ∧
      s.C.𝒦.Sup P (b.Vμ (s.R.lam e, s.R.av e, false)) := ⟨P', hP', hle, hsup⟩
  have h := (hpc e).2 z' hq
  have hz := h.choose_spec
  have hP := hz.2.2.2 P' hP' hle hsup
  exact ⟨h.choose, hP.choose, hP.choose_spec.choose, hz.1, hz.2.1, hP.choose_spec.choose_spec.1,
    hP.choose_spec.choose_spec.2.1, hP.choose_spec.choose_spec.2.2⟩

theorem plain_settings_at_ends (hN : Need b x) (k : ℕ) (hk : k ≤ x.Kn) : ∀ e : Fin 2,
    ((PlainSetting b x).upd (s.R.EndCoefficientVariant e) D.J (x.cs k - x.bb) x.dF 1).Ok (fun _ => 1) Q b.GaloisSubsetSequence x.δ x.c₀ b.aG x.ε₀ := by
  have hck := hN.A.ck
  have m1 : k * x.bb ≤ x.Kn * x.bb := Nat.mul_le_mul_right _ hk
  have e1 : (k + 1) * x.bb = k * x.bb + x.bb := by ring
  have e2 : (x.Kn + 6) * x.bb = x.Kn * x.bb + 6 * x.bb := by ring
  have hfo : 4 * x.bb + 4 ≤ x.cs k - x.bb := by unfold Cx.cs; omega
  have hfN : x.cs k - x.bb ≤ x.N := by unfold Cx.cs; omega
  exact fun e => hN.H.fo (s.R.lam e) (s.R.av e) _ hfo hfN

theorem atEnds (hN : Need b x) (k : ℕ) (hk : k ≤ x.Kn) (hat : AtEnd b x s.R k) :
    ∀ (e : Fin 2) (ξ : OPt b.Z.R) (z : Tr b →+* Ql l), ξ.comp b.Z.f = (s.R.dg e).comp s.R.ιR →
      (PlainSetting b x).Near x.p₀ (x.cs k - x.bb) ξ → (PlainSetting b x).HeckeGaloisLinkedPlain b.GaloisSubsetSequence z (OPt.pt ξ) →
      (∀ t, z (b.𝒜.𝔇.utT l t) = ((s.R.dg e (s.R.bR t) : OE E) : Ql l)) → b.𝒜.𝒦₀.Sup (RingHom.ker z) (s.R.EndCoefficientVariant e) →
      ((PlainSetting b x).upd (s.R.EndCoefficientVariant e) D.J (x.cs k - x.bb) x.dF 1).At (fun _ => 1) Q b.GaloisSubsetSequence x.c₀ x.hc b.aG x.ε₀ z ξ x.p₀ := by
  have m1 : k * x.bb ≤ x.Kn * x.bb := Nat.mul_le_mul_right _ hk
  have e1 : (k + 1) * x.bb = k * x.bb + x.bb := by ring
  have e3 : (x.Kn + 2) * x.bb = x.Kn * x.bb + 2 * x.bb := by ring
  have hcm : x.cm ≤ x.cs k - x.bb := by unfold Cx.cm Cx.cs; omega
  exact fun e ξ z ha hb hc hd hf => hat e _ ξ z hcm ha hb hc hd hf

end
end WeightStepEnds
end UnitaryCusps

namespace ChangeOfWeight.WeightChangeSteps
open UnitaryCusps.WeightStepEnds

set_option maxHeartbeats 4000000 in
theorem jnY_of (h1 : T.FibOf) (h2 : T.AnchoredAnnihilation) (h3 : T.LatIso) : T.JnY := by
  intro _ l _ E L _ _ q D Q J S r Λp b x hN s k hs hpc hat
  have hl : l.Prime := Fact.out
  have hck := hN.A.ck
  have hkK := hs.hk
  have m1 : k * x.bb ≤ x.Kn * x.bb := Nat.mul_le_mul_right _ hkK
  have e1 : (k + 1) * x.bb = k * x.bb + x.bb := by ring
  have e2 : (x.Kn + 6) * x.bb = x.Kn * x.bb + 6 * x.bb := by ring
  have e3 : (x.Kn + 2) * x.bb = x.Kn * x.bb + 2 * x.bb := by ring
  have hfo : 4 * x.bb + 4 ≤ x.cs k - x.bb := by unfold Cx.cs; omega
  have hfN : x.cs k - x.bb ≤ x.N := by unfold Cx.cs; omega
  have hcm : x.cm ≤ x.cs k - x.bb := by unfold Cx.cm Cx.cs; omega
  have h4 : 4 * x.bb + 4 ≤ x.c := by omega
  have kC := (h2 _ _ _ _ b.𝒜.𝔇 l hl b.LocalRingAtRank.t0c (slopeElement b s.R.uc) s.C.𝒦 (Or.inl hs.C.isAnchoredToCones₂)).2.1
  have k0 := (h2 _ _ _ _ b.𝒜.𝔇 l hl b.LocalRingAtRank.t0c (slopeElement b s.R.uc) b.𝒜.𝒦₀ (Or.inr b.𝒜.anchor₀)).2.1
  have hLI : ∀ e : Fin 2, _ := fun e => h3 _ _ _ (b.𝒜.𝔇.alg l) l s.C.𝒦 _ _ (unit_p b.𝒜.𝔇 l)
    (fun a a' a'' h => (hs.C.ses a a' a'').mpr h) kC (hs.C.latE e)
  refine ⟨?_, ?_⟩
  · refine { xg := hs.G.xg, dgN := hs.G.dgN, sE := hs.G.sE, sη := ?_, ym := ?_, ky := ?_, lat := ?_, pcF := ?_,
               pcB := ?_ }
    · intro i a
      exact ((hN.H.fo (s.R.lam 0) (s.R.av 0) x.c h4 hck.2).sη i a).2
    · exact x_mem_max _
    · intro j v
      apply k0 b.y _ _ j v
      intro w
      obtain ⟨ε, hε, -, -⟩ := hN.A.std (s.R.lam 0, s.R.av 0, true)
      have hy : b.y ∈ Iμ b x (s.R.av 0) true := by
        show (MvPowerSeries.X (iy q r) : PolarisedDeformation.PS E (q + r + 1)) ∈ patchingVariableIdeal q r (x.ϖ ^ x.c₁) (s.R.av 0) true
        unfold patchingVariableIdeal
        exact Ideal.mem_sup_right (by simp only [if_true]; exact Ideal.subset_span rfl)
      exact kill_of_iso ε hε hy w
    · intro e P
      exact (((hLI e).2 P x.δ)).symm
    · intro z ha hb hc hd
      have hb' : ‖z (b.𝒜.𝔇.utT l b.LocalRingAtRank.t0c) / (s.R.uc : Ql l) - 1‖ < 1 := hb
      have hc' : Good b.𝒜.𝒦₀ (b.Vμ (s.R.lam 0, s.R.av 0, true)) (RingHom.ker z) x.δ := hc
      have ha' : z (b.𝒜.𝔇.alg l b.y) = 0 := ha
      have hd' : Lin b z := hd
      have h5 := (hpc 0).1 z ha' hb' hc' hd'
      exact ⟨h5.choose, h5.choose_spec.1, h5.choose_spec.2.1, h5.choose_spec.2.2.1, h5.choose_spec.2.2.2⟩
    · intro z' hg
      have hg' : Good s.C.𝒦 (s.R.EndCoefficientModule 1) (RingHom.ker z') x.δ := hg
      have h5 := sup_of_good hg'
      have h6 := (hpc 1).2 z' ⟨h5.choose, h5.choose_spec.choose, h5.choose_spec.choose_spec.1,
        h5.choose_spec.choose_spec.2⟩
      exact ⟨h6.choose, h6.choose_spec.1, h6.choose_spec.2.1, h6.choose_spec.2.2.1 hg'⟩
  · have hA := supEnds (s := s) hpc
    have hB := plain_settings_at_ends (s := s) hN k hs.hk
    have hC := atEnds (s := s) hN k hs.hk hat
    exact @h1 l _ E Rank.r q 1 D b.U (fun _ => 1) Q b.GaloisSubsetSequence b.A b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ _ _ (PlainSetting b x) r x.δ x.dF (s.X x k) x.c₀ x.hc
      b.aG x.ε₀ x.p₀ (fun _ => D.J) (fun _ => 1) hs.G.push hs.G.xg hs.G.sE (fun e j => (hLI e).1 j) hA hB hC
end ChangeOfWeight.WeightChangeSteps
end
end
