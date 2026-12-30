import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.FirstBlockPeriods
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
section

open scoped Matrix TensorProduct
open PadicHodge Filter

namespace PeriodModule
namespace SequenceMemberLimit
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem big_mono {H : Subgroup (Γ p)} {E F : PadicCoeffField p} (h : Big H E) (hEF : E ≤ F) : Big H F :=
  fun a ha γ => hEF (h a ha γ)

def upU {E' F : PadicCoeffField p} (h : E' ≤ F) (η' : Γ p → (OE E')ˣ) (g : Γ p) : (OE F)ˣ := Units.map (inc h).toMonoidHom (η' g)

theorem qpBarCharacter_extendCoefficients {E' F : PadicCoeffField p} (h : E' ≤ F) (η' : Γ p → (OE E')ˣ) : chL (upU h η') = chL η' := by
  funext g
  apply Units.ext
  ext a b
  rfl

theorem isContinuousRep_extendCoefficients {H : Subgroup (Γ p)} {E' F : PadicCoeffField p} (h : E' ≤ F) (η' : Γ p → (OE E')ˣ)
    (hη : Rp H (fun g => Matrix.diagonal fun _ : Fin 1 => ((η' g : (OE E')ˣ) : OE E'))) :
    Rp H (fun g => Matrix.diagonal fun _ : Fin 1 => ((upU h η' g : (OE F)ˣ) : OE F)) := by
  have := FirstBlockPeriod.isContinuousRep_map (inc h).toRingHom hη
  convert this using 2 with g
  rw [Matrix.diagonal_map (map_zero _)]
  rfl

theorem cmp_restr {E F : PadicCoeffField p} (hEF : E ≤ F) {δ : Γ p} {σ : Sg F} (h : Cmp δ σ) :
    Cmp δ (σ.comp (IntermediateField.inclusion hEF)) := fun a => h (IntermediateField.inclusion hEF a)

theorem member (hW : WCrisK1 p) {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E']
    {H : Subgroup (Γ p)} {f N g i : ℕ} (hBig : Big H E) (hrd : RDx H f) (hEE' : E ≤ E') {r : LRep p N}
    {wt : Γ p → Fin N → ℤ} {a : Fin N → Qp p} (hr : Classicality.IsRefinedCrystallinePoint H f wt a r) {η' : Γ p → (OE E')ˣ} {ew : Γ p → ℤ}
    (hη : Classicality.IsCrystallineCharacter H f η' (∏ l : Fin N, if l.val < i then a l else 1) ew) (hi1 : 1 ≤ i) (hiN : i ≤ N)
    (hew : ∀ δ, ew δ ≤ g + partialWeightSum (wt δ) i) (k : Sg E → ℕ)
    (hk : ∀ δ σ, Cmp δ σ → (k σ : ℤ) ≤ g + partialWeightSum (wt δ) i - ew δ) :
    ∃ (F : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] F) (hEF : E ≤ F) (ρF : Γ p → GL (Fin N) (OE F)) (ηF : Γ p → (OE F)ˣ),
      (∀ h ∈ H, ∀ a b, (((ρF h).val a b : OE F) : Qp p) = (r h).val a b) ∧
      (∀ h, ((ηF h : OE F) : Qp p) = ((η' h : OE E') : Qp p)) ∧
      Rp H (twistedExteriorPower₂ i (fun h => (ρF h).val) ηF) ∧
      HasPer H (twistedExteriorPower₂ i (fun h => (ρF h).val) ηF) (AlgHom.id ℤ_[p] (OE F)) g
        (fun σ' => k (σ'.comp (IntermediateField.inclusion hEF))) := by
  obtain ⟨⟨hrep, hnorm, E₀, hE₀, hent⟩, hcr, hdb, hinj, A₀, hfm, hcp⟩ := hr
  obtain ⟨hηrp, hηcr, hηfm, hηdb⟩ := hη
  let F : PadicCoeffField p := E' ⊔ E₀
  have hE'F : E' ≤ F := le_sup_left
  have hE₀F : E₀ ≤ F := le_sup_right
  have hEF : E ≤ F := hEE'.trans hE'F
  have hentF : ∀ g ∈ H, ∀ a b, (r g).val a b ∈ F := fun g hg a b => hE₀F (hent g hg a b)
  have hn : ∀ g ∈ H, ∀ a b, ‖(r g).val a b‖ ≤ 1 := fun g hg a b => (hnorm g hg a b).1
  let ρF := WedgeCloseness.lg hrep hentF hn
  have heq : ∀ h ∈ H, r h = toL ρF h := fun h hh => (WedgeCloseness.toQpBarRep_integralModel hrep hentF hn h hh).symm
  let ηF := upU hE'F η'
  have hrpρ : Rp H (fun h => (ρF h).val) := WedgeCloseness.rp_lg_val hrep hentF hn
  refine ⟨F, inferInstance, hEF, ρF, ηF, fun h hh a b => ?_, fun h => rfl,
    FirstBlockPeriod.isContinuousRep_exteriorPowerTwist i hrpρ (isContinuousRep_extendCoefficients hE'F η' hηrp), ?_⟩
  · rw [heq h hh]
    rfl
  · refine hW F H N g f i ρF ηF A₀ a wt ew (fun σ' => k (σ'.comp (IntermediateField.inclusion hEF)))
      (big_mono hBig hEF) hrpρ (WedgeCloseness.crys_congr heq hcr) hrd (WedgeCloseness.frobeniusMatrix_congr₄ heq hfm) hcp hinj hi1 hiN
      (by rw [qpBarCharacter_extendCoefficients]; exact hηcr) (by rw [qpBarCharacter_extendCoefficients]; exact hηfm)
      (fun δ => ⟨(hdb δ).1.monotone, WedgeCloseness.deRhamBasis_congr_of_eqOn hrep.1 heq (hdb δ).2⟩)
      (fun δ => by rw [qpBarCharacter_extendCoefficients]; exact hηdb δ) hew (fun δ σ' hc => hk δ _ (cmp_restr hEF hc))


theorem ne_zero_of_frobeniusMatrix_scalar₂ {H : Subgroup (Γ p)} {ρ : LRep p 1} {f : ℕ} {a : Qp p}
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f (Matrix.scalar (Fin 1) a)) : a ≠ 0 := by
  intro ha
  obtain ⟨W, -, w2⟩ := h
  have : Nontrivial (Qp p ⊗[ℤ_[p]] Bcris p) := PadicHodge.V.nontrivial_tens.1
  have e := congrFun (congrFun w2 0) 0
  simp [ha, Matrix.mul_apply] at e
  have hu : W.val 0 0 * (W⁻¹).val 0 0 = 1 := by
    have := congrFun (congrFun W.mul_inv 0) 0
    simpa [Matrix.mul_apply] using this
  have := congrArg (coeffTensorMap (Qp p) (φB (p := p)))^[f] hu
  rw [← AlgHom.coe_pow, map_mul, map_one, AlgHom.coe_pow, e, zero_mul] at this
  exact zero_ne_one this

theorem norm_natCast_p_lt_one₂ : ‖(p : Qp p)‖ < 1 := by
  rw [npQ]; exact norm_p_lt

theorem norm_p_pos : 0 < ‖(p : Qp p)‖ := by
  rw [npQ]; exact norm_p_padicComplex_pos

theorem pi_ne {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} (h : Classicality.EmbeddingRepresentatives H f T π) {δ : Γ p}
    (hδ : δ ∈ T) : π δ ≠ 0 := by
  intro h0
  have e := h.abs δ hδ
  have hf : 0 < f := h.rd.1.1
  have hc : T.card ≠ 0 := Finset.card_ne_zero.2 ⟨δ, hδ⟩
  rw [h0, norm_zero, zero_pow hc] at e
  exact (pow_pos (norm_p_pos (p := p)) f).ne e

theorem initialSum_add_mul {N : ℕ} (w s : Fin N → ℤ) (c : ℤ) (i : ℕ) : partialWeightSum (fun l => w l + c * s l) i = partialWeightSum w i + c * partialWeightSum s i := by
  unfold partialWeightSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring


theorem lim_i (hW : WCrisK1 p) (hL : PerLimE p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)}
    {f m m' : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} (hBig : Big H E) (hEmb : Classicality.EmbeddingRepresentatives H f T π) {M₀ c₁ : ℕ}
    {ρ : Γ p → Matrix (Fin m) (Fin m) (OE E)} {ρ' : Γ p → Matrix (Fin m') (Fin m') (OE E)} {j : ℤ}
    (hρ : Rp H ρ) (hρ' : Rp H ρ') {i g : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) {ηi : Γ p → (OE E)ˣ} {A : ℕ → Qp p}
    {ei : Γ p → ℤ} (hηi : Classicality.IsCrystallineCharacter H f ηi (A i) ei) {w s : Γ p → Fin (m + m') → ℤ} {ki : Sg E → ℕ}
    (hEt : ∀ N : ℕ, ∃ k₀, ∀ k ≥ k₀, ∀ c : Qp p, ‖c - 1‖ ≤ ‖(p : Qp p)‖ ^ k₀ →
      ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (η' : Γ p → (OE E')ˣ), E ≤ E' ∧
        Classicality.IsCrystallineCharacter H f η' (A i * c * ∏ δ ∈ T, π δ ^ ((M₀ * p ^ k : ℕ) * ((c₁ : ℤ) * partialWeightSum (s δ) i)))
          (fun δ => ei δ + M₀ * p ^ k * ((c₁ : ℤ) * partialWeightSum (s δ) i)) ∧
        ∀ h ∈ H, ‖(((η' h : (OE E')ˣ) : OE E') : Qp p) - (((ηi h : (OE E)ˣ) : OE E) : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ N)
    (hLim : Classicality.LimPts H f T π m (M₀ * c₁) (fun h => (FirstBlockPeriod.blk ρ ρ' j h).map (OE E).val) w s A)
    (hw : ∀ δ, ei δ ≤ g + partialWeightSum (w δ) i) (hk : ∀ δ σ, Cmp δ σ → (ki σ : ℤ) ≤ g + partialWeightSum (w δ) i - ei δ) :
    HasPer H (twistedExteriorPower₂ i (FirstBlockPeriod.blk ρ ρ' j) ηi) (AlgHom.id ℤ_[p] (OE E)) g ki := by
  obtain ⟨r, kk, α, hkk, hRef, hconv, hprod⟩ := hLim
  have hAi : A i ≠ 0 := SequenceMemberLimit.ne_zero_of_frobeniusMatrix_scalar₂ hηi.2.2.1
  set P : ℕ → Qp p := fun t => ∏ l : Fin (m + m'), if l.val < i then α t l else 1 with hP
  set Pi : ℕ → Qp p := fun t => ∏ δ ∈ T, π δ ^ (((M₀ * c₁ * p ^ kk t : ℕ) : ℤ) * partialWeightSum (s δ) i) with hPi
  set cc : ℕ → Qp p := fun t => P t / Pi t / A i with hcc
  have tcc : Tendsto cc atTop (nhds 1) := by
    have := (hprod i him).div_const (A i)
    rwa [div_self hAi] at this
  choose k₀ hk₀ using hEt
  have ex : ∀ n, ∃ t, k₀ n ≤ kk t ∧ ‖cc t - 1‖ ≤ ‖(p : Qp p)‖ ^ k₀ n ∧
      ∀ h ∈ H, ∀ a b, ‖(r t h).val a b - (FirstBlockPeriod.blk ρ ρ' j h).map (OE E).val a b‖ ≤ ‖(p : Qp p)‖ ^ n := by
    intro n
    have e2 : ∀ᶠ t in atTop, ‖cc t - 1‖ ≤ ‖(p : Qp p)‖ ^ k₀ n :=
      (tcc.eventually (Metric.closedBall_mem_nhds 1 (pow_pos SequenceMemberLimit.norm_p_pos _))).mono
        fun t ht => by simpa [dist_eq_norm] using ht
    exact ((hkk.eventually_ge_atTop (k₀ n)).and (e2.and (hconv _ (pow_pos SequenceMemberLimit.norm_p_pos n)))).exists
  choose tt htt using ex
  have key : ∀ n, ∃ (F : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] F) (hEF : E ≤ F)
      (R : Γ p → Matrix (Sub (m + m') i) (Sub (m + m') i) (OE F)), Rp H R ∧
      (∀ h ∈ H, ∀ a b, ‖((R h a b : OE F) : Qp p) - ((twistedExteriorPower₂ i (FirstBlockPeriod.blk ρ ρ' j) ηi h a b : OE E) : Qp p)‖ ≤
        ‖(p : Qp p)‖ ^ n) ∧
      HasPer H R (AlgHom.id ℤ_[p] (OE F)) g (fun σ' => ki (σ'.comp (IntermediateField.inclusion hEF))) := by
    intro n
    obtain ⟨h1, h2, h3⟩ := htt n
    obtain ⟨E', hE', η', hEE', hcr, hcl⟩ := hk₀ n (kk (tt n)) h1 (cc (tt n)) h2
    have hne : Pi (tt n) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun δ hδ => zpow_ne_zero _ (SequenceMemberLimit.pi_ne hEmb hδ)
    have hfrob : A i * cc (tt n) * ∏ δ ∈ T, π δ ^ (((M₀ * p ^ kk (tt n) : ℕ) : ℤ) * ((c₁ : ℤ) * partialWeightSum (s δ) i)) =
        P (tt n) := by
      have e1 : ∏ δ ∈ T, π δ ^ (((M₀ * p ^ kk (tt n) : ℕ) : ℤ) * ((c₁ : ℤ) * partialWeightSum (s δ) i)) = Pi (tt n) := by
        refine Finset.prod_congr rfl fun δ _ => ?_
        congr 1
        push_cast
        ring
      rw [e1, hcc]
      field_simp
    rw [hfrob] at hcr
    have hwt : ∀ δ, partialWeightSum (fun l => w δ l + ((M₀ * c₁ : ℕ) : ℤ) * (p : ℤ) ^ kk (tt n) * s δ l) i =
        partialWeightSum (w δ) i + ((M₀ * c₁ : ℕ) : ℤ) * (p : ℤ) ^ kk (tt n) * partialWeightSum (s δ) i := fun δ => SequenceMemberLimit.initialSum_add_mul _ _ _ _
    have hew' : ∀ δ, ei δ + (M₀ : ℤ) * (p : ℤ) ^ kk (tt n) * ((c₁ : ℤ) * partialWeightSum (s δ) i) ≤
        g + partialWeightSum (fun l => w δ l + ((M₀ * c₁ : ℕ) : ℤ) * (p : ℤ) ^ kk (tt n) * s δ l) i := by
      intro δ
      have := hw δ
      rw [hwt δ]
      push_cast
      linarith
    have hk' : ∀ δ σ, Cmp δ σ → (ki σ : ℤ) ≤
        g + partialWeightSum (fun l => w δ l + ((M₀ * c₁ : ℕ) : ℤ) * (p : ℤ) ^ kk (tt n) * s δ l) i -
          (ei δ + (M₀ : ℤ) * (p : ℤ) ^ kk (tt n) * ((c₁ : ℤ) * partialWeightSum (s δ) i)) := by
      intro δ σ hc
      have := hk δ σ hc
      rw [hwt δ]
      push_cast
      linarith
    obtain ⟨F, hF, hEF, ρF, ηF, hent, hηe, hrp, hper⟩ := SequenceMemberLimit.member (g := g) hW hBig hEmb.rd hEE' (hRef (tt n))
      hcr hi1 (by omega) hew' ki hk'
    refine ⟨F, hF, hEF, _, hrp, fun h hh a b => ?_, hper⟩
    simp only [twistedExteriorPower₂, Matrix.smul_apply, smul_eq_mul]
    exact WedgeCloseness.norm_twisted_compound_sub_le _ _ _ _ (pow_nonneg (norm_nonneg _) n)
      (fun a' b' => by rw [hent h hh]; exact h3 h hh a' b') (by rw [hηe h]; exact hcl h hh) a b
  choose F hF hEF R hR hclose hper using key
  exact hL (Sub (m + m') i) H E (twistedExteriorPower₂ i (FirstBlockPeriod.blk ρ ρ' j) ηi) F hEF R (fun n => ‖(p : Qp p)‖ ^ n) g ki hBig
    (FirstBlockPeriod.isContinuousRep_exteriorPowerTwist i (FirstBlockPeriod.isContinuousRep_blockSum_twist j hρ hρ') hηi.1) hR
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) SequenceMemberLimit.norm_natCast_p_lt_one₂) hclose hper

end
end SequenceMemberLimit

noncomputable section

theorem perFin (p : ℕ) [Fact p.Prime] (hEta : Classicality.T.EtaLim p) (hW : WCrisK1 p) (hL : PerLimE p) (h2 : W2m p) :
    Classicality.T.PerFin p := by
  intro E _ H f m m' T π hBig hEmb
  obtain ⟨M₀, hM₀, hEt⟩ := hEta E H f T π hBig hEmb
  refine ⟨M₀, hM₀, ?_⟩
  intro ρ ρ' η A e g hρ hρ' hη he
  have hZ : ∀ i, ∃ Zi : Finset ℤ, i ≤ m → ∀ j ∉ Zi, ∀ x, Per H (twistedExteriorPower₂ i (fun h => Matrix.reindex finSumFinEquiv
      finSumFinEquiv (Matrix.fromBlocks (ρ h) 0 0 (cyclotomicTwist₂ j ρ' h))) (η i)) (AlgHom.id ℤ_[p] (OE E)) g (fun _ => 0) x →
      ∀ s : Sub (m + m') i, (∃ a ∈ s.1, m ≤ a.val) → x s = 0 := by
    intro i
    by_cases hi : i ≤ m
    · obtain ⟨Zi, hZi⟩ := h2 E H m m' i g ρ ρ' (η i) (fun _ => 0) hBig hρ hρ' (hη i hi).1
      exact ⟨Zi, fun _ => hZi⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose Zf hZf using hZ
  refine ⟨(Finset.range (m + 1)).biUnion Zf, ?_⟩
  intro j hj M w s k hM hws hLim hw hk i hi1 him
  have hjZ : j ∉ Zf i := fun h => hj (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega), h⟩)
  obtain ⟨c₁, rfl⟩ := hM
  have hsi : ∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' →
      (fun δ => (c₁ : ℤ) * partialWeightSum (s δ) i) δ = (fun δ => (c₁ : ℤ) * partialWeightSum (s δ) i) δ' := fun δ δ' h => by
    simp only [(hws δ δ' h).2]
  obtain ⟨x, hx, hx0⟩ := SequenceMemberLimit.lim_i hW hL hBig hEmb hρ hρ' hi1 him (hη i him)
    (fun N => hEt (η i) (A i) (e i) (fun δ => (c₁ : ℤ) * partialWeightSum (s δ) i) N (hη i him) hsi) hLim
    (fun δ => hw i δ hi1 him) (fun δ σ hc => hk i δ σ hi1 him hc)
  have h0 := hZf i him j hjZ x (FirstBlockPeriod.per_mono hx fun _ => Nat.zero_le _)
  exact ⟨_, FirstBlockPeriod.per_res ρ ρ' (η i) (k i) j x hx h0, FirstBlockPeriod.per_res_ne x hx0 h0⟩

end
end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace CrystallineCoefficientExtension
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem crystallineCharacter_extendCoefficients {E E' : PadicCoeffField p} (hE : E ≤ E') {H : Subgroup (Γ p)} {f : ℕ} {η : Γ p → (OE E)ˣ} {A : Qp p}
    {e : Γ p → ℤ} (h : Classicality.IsCrystallineCharacter H f η A e) : Classicality.IsCrystallineCharacter H f (SequenceMemberLimit.upU hE η) A e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨SequenceMemberLimit.isContinuousRep_extendCoefficients hE η h1, ?_, ?_, ?_⟩ <;> rw [SequenceMemberLimit.qpBarCharacter_extendCoefficients] <;> assumption

theorem cyclotomicTwist_baseChange {E E' : PadicCoeffField p} (hE : E ≤ E') {ι : Type} (j : ℤ) (V : Γ p → Matrix ι ι (OE E)) (g : Γ p) :
    cyclotomicTwist₂ j (bcR (inc hE).toRingHom V) g = (cyclotomicTwist₂ j V g).map (inc hE) := by
  ext a b
  simp [cyclotomicTwist₂, bcR, Matrix.smul_apply]
  rw [Algebra.smul_def]

theorem twistedBlockSum_extendCoefficients {E E' : PadicCoeffField p} (hE : E ≤ E') {m m' : ℕ} (n j : ℤ) (χ : Fin m → Γ p → (OE E)ˣ)
    (ρ' : Γ p → Matrix (Fin m') (Fin m') (OE E)) :
    twistedBlockSum n j (fun h => (dgG (fun l => SequenceMemberLimit.upU hE (χ l)) h).val) (bcR (inc hE).toRingHom ρ') =
      twistedBlockSum n j (fun h => (dgG χ h).val) ρ' := by
  have hd : (fun h => (dgG (fun l => SequenceMemberLimit.upU hE (χ l)) h).val) = bcR (inc hE).toRingHom fun h => (dgG χ h).val := by
    funext h
    show Matrix.diagonal _ = (Matrix.diagonal _).map _
    rw [Matrix.diagonal_map (map_zero _)]
    rfl
  have key : (fun h => Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks
      ((dgG (fun l => SequenceMemberLimit.upU hE (χ l)) h).val) 0 0 (cyclotomicTwist₂ j (bcR (inc hE).toRingHom ρ') h))) =
      bcR (inc hE).toRingHom (fun h => Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks ((dgG χ h).val) 0 0 (cyclotomicTwist₂ j ρ' h))) := by
    funext h
    rw [cyclotomicTwist_baseChange, congrFun hd h]
    simp only [bcR, Matrix.reindex_apply]
    rw [← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]
    rfl
  funext h
  unfold twistedBlockSum
  rw [key, cyclotomicTwist_baseChange, Matrix.map_map]
  rfl

theorem comp (hP : PerChr p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {f g m i : ℕ}
    (hB : Big H E) (hH : IsOpen (H : Set (Γ p))) (hR : RDx H f) (χ : Fin m → Γ p → (OE E)ˣ) (α : Fin m → Qp p)
    (wt : Γ p → Fin m → ℤ) (hχ : ∀ l, CharacterGroupOperations.IsCrystallineCharacter₂ H f (χ l) (α l) (fun δ => wt δ l)) (η : Γ p → (OE E)ˣ) (A : Qp p)
    (hA : A ≠ 0) (e : Γ p → ℤ) (hη : CharacterGroupOperations.IsCrystallineCharacter₂ H f η A e) (k : Sg E → ℕ)
    (hper : HasPer H (twistedExteriorPower₂ i (fun h => (dgG χ h).val) η) (AlgHom.id ℤ_[p] (OE E)) g k) :
    ∃ I : Finset (Fin m), I.card = i ∧ A = ∏ l ∈ I, α l := by
  by_contra hc
  push Not at hc
  let ψ : Sub m i → Γ p → (OE E)ˣ := fun s => DiagonalSubsetCharacters.subsetProductCharacter χ η s.1
  let β : Sub m i → Qp p := fun s => (∏ a ∈ s.1, α a) * A⁻¹
  let w : Sub m i → Γ p → ℤ := fun s => (∑ a ∈ s.1, fun δ => wt δ a) + -e
  have hC : ∀ s, CharacterGroupOperations.IsCrystallineCharacter₂ H f (ψ s) (β s) (w s) := fun s =>
    CharacterGroupOperations.isCrystallineCharacter_mul (CharacterGroupOperations.isCrystallineCharacter_prod H f hH χ α (fun a δ => wt δ a) hχ s.1) (CharacterGroupOperations.isCrystallineCharacter_inv hη)
  have hV : ∀ h ∈ H, twistedExteriorPower₂ i (fun h => (dgG χ h).val) η h = Matrix.diagonal fun s => ((ψ s h : (OE E)ˣ) : OE E) :=
    fun h _ => DiagonalSubsetCharacters.wdg_dgG_eq_diagonal χ η i h
  refine DiagonalExactPeriod.per_none hP hB hH hR hC hV g k (fun s hs => hc s.1 s.2 ?_) hper
  exact ((mul_inv_eq_one₀ hA).1 hs).symm

end
end CrystallineCoefficientExtension
end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace CharacterIdentification
noncomputable section

theorem main (p : ℕ) [Fact p.Prime] (hP : PerChr p) (h1 : PerFin2 p) (h2 : RamChr p) : IdentL p := by
  intro E _ H f T π hBig hEmb hπ
  obtain ⟨M₀, hM₀, hPF⟩ := h1 E H f T π hBig hEmb hπ
  refine ⟨M₀, hM₀, fun m m' χ α wt w₁ ρ' a hχ hρ' hw₁ ha => ?_⟩
  have key : ∀ i, ∃ Z : Finset ℤ, 1 ≤ i → i ≤ m → ∀ j ∉ Z, ∀ (n : ℤ) (M : ℕ) (w s : Γ p → Fin (m + m') → ℤ)
      (A' : ℕ → Qp p), M₀ ∣ M → (∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → s δ = s δ') →
      (∀ δ l, w δ (Fin.castAdd m' l) = w₁ δ l + n) →
      Classicality.LimPts H f T π m M (twistedBlockSum n j (fun h => (dgG χ h).val) ρ') w s A' →
      A' i = (((p : Qp p) ^ f) ^ n) ^ i * a i → ∃ I : Finset (Fin m), I.card = i ∧ a i = ∏ l ∈ I, α l := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ m
    swap
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
    obtain ⟨H', E', η, e, hle, hH'o, hRD', hEE', hfd', hB', hCη, he⟩ :=
      h2 H f (a i) E hEmb.op hEmb.rd (ha i hi.1 hi.2) inferInstance
    have := hfd'
    obtain ⟨g, hg⟩ := EmbeddingClassBound.bound hH'o (fun δ => e δ - partialWeightSum (w₁ δ) i) (fun δ δ' hs => by
      rw [he δ δ' hs, hw₁ δ δ' (EmbeddingClassBound.sameEmbedding_mono₃ hle hs)])
    let χ' : Fin m → Γ p → (OE E')ˣ := fun l => SequenceMemberLimit.upU hEE' (χ l)
    have hCχ' : ∀ l, Classicality.IsCrystallineCharacter H' f (χ' l) (α l) (fun δ => wt δ l) := fun l =>
      EmbeddingClassBound.crystallineChar_of_le (CrystallineCoefficientExtension.crystallineCharacter_extendCoefficients hEE' (hχ l)) hle hH'o
    have hRp : Rp H' (fun h => (dgG χ' h).val) := EmbeddingClassBound.isContinuousRep_diagonal χ' (fun l => (hCχ' l).1) hH'o
    have hRp' : Rp H' (bcR (inc hEE').toRingHom ρ') :=
      EmbeddingClassBound.isContinuousRep_of_le (FirstBlockPeriod.isContinuousRep_map (inc hEE').toRingHom hρ') hle hH'o
    obtain ⟨Z, hZ⟩ := hPF m m' H' E' (fun h => (dgG χ' h).val) (bcR (inc hEE').toRingHom ρ') η (a i) e g i hle hRD'
      hEE' hB' hRp hRp' hi.1 hi.2 hCη
    refine ⟨Z, fun _ _ j hj n M w s A' hM hs hw hL hA => ?_⟩
    have hsw : ∀ δ, partialWeightSum (w δ) i = partialWeightSum (w₁ δ) i + n * i := fun δ => EmbeddingClassBound.partialSum_castAdd_shift (w δ) (w₁ δ) n (hw δ) hi.2
    have hper := hZ j hj n M w s A' 0 hM hs (by rw [CrystallineCoefficientExtension.twistedBlockSum_extendCoefficients]; exact hL) hA
      (fun δ => by have := hg δ; rw [hsw]; linarith)
      (fun δ σ _ => by simp only [Pi.zero_apply, Nat.cast_zero]; have := hg δ; rw [hsw]; linarith)
    exact CrystallineCoefficientExtension.comp hP hB' hH'o hRD' χ' α wt (fun l => (hCχ' l).2) η (a i) (ha i hi.1 hi.2) e hCη.2 0 hper
  choose Zf hZf using key
  refine ⟨(Finset.range (m + 1)).biUnion Zf, fun j hj n M w s A' hM hs hw hL hA i hi1 him => ?_⟩
  exact hZf i hi1 him j (fun h => hj (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega), h⟩)) n M w s A' hM hs
    hw hL (hA i hi1 him)

end
end CharacterIdentification
end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace FrobeniusProductIdentity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem coe_extendCoefficients {E F : PadicCoeffField p} (h : E ≤ F) (η : Γ p → (OE E)ˣ) (g : Γ p) :
    (((SequenceMemberLimit.upU h η g : (OE F)ˣ) : OE F) : Qp p) = (((η g : (OE E)ˣ) : OE E) : Qp p) := rfl

theorem crys_prod (hCL : CrystallineCharacterLaws p) {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f r : ℕ} (η₀ : Γ p → (OE E)ˣ) (A₀ : Qp p)
    (e₀ : Γ p → ℤ) (h₀ : Classicality.IsCrystallineCharacter H f η₀ A₀ e₀) (Θ : Fin r → Γ p → (OE E)ˣ) (AΘ : Fin r → Qp p)
    (eΘ : Fin r → Γ p → ℤ) (hΘ : ∀ l, Classicality.IsCrystallineCharacter H f (Θ l) (AΘ l) (eΘ l)) (n : Fin r → ℤ) (s : Finset (Fin r)) :
    Classicality.IsCrystallineCharacter H f (∏ l ∈ s, Θ l ^ n l) (∏ l ∈ s, AΘ l ^ n l) (∑ l ∈ s, n l • eΘ l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := hCL.zpow E H f η₀ A₀ e₀ 0 h₀
    simpa using this
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact hCL.mul E H f _ _ _ _ _ _ (hCL.zpow E H f _ _ _ (n a) (hΘ a)) ih

theorem crys_char (hCL : CrystallineCharacterLaws p) {E E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (hE : E ≤ E₁)
    (hE₁ : FiniteDimensional ℚ_[p] E₁) {H : Subgroup (Γ p)} {f r : ℕ} (hR : RDx H f)
    (η₀ : Γ p → (OE E)ˣ) (A₀ : Qp p) (e₀ : Γ p → ℤ) (h₀ : Classicality.IsCrystallineCharacter H f η₀ A₀ e₀)
    (Θ : Fin r → Γ p → (OE E)ˣ) (AΘ : Fin r → Qp p) (eΘ : Fin r → Γ p → ℤ)
    (hΘ : ∀ l, Classicality.IsCrystallineCharacter H f (Θ l) (AΘ l) (eΘ l)) (n : Fin r → ℕ) (u : Γ p → (OE E₁)ˣ) (z : Qp p)
    (hu : IsUnramifiedCharWithValue₂ H f u z) (χ : Γ p → (OE E₁)ˣ)
    (hχ : ∀ γ ∈ H, (((χ γ : (OE E₁)ˣ) : OE E₁) : Qp p) = (((η₀ γ : (OE E)ˣ) : OE E) : Qp p) *
      (∏ l, (((Θ l γ : (OE E)ˣ) : OE E) : Qp p) ^ n l) * (((u γ : (OE E₁)ˣ) : OE E₁) : Qp p)) :
    Classicality.IsCrystallineCharacter H f χ (A₀ * (∏ l, AΘ l ^ (n l : ℤ)) * z) (fun δ => e₀ δ + ∑ l, (n l : ℤ) * eΘ l δ) := by
  have hP := crys_prod hCL η₀ A₀ e₀ h₀ Θ AΘ eΘ hΘ (fun l => (n l : ℤ)) Finset.univ
  have h1 := hCL.mul E H f _ _ _ _ _ _ h₀ hP
  have h2 := hCL.fld E E₁ H f _ (SequenceMemberLimit.upU hE (η₀ * ∏ l, Θ l ^ (n l : ℤ))) _ _ inferInstance hE₁
    (fun h _ => coe_extendCoefficients hE _ h) h1
  have h3 := hCL.mul E₁ H f _ _ _ _ _ _ h2 (hCL.unr E₁ H f u z hE₁ hR hu)
  have h4 := hCL.fld E₁ E₁ H f _ χ _ _ hE₁ hE₁ (fun γ hγ => by
    rw [hχ γ hγ]
    simp [coe_extendCoefficients, Finset.prod_apply]) h3
  convert h4 using 1
  funext δ
  simp [Finset.sum_apply]

theorem zpow_sum_ne {F : Type} [Field F] {r : ℕ} (π : F) (hπ : π ≠ 0) (n : Fin r → ℕ) (sl : Fin r → ℤ)
    (s : Finset (Fin r)) : π ^ (∑ l ∈ s, (n l : ℤ) * sl l) = ∏ l ∈ s, (π ^ sl l) ^ n l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hπ, ih, mul_comm (n a : ℤ), zpow_mul, zpow_natCast]

theorem frob_id {F ι : Type} [Field F] {r : ℕ} (Q U X : F) (T : Finset ι) (π : ι → F) (hπ : ∀ δ ∈ T, π δ ≠ 0)
    (s0 : ι → ℤ) (sl : Fin r → ι → ℤ) (w : Fin r → F) (hw : ∀ l, w l ≠ 0) (n : Fin r → ℕ) :
    (Q * U * ∏ δ ∈ T, π δ ^ s0 δ) * (∏ l, (w l * ∏ δ ∈ T, π δ ^ sl l δ) ^ (n l : ℤ)) * (X / ∏ l, w l ^ (n l : ℤ)) =
      Q * (U * X) * ∏ δ ∈ T, π δ ^ (s0 δ + ∑ l, (n l : ℤ) * sl l δ) := by
  have e1 : ∀ δ ∈ T, π δ ^ (s0 δ + ∑ l, (n l : ℤ) * sl l δ) = π δ ^ s0 δ * ∏ l, (π δ ^ sl l δ) ^ n l := by
    intro δ hδ
    rw [zpow_add₀ (hπ δ hδ), zpow_sum_ne (π δ) (hπ δ hδ) n (fun l => sl l δ)]
  have e2 : (∏ l, (w l * ∏ δ ∈ T, π δ ^ sl l δ) ^ (n l : ℤ)) =
      (∏ l, w l ^ n l) * ∏ δ ∈ T, ∏ l, (π δ ^ sl l δ) ^ n l := by
    simp only [zpow_natCast, mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow]
    rw [Finset.prod_comm]
  have hW : (∏ l, w l ^ n l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hw l)
  rw [Finset.prod_congr rfl e1, Finset.prod_mul_distrib, e2]
  simp only [zpow_natCast]
  field_simp

end
end FrobeniusProductIdentity
end PeriodModule
end
