import Gln.Motives.AbelianVarieties.Model.Average.Defs
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Symmetry
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory
open GaussianFoundations (Lin Sheaves Places PrimeDivisors On Bdl)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Aut Loc redAt)
open GaussianFoundations.Integers (PrimePlace placesOver)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)
open scoped ENNReal
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {m m' : PrimePlace L → GaussianFoundations.Flag (L.Sub Unit)}
  {b c : PrimePlace L → ℝ} {φ ψ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)}

theorem Marks.supp₂ {α β : Type*} [Zero α] [Zero β] {m : PrimePlace L → α} {m' : PrimePlace L → β} (h : Marks D m) (k : Marks D m') :
    ∃ T : Finset Nat.Primes, (∀ ω : PrimePlace L, ω.1 ∉ T → m ω = 0) ∧ ∀ ω : PrimePlace L, ω.1 ∉ T → m' ω = 0 :=
  let ⟨T, z⟩ := (h.map₂ k Prod.mk rfl).supp
  ⟨T, fun ω n => congrArg Prod.fst (z ω n), fun ω n => congrArg Prod.snd (z ω n)⟩

theorem ae_unitLoads {P : PrimePlace L → Prop} (T : Finset Nat.Primes) (h : ∀ᵐ ω ∂allPlaces D, P ω) :
    ∀ᵐ ω ∂GaussianFoundations.Motives.loads D (unitLoads T), P ω := by
  rw [loads_unitLoads]; exact ae_restrict_of_ae h

theorem integral_unitLoads {T : Finset Nat.Primes} {f : PrimePlace L → ℝ} (z : ∀ ω : PrimePlace L, ω.1 ∉ T → f ω = 0) :
    ∫ ω, f ω ∂GaussianFoundations.Motives.loads D (unitLoads T) = ∫ ω, f ω ∂allPlaces D := by
  rw [loads_unitLoads]; exact setIntegral_eq_integral_of_forall_compl_eq_zero z

theorem rate_eq : GaussianFoundations.rk (⊤ : L.Sub Unit) = 1 := (rfl).trans FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees.total_eq

theorem average_le_shift (h : Marks D m) (k : Marks D m') (i : Marks D c) (le : ∀ᵐ ω ∂allPlaces D, m ω ≤ GaussianFoundations.Flag.shift (m' ω) (c ω)) :
    av D m ≤ GaussianFoundations.Flag.shift (av D m') (∫ ω, c ω ∂allPlaces D) := by
  obtain ⟨T, z, zc⟩ := (h.map₂ k Prod.mk rfl).supp₂ i
  rw [av_eq_average₂ h fun ω n => congrArg Prod.fst (z ω n), av_eq_average₂ k fun ω n => congrArg Prod.snd (z ω n),
    ← integral_unitLoads zc]
  exact (h.avg T).le_shift (k.avg T).marks (i.marks.integrable id) (ae_unitLoads T (le.mono fun _ l => Iff.rfl.1 l))

theorem average_mono_of_ae_le (h : Marks D m) (k : Marks D m') (le : ∀ᵐ ω ∂allPlaces D, m ω ≤ m' ω) : av D m ≤ av D m' := by
  simpa using average_le_shift (c := fun _ => 0) h k .zero (by simpa using le)

theorem average_congr_ae (h : Marks D m) (k : Marks D m') (e : ∀ᵐ ω ∂allPlaces D, m ω = m' ω) : av D m = av D m' :=
  (average_mono_of_ae_le h k (e.mono fun _ e => e.le)).antisymm (average_mono_of_ae_le k h (e.mono fun _ e => e.ge))

theorem mean_av₂ (h : Marks D m) : GaussianFoundations.Flag.mean (av D m) = ∫ ω, GaussianFoundations.Flag.mean (m ω) ∂allPlaces D := by
  obtain ⟨T, z⟩ := h.supp
  rw [av_eq_average₂ h z, ← integral_unitLoads (T := T) fun ω n => by rw [z ω n, GaussianFoundations.Flag.mean_zero]]
  simp -failIfUnchanged only []
  exact GaussianFoundations.Motives.mean_average (h.avg T)

theorem average_shift_eq (h : Marks D m) (k : Marks D c) : av D (fun ω => GaussianFoundations.Flag.shift (m ω) (c ω)) = GaussianFoundations.Flag.shift (av D m) (∫ ω, c ω ∂allPlaces D) := by
  have s := h.map₂ k GaussianFoundations.Flag.shift (GaussianFoundations.Flag.shift_zero _)
  refine (average_le_shift s h k (.of_forall fun _ => le_rfl)).antisymm ?_
  have := average_le_shift h s (k.map Neg.neg neg_zero) (.of_forall fun _ => by rw [GaussianFoundations.Flag.shift_shift, add_neg_cancel, GaussianFoundations.Flag.shift_zero])
  rwa [integral_neg, le_shift_iff, neg_neg] at this

theorem average_zero_eq : av D (fun _ => 0) = 0 :=
  ((av_eq_average₂ (T := ∅) .zero fun _ _ => rfl).trans ((Marks.zero (D := D)).avg ∅).zero)

theorem av_mem_Icc₂ (h : Marks D m) (k : Marks D b) (cap : ∀ᵐ ω ∂allPlaces D, (m ω ∈ Set.Icc (GaussianFoundations.Flag.const (-b ω)) (GaussianFoundations.Flag.const (b ω)))) :
    av D m ∈ Set.Icc (GaussianFoundations.Flag.const (-∫ ω, b ω ∂allPlaces D)) (GaussianFoundations.Flag.const (∫ ω, b ω ∂allPlaces D)) := by
  have l := average_le_shift .zero h k (cap.mono fun _ c => le_shift_iff.2 ((shift_origin _).trans_le c.1))
  have r := average_le_shift h .zero k (cap.mono fun _ c => c.2.trans_eq (shift_origin _).symm)
  rw [average_zero_eq, le_shift_iff, shift_origin] at l
  rw [average_zero_eq, shift_origin] at r
  exact ⟨l, r⟩

theorem on_average₂ {T : Set GaussianFoundations.Site} (h : Marks D m) (o : ∀ ω t, On T ((m ω) t)) (t : ℝ) : On T ((av D m) t) := by
  obtain ⟨S, z⟩ := h.supp
  rw [av_eq_average₂ h z]
  exact GaussianFoundations.Motives.on_average (h.avg S) o t

theorem Marks.exists_on (h : Marks D m) : ∃ S : Set GaussianFoundations.Site, S.Countable ∧ ∀ ω t, On S ((m ω) t) := by
  choose S c o using fun y : GaussianFoundations.Flag (L.Sub Unit) => GaussianFoundations.Flag.exists_sites y
  exact ⟨⋃ y ∈ Set.range m, S y, h.finite.countable.biUnion fun y _ => c y,
    fun ω t => GaussianFoundations.On.mono (o (m ω) t) (Set.subset_biUnion_of_mem (u := S) ⟨ω, rfl⟩)⟩

theorem av_map₂ (e : IsEmb φ) (h : Marks D m) : av D (fun ω => GaussianFoundations.Flag.map (m ω) φ) = GaussianFoundations.Flag.map (av D m) φ := by
  obtain ⟨S, c, o⟩ := h.exists_on
  obtain ⟨τ, g, eq⟩ := e.exists_perm c
  obtain ⟨T, z⟩ := h.supp
  have key (y : GaussianFoundations.Flag (L.Sub Unit)) (o : ∀ t, On S (DFunLike.coe (F := GaussianFoundations.Flag _) y t)) :
      (GaussianFoundations.Flag.map y φ) = (τ • (GaussianFoundations.Flag.map (y : L.SubspaceFlag) (.ofEmb (GaussianFoundations.perm g)) : L.SubspaceFlag) : L.SubspaceFlag) :=
    GaussianFoundations.Flag.ext fun t => eq _ (o t)
  refine ?_
  rw [av_eq_average₂ (T := T) (h.map (GaussianFoundations.Flag.map · φ) (GaussianFoundations.Flag.map_zero φ)) fun ω n => by rw [z ω n, GaussianFoundations.Flag.map_zero], key _ (on_average₂ h o), av_eq_average₂ h z]
  simp only [fun ω => key _ (o ω)]
  exact (GaussianFoundations.Motives.average_aut ((h.avg T).map fun y => y.map (.ofEmb (GaussianFoundations.perm g))) τ).trans
    (congrArg (τ • ·) (GaussianFoundations.Motives.average_perm (h.avg T) g))

theorem av_add₂ {S : Set GaussianFoundations.Site} (h : Marks D m) (k : Marks D m') (o : ∀ ω t, On S ((m ω) t)) (o' : ∀ ω t, On Sᶜ ((m' ω) t)) :
    av D (fun ω => (m ω + m' ω)) = (av D m + av D m') := by
  obtain ⟨T, z, z'⟩ := h.supp₂ k
  refine ?_
  rw [av_eq_average₂ (T := T) (h.map₂ k (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd) (add_zero _)) fun ω n => by rw [z ω n, z' ω n, FiniteCoverTheory.Flags.coneAdd_zero₂], av_eq_average₂ h z, av_eq_average₂ k z']
  exact GaussianFoundations.Motives.average_add_apart (h.avg T) (k.avg T).marks o o'

open FiniteCoverTheory.DivisibilityMarkings.Host in
theorem av_map_add_map (p : IsProd φ ψ) (h : Marks D m) (k : Marks D m') :
    av D (fun ω => (GaussianFoundations.Flag.map (m ω) φ + GaussianFoundations.Flag.map (m' ω) ψ)) = (GaussianFoundations.Flag.map (av D m) φ + GaussianFoundations.Flag.map (av D m') ψ) := by
  obtain ⟨χ, e, a, b⟩ := p.exists_emb
  have key (y z : GaussianFoundations.Flag (L.Sub Unit)) : (GaussianFoundations.Flag.map y φ + GaussianFoundations.Flag.map z ψ) = GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y left + GaussianFoundations.Flag.map z right) χ := by
    rw [e.embed.map_add, GaussianFoundations.Flag.map_map, GaussianFoundations.Flag.map_map, map_congr (f := χ.comp left) a, map_congr (f := χ.comp right) b]
  have h' := h.map (GaussianFoundations.Flag.map · left) (GaussianFoundations.Flag.map_zero _)
  have k' := k.map (GaussianFoundations.Flag.map · right) (GaussianFoundations.Flag.map_zero _)
  simp only [key]
  rw [av_map₂ e (h'.map₂ k' (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd) (add_zero _)), av_add₂ h' k' (fun ω t => on_left _)
    (fun ω t => on_right _), av_map₂ isEmb_left h, av_map₂ isEmb_right k]

theorem bdl_average₂ (h : Marks D m) (t : ℝ) : Bdl ((av D m) t) := by
  obtain ⟨S, z⟩ := h.supp
  rw [av_eq_average₂ h z]
  exact GaussianFoundations.Motives.isBundle_average (h.avg S) t

theorem integral_pair_sub_pair_av_le (z : GaussianFoundations.Flag (L.Sub Unit)) (h : Marks D m) :
    ENNReal.ofReal ((∫ ω, GaussianFoundations.Flag.pair (m ω) z ∂allPlaces D) - GaussianFoundations.Flag.pair (av D m) z) ≤ ∫⁻ t, extendedHeight (z t) := by
  obtain ⟨T, s⟩ := h.supp
  change _ ≤ GaussianFoundations.Flag.height (z : L.SubspaceFlag)
  by_cases f : GaussianFoundations.Flag.height (z : L.SubspaceFlag) = ∞
  · exact f ▸ le_top
  have a := h.avg T
  have := (integral_mono (a.marks.integrable (GaussianFoundations.Flag.pair · (z : L.SubspaceFlag))) (a.integrable z)
    fun _ => GaussianFoundations.Motives.pair_le_rampPairing ..).trans (GaussianFoundations.Motives.integral_rampPairing_le a f)
  rw [div_one, ← sub_le_iff_le_add'] at this
  rw [ENNReal.ofReal_le_iff_le_toReal f, ← integral_unitLoads (T := T) fun ω n => by rw [s ω n, GaussianFoundations.Flag.pair_zero_left]]
  simp -failIfUnchanged only [av_eq_average₂ h s]
  exact this

theorem dist_average_le₂ (h : Marks D m) (k : Marks D m') : dist (av D m) (av D m') ≤ ∫ ω, dist (m ω) (m' ω) ∂allPlaces D := by
  obtain ⟨T, z, z'⟩ := h.supp₂ k
  rw [← integral_unitLoads (T := T) fun ω n => by rw [z ω n, z' ω n, dist_self]]
  simp only [FiniteCoverTheory.Flags.dist_eq_d2, av_eq_average₂ h z, av_eq_average₂ k z']
  exact (h.avg T).d2_le (k.avg T).marks

theorem norm_av_le₂ (h : Marks D m) : ‖av D m‖ ≤ ∫ ω, ‖m ω‖ ∂allPlaces D := by
  simpa only [average_zero_eq, dist_origin] using dist_average_le₂ h .zero

theorem size_le_of_inCap {y : GaussianFoundations.Flag (L.Sub Unit)} {b : ℝ} (h : y ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b)) : ‖y‖ ≤ b := by
  have p := len_mono (h.1.trans h.2)
  rw [GaussianFoundations.Flag.mean_const, GaussianFoundations.Flag.mean_const, rate_eq] at p
  have a := FiniteCoverTheory.Flags.dist_sq_le_d1 (h.2.trans_eq (shift_origin _).symm) (le_shift_iff.2 ((shift_origin _).trans_le h.1))
  have c := d1_le y 0
  rw [rate_eq, Real.sqrt_one, one_mul] at c
  rw [dist_origin] at a c
  have d := mul_le_mul_of_nonneg_left c (show 0 ≤ b by linarith)
  by_contra! n
  nlinarith

theorem integral_norm_le (h : Marks D m) (k : Marks D b) (cap : ∀ᵐ ω ∂allPlaces D, (m ω ∈ Set.Icc (GaussianFoundations.Flag.const (-b ω)) (GaussianFoundations.Flag.const (b ω)))) {T : Finset Nat.Primes}
    (z : ∀ ω : PrimePlace L, ω.1 ∉ T → m ω = 0) :
    ∫ ω, ‖((m ω) : L.SubspaceFlag)‖ ∂GaussianFoundations.Motives.loads D (unitLoads T) ≤ ∫ ω, b ω ∂allPlaces D := by
  have := integral_mono_ae (h.map (@norm (GaussianFoundations.Flag _) _) GaussianFoundations.Flag.norm_zero).integrable k.integrable (cap.mono fun _ => size_le_of_inCap)
  rw [← integral_unitLoads (T := T) fun ω n => by rw [z ω n, GaussianFoundations.Flag.norm_zero]] at this
  simp -failIfUnchanged only [] at this
  exact this

theorem eht_av_le (h : Marks D m) (k : Marks D b) (cap : ∀ᵐ ω ∂allPlaces D, (m ω ∈ Set.Icc (GaussianFoundations.Flag.const (-b ω)) (GaussianFoundations.Flag.const (b ω)))) (t : ℝ) :
    extendedHeight ((av D m) t) ≤ .ofReal (2 * ∫ ω, b ω ∂allPlaces D) := by
  obtain ⟨T, z⟩ := h.supp
  rw [GaussianFoundations.Flag.eht_eq_ofReal_of_finiteHeight (bdl_average₂ h t), av_eq_average₂ h z]
  refine ENNReal.ofReal_le_ofReal (((h.avg T).ht_step_le t).trans ?_)
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left (integral_norm_le h k cap z) zero_le_two

theorem lintegral_eht_av_le (h : Marks D m) (k : Marks D b) (cap : ∀ᵐ ω ∂allPlaces D, (m ω ∈ Set.Icc (GaussianFoundations.Flag.const (-b ω)) (GaussianFoundations.Flag.const (b ω)))) :
    ∫⁻ t, extendedHeight ((av D m) t) ≤ .ofReal (4 * (∫ ω, b ω ∂allPlaces D) ^ 2) := by
  obtain ⟨T, z⟩ := h.supp
  change GaussianFoundations.Flag.height ((av D m) : L.SubspaceFlag) ≤ _
  rw [av_eq_average₂ h z]
  refine (h.avg T).height_le.trans (ENNReal.ofReal_le_ofReal ?_)
  have := pow_le_pow_left₀ (integral_nonneg fun ω => GaussianFoundations.Flag.norm_nonneg _) (integral_norm_le h k cap z) 2
  rw [one_mul]
  exact (div_le_div_of_nonneg_right this zero_le_four).trans (by linarith [sq_nonneg (∫ ω, b ω ∂allPlaces D)])

theorem integral_single [DecidableEq Nat.Primes] (r : Nat.Primes) (s : ℝ) : ∫ ω, (if ω.1 = r then s else 0) ∂allPlaces D = s := by
  rw [← integral_unitLoads (T := {r}) fun ω n => if_neg (by simpa using n)]
  exact (GaussianFoundations.Motives.Avg.integral_unit (Marks.single r s).marks).trans (by simp)

theorem exists_dist_av_lt (X : L.Sub Unit) {ε : ℝ} (e : 0 < ε) : ∃ (c : PrimePlace L → ℝ) (t : ℝ), Marks D c ∧
    dist X ((av D fun ω => ((c ω : ℝ) • GaussianFoundations.Flag.ind X)) t) < ε := by
  classical
  obtain ⟨Y, y, near⟩ : ∃ Y : L.Sub Unit, Bdl Y ∧ dist X Y < min (ε / 2) (ε ^ 2 / 8) :=
    Metric.mem_closure_iff.1 (GaussianFoundations.Degrees.dense X) _ (by positivity)
  obtain ⟨n1, n2⟩ := lt_min_iff.1 near
  obtain ⟨s, pos, large⟩ := exists_pos_lt_mul (show 0 < ε ^ 2 / 8 by positivity) (2 * GaussianFoundations.ht Y)
  obtain ⟨c, k, nn, int⟩ : ∃ c : PrimePlace L → ℝ, Marks D c ∧ (∀ ω, 0 ≤ c ω) ∧ ∫ ω, c ω ∂allPlaces D = s :=
    ⟨_, .single ⟨2, Nat.prime_two⟩ s, fun ω => by positivity, integral_single _ s⟩
  have h := k.map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul · (GaussianFoundations.Flag.ind X)) (GaussianFoundations.Flag.zero_smul _)
  have a1 := integral_pair_sub_pair_av_le (GaussianFoundations.Flag.ind Y) h
  have a2 := pow_le_pow_left₀ (GaussianFoundations.Flag.norm_nonneg _) (norm_av_le₂ h) 2
  have e1 : ∫⁻ t, extendedHeight ((GaussianFoundations.Flag.ind Y) t) = .ofReal (GaussianFoundations.ht Y) := (GaussianFoundations.Flag.height_ind Y).trans (GaussianFoundations.Flag.eht_eq_ofReal_of_finiteHeight y)
  rw [e1, ENNReal.ofReal_le_ofReal_iff (GaussianFoundations.Degrees.ht_nonneg y)] at a1
  simp only [GaussianFoundations.Flag.pair_smul_left _ _ (nn _), GaussianFoundations.Flag.norm_smul _ (nn _), integral_mul_const, int, mul_pow, ← GaussianFoundations.Flag.pair_self (GaussianFoundations.Flag.ind X), pair_ind, inf_idem] at a1 a2
  suffices ∃ t, dist ((av D fun ω => ((c ω : ℝ) • GaussianFoundations.Flag.ind X)) t) Y < ε / 2 from this.elim fun t d =>
    ⟨c, t, k, (dist_triangle_right _ _ Y).trans_lt (by linarith)⟩
  generalize av D _ = z at a1 a2
  by_contra! far
  have d := dist_sq_eq z ((s : ℝ) • GaussianFoundations.Flag.ind Y)
  rw [GaussianFoundations.Flag.pair_smul_right _ _ pos.le, GaussianFoundations.Flag.norm_smul _ pos.le, mul_pow, ← GaussianFoundations.Flag.pair_self (GaussianFoundations.Flag.ind Y), pair_ind, inf_idem] at d
  rw [GaussianFoundations.dist_eq_excess_add_excess, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_comm Y] at n2
  have l : s * (ε / 2) ≤ dist z ((s : ℝ) • GaussianFoundations.Flag.ind Y) := by
    have c := d1_le z ((s : ℝ) • GaussianFoundations.Flag.ind Y)
    rw [rate_eq, Real.sqrt_one, one_mul, ← integral_dist_cut] at c
    refine le_trans ?_ ((setIntegral_le_integral (s := Set.Ioc 0 s) (integrable_dist_cut ..) (.of_forall fun _ => dist_nonneg)).trans c)
    refine le_trans (by simp [pos.le]) (setIntegral_mono_on (f := fun _ => ε / 2) (by simp) (integrable_dist_cut ..).integrableOn
      measurableSet_Ioc fun t i => ?_)
    rw [cut_dil_ind, if_neg i.1.not_ge, if_pos i.2]
    exact far t
  have := pow_le_pow_left₀ (by positivity) l 2
  nlinarith [mul_lt_mul_of_pos_left n2 (pow_pos pos 2), mul_lt_mul_of_pos_left large pos, mul_le_mul_of_nonneg_left a1 pos.le]

theorem average_linear {κ : Type} [Fintype κ] {fl : (κ → ℝ) → GaussianFoundations.Flag (L.Sub Unit)} {e : κ → ℝ} (hodgeTate_of_fontaineLaffaille : ∀ c t, extendedHeight ((fl c) t) = 0)
    (hp : ∀ c c', GaussianFoundations.Flag.pair (fl c) (fl c') = ∑ k, c k * c' k * e k) (add : ∀ c c', fl (c + c') = (fl c + fl c'))
    {c : PrimePlace L → κ → ℝ} (h : Marks D c) : av D (fun ω => fl (c ω)) = fl fun k => ∫ ω, c ω k ∂allPlaces D := by
  classical
  have zero : fl 0 = 0 := GaussianFoundations.Flag.norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [← GaussianFoundations.Flag.pair_self, hp]; simp))
  have int {c : PrimePlace L → κ → ℝ} (h : Marks D c) (k) : Integrable (fun ω => c ω k) (allPlaces D) := (h.map (· k) rfl).integrable
  have low {c : PrimePlace L → κ → ℝ} (h : Marks D c) (d) :
      ∑ k, (∫ ω, c ω k ∂allPlaces D) * d k * e k ≤ GaussianFoundations.Flag.pair (av D fun ω => fl (c ω)) (fl d) := by
    have := integral_pair_sub_pair_av_le (fl d) (h.map fl zero)
    simp only [hodgeTate_of_fontaineLaffaille, lintegral_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, sub_nonpos, hp] at this
    rw [integral_finsetSum _ fun k _ => ((int h k).mul_const _).mul_const _] at this
    simpa only [integral_mul_const] using this
  have eq {c : PrimePlace L → κ → ℝ} (h : Marks D c) (d) :
      GaussianFoundations.Flag.pair (av D fun ω => fl (c ω)) (fl d) = ∑ k, (∫ ω, c ω k ∂allPlaces D) * d k * e k := by
    have a := GaussianFoundations.Flag.le_pair_add_left (fl d) (fl (-d)) (av D fun ω => fl (c ω))
    rw [← add, add_neg_cancel, zero, GaussianFoundations.Flag.pair_zero_left, GaussianFoundations.Flag.pair_comm (fl d), GaussianFoundations.Flag.pair_comm (fl (-d))] at a
    have b := low h (-d)
    simp only [Pi.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib] at b
    linarith [low h d]
  have next {c : PrimePlace L → κ → ℝ} {a : PrimePlace L → ℝ} (h : Marks D c) (i : Marks D a) (nn : ∀ ω, 0 ≤ a ω) (r : κ → ℝ)
      (g : av D (fun ω => fl (c ω)) = fl fun k => ∫ ω, c ω k ∂allPlaces D) :
      av D (fun ω => fl (c ω + a ω • r)) = fl fun k => ∫ ω, (c ω + a ω • r) k ∂allPlaces D := by
    have h' := h.map₂ i (fun x t => x + t • r) (by simp)
    have sz ω : ‖fl (a ω • r)‖ = a ω * ‖fl r‖ := by
      refine (pow_left_inj₀ (GaussianFoundations.Flag.norm_nonneg _) (mul_nonneg (nn ω) (GaussianFoundations.Flag.norm_nonneg _)) two_ne_zero).1 ?_
      rw [mul_pow, ← GaussianFoundations.Flag.pair_self, ← GaussianFoundations.Flag.pair_self, hp, hp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have d := pow_le_pow_left₀ dist_nonneg (dist_average_le₂ (h'.map fl zero) (h.map fl zero)) 2
    rw [g, dist_sq_eq, eq h', ← GaussianFoundations.Flag.pair_self (fl _), hp] at d
    simp only [add, dist_add_left_eq_norm, sz, integral_mul_const, mul_pow, ← GaussianFoundations.Flag.pair_self (fl r), hp] at d
    simp only [← add] at d
    refine eq_of_pair ?_ (by rw [eq h', ← GaussianFoundations.Flag.pair_self, hp])
    rw [eq h']
    have s k : ∫ ω, (c ω + a ω • r) k ∂allPlaces D = (∫ ω, c ω k ∂allPlaces D) + (∫ ω, a ω ∂allPlaces D) * r k := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add (int h k) (i.integrable.mul_const _), integral_mul_const]
    simp only [s] at d ⊢
    generalize ∫ ω, a ω ∂allPlaces D = ε at d ⊢
    have (C : κ → ℝ) : ∑ k, (C k + ε * r k) * (C k + ε * r k) * e k =
        ε ^ 2 * ∑ k, r k * r k * e k + 2 * ∑ k, (C k + ε * r k) * C k * e k - ∑ k, C k * C k * e k := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    linarith
  have all (S : Finset κ) : av D (fun ω => fl fun k => if k ∈ S then c ω k else 0) =
      fl fun k => ∫ ω, (if k ∈ S then c ω k else 0) ∂allPlaces D := by
    induction S using Finset.induction with
    | empty => simpa [← Pi.zero_def, zero] using average_zero_eq
    | insert j S n ih =>
      have h₀ := h.map (fun x k => if k ∈ S then x k else 0) (by ext; simp)
      have p := h.map (fun x => (x j)⁺) (by simp)
      have q := h.map (fun x => (x j)⁻) (by simp)
      have := next (h₀.map₂ p (fun x t => x + t • Pi.single j 1) (by simp)) q (fun _ => negPart_nonneg _) (Pi.single j (-1))
        (next h₀ p (fun _ => posPart_nonneg _) (Pi.single j 1) ih)
      have e ω : ((fun k => if k ∈ S then c ω k else 0) + (c ω j)⁺ • Pi.single j 1 + (c ω j)⁻ • Pi.single j (-1) : κ → ℝ) =
          fun k => if k ∈ insert j S then c ω k else 0 := by
        ext k
        by_cases x : k = j
        · subst x; simp [n, ← sub_eq_add_neg]
        · simp [x]
      simpa only [e] using this
  simpa using all Finset.univ

end ShtukaTheory.ModelOverPrimes
