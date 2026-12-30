import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.ApproximateGeneratorBounds
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.SingleTranslates
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ShtukaSquare

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal Image Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open Gens (all)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground termwise termwise_const)
open scoped ENNReal NNReal FormsAsCovers.Blur.True
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι κ : Type}
open FormsAsCovers.Blur.True (IsScalar isScalar_mk)
open Grand.Variety (commute_evenEmbedding_oddEmbedding map_ev map_oddEmbedding evenEmbedding_apart_oddEmbedding)

section
variable {R : Type} [Sections R] {ε t : ℝ}

theorem exists_common (ample : ∀ t ≥ 0, ∃ σ ∈ Blur.sec R t, IsUnit σ) {c : ι → R} {w : ℝ}
    (h : ∀ i, ∃ σ ∈ Blur.sec R w, IsUnit σ ∧ ∃ τ ∈ Blur.sec R w, ‖ev (c i) * od σ - τ‖ ≤ ε) (s : Finset ι) (pt : s.card * w ≤ t) :
    ∃ σ ∈ Blur.sec R t, IsUnit σ ∧ ∀ i ∈ s, ∃ τ ∈ Blur.sec R t, ‖ev (c i) * od σ - τ‖ ≤ ε := by
  classical
  have key {c σ σ' : R} {t w} (J) (m : σ' ∈ Blur.sec R (t - w)) (h : ∃ τ ∈ Blur.sec R w, ‖ev c * od σ - τ‖ ≤ ε) : ∃ τ ∈ Blur.sec R t, ‖ev c * od (move J σ * σ') - τ‖ ≤ ε := by
    obtain ⟨τ, k, le⟩ := h
    obtain ⟨g, a⟩ := exists_move_eq odd σ; obtain ⟨g', b⟩ := exists_move_eq (J.trans odd) σ
    have e : (g' * g⁻¹) • od σ = od (move J σ) := by simp only [od, moveHom_apply, Variety.move_move', a, b, mul_smul, inv_smul_smul]
    obtain ⟨γ, x, y⟩ := (evenEmbedding_apart_oddEmbedding c σ).exists_glue (g := 1) (h := g' * g⁻¹) (by rw [one_smul, e]; exact evenEmbedding_apart_oddEmbedding ..)
    refine ⟨γ • τ * od σ', by simpa using! mul_mem_sec (Image.copy_mem γ k) (Image.move_mem odd m), ?_⟩
    rw [← rank_smul (g := γ), smul_sub, smul_mul', x, y, one_smul, e] at le
    rw [map_mul, ← mul_assoc, ← sub_mul]; exact (rank_mul_le_left ..).trans le
  induction s using Finset.induction generalizing t with
  | empty => simpa using ample t (by simpa using pt)
  | insert i s n k =>
    obtain ⟨σ, m, u, k⟩ := k (t := t - w) (by simp [n] at pt; linarith); obtain ⟨σ', m', u', k'⟩ := h i
    exact ⟨ev σ * od σ', by simpa using! mul_mem_sec (Image.move_mem even m) (Image.move_mem odd m'), (u.map ev).mul (u'.map od),
      (Finset.forall_mem_insert ..).2 ⟨(commute_evenEmbedding_oddEmbedding σ σ').eq ▸ key odd (Image.move_mem even m) k', fun i x => key even (by simpa using! Image.move_mem odd m') (k i x)⟩⟩

end

variable {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V}
  {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M} [NeZero (2 * frank n - 2)] {γ : ℕ → V}
  {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
local notation "𝕐" => M.X.geometry.toSpace
set_option maxHeartbeats 1600000
open Diagonal (mono)

theorem shift_mem (g) {a : ℝ} {s} (m : s ∈ Blur.sec M.X.Lim a) : shift M g s ∈ Blur.sec M.X.Lim a :=
  termwise_const (M.acts.hom g) s ▸ (M.X.symmetric 𝔾 (A := M.acts)).1.sec (fun _ => g) m

omit [NeZero (2 * frank n - 2)] in
theorem scalar_theta (t) : IsScalar (HodgeSquare.theta M γ t) := isScalar_mk (.of_forall fun _ => M.scalar _)

variable (mem) in
include mem in
theorem theta_mem {t : ℝ} (p : 0 ≤ t) : HodgeSquare.theta M γ t ∈ Blur.sec M.X.Lim t :=
  M.X.tower.scalar_mem ((FormsAsCovers.Blur.True.approx_nonneg (t := fun _ : Unit => t) fun _ => p).mono fun j p => (M.scalars (p ())).ge ⟨_, Set.smul_mem_smul_set (mem j), rfl⟩)

theorem mono_sec {t : ℚ} {u : V} (p : 0 ≤ t) (m : u.1 ∈ thetas n) : mono M (t • u) ∈ Blur.sec M.X.Lim t :=
  M.X.tower.scalar_mem (a := FormsAsCovers.Blur.True.real fun _ => t) <| .of_forall fun _ => by rw [FormsAsCovers.Blur.True.approx_rat]; exact (M.scalars p).ge ⟨_, ⟨u, m, rfl⟩, rfl⟩

theorem fst_mem {a : ℚ} {s : M.X.Lim} (m : s ∈ Blur.sec M.X.Lim a) : (𝕊).fst s ∈ (𝕊).graded.sec (a, 0) :=
  show _ ∈ (𝕊).sec (a, (0 : ℚ)) by rw [Rat.cast_zero]; exact (Q.mem_sec₁ mem m).1

theorem snd_mem {a : ℚ} {s : M.X.Lim} (m : s ∈ Blur.sec M.X.Lim a) : (𝕊).snd s ∈ (𝕊).graded.sec (0, a) :=
  show _ ∈ (𝕊).sec ((0 : ℚ), a) by rw [Rat.cast_zero]; exact (Q.mem_sec₁ mem m).2

theorem cross_mem {a b : ℚ} {s s' : M.X.Lim} (m : s ∈ Blur.sec M.X.Lim b) (k : s' ∈ Blur.sec M.X.Lim (a + b)) : (𝕊).snd s * (𝕊).fst s' ∈ (𝕊).graded.sec (a + b, b) := by
  have := (𝕊).graded.mul_mem (snd_mem m) (fst_mem (a := a + b) (s := s') (by rwa [Rat.cast_add]))
  rwa [Prod.mk_add_mk, zero_add, add_zero] at this

theorem exists_settled (le : 𝔾 ≤ Label n) (settles : NearlyContainsFixedTheta γ) (g : 𝔾) {η D : ℚ} (pη : 0 < η) (pD : 0 ≤ D) :
    ∃ v : V, v.1 ∈ thetas n ∧ shift M g (HodgeSquare.theta M γ D) * mono M ((η * D - D) • v) ∈ Blur.sec M.X.Lim (η * D : ℚ) := by
  obtain ⟨v, m, rest⟩ := settles η pη
  have : HodgeSquare.theta M γ D * mono M ((η * D - D) • v) ∈ Blur.sec M.X.Lim (η * D : ℚ) := Set.mem_of_eq_of_mem (map_mul (UltraPower.mk late) ..).symm <|
    M.X.tower.scalar_mem (a := FormsAsCovers.Blur.True.real fun _ => η * D) <| rest.mono fun i ⟨r, k, e⟩ => by
      rw [FormsAsCovers.Blur.True.approx_rat, M.scalars (by positivity)]
      refine ⟨_, ⟨r, k, rfl⟩, .trans (congrArg M.x ?_) (M.x.map_add_eq_mul ..)⟩
      erw [FormsAsCovers.Blur.True.approx_rat (fun _ => D)]; linear_combination (norm := module) D • e
  refine ⟨⟨_, stable g v⟩, ⟨m.1.act _, by simpa using m.2.1, by rw [Test.integral_act, (le g.2).2, one_smul, m.2.2]⟩, Set.mem_of_eq_of_mem ?_ (shift_mem g this)⟩
  rw [map_mul]
  exact congrArg _ ((UltraPower.map_diag ..).trans (congrArg _ ((M.hom_x ..).trans (congrArg _ (Subtype.ext (smul_comm g.1 (_ : ℝ) _)))))).symm

variable (Q mem) in
include mem in
theorem exists_ratios [Fintype ι] {u : ι → V} {v : V} (mu : ∀ l, (u l).1 ∈ thetas n) (mv : v.1 ∈ thetas n) (D : ℚ) (z : M.X.Lim) {t ε : ℝ} (pt : 0 < t) (pε : 0 < ε) :
    ∃ σ ∈ Blur.sec M.X.Lim t, IsUnit σ ∧ ∃ f : ι → M.X.Lim, f ⫫ σ ∧ (f, σ) ⫫ z ∧
      ∀ l, f l ∈ Set.range Q.pair.fam ∧ ∃ τ ∈ Blur.sec M.X.Lim t, 1 - ε ≤ ‖τ‖ ∧ ‖mono M (D • v) * (f l * σ) - mono M (D • u l) * τ‖ ≤ ε := by
  obtain ⟨s, ps, small⟩ := exists_pos_rat_lt (show 0 < t / (Fintype.card ι + 1) by positivity)
  have one (l) : ∃ f : Op (Sht (matrices L) n), IsUnit f ∧ ∃ σ ∈ Blur.sec M.X.Lim s, IsUnit σ ∧
      ∃ τ ∈ Blur.sec M.X.Lim s, ‖ev (mono M (D • v - D • u l) * UltraPower.diag late (Variety.emb _ M.X.F f)) * od σ - τ‖ ≤ ε := by
    obtain e | ne := eq_or_ne (D • u l) (D • v)
    · have m := theta_mem (M := M) mem (Rat.cast_nonneg.2 ps.le)
      exact ⟨1, isUnit_one, _, m, (scalar_theta _).1, _, m, by simpa [e, (scalar_theta _).odd_eq_self] using pε.le⟩
    let ψ : Exponent n := ⟨(D : ℝ) • ((u l).1 - v.1), by simp [(mu l).2.1, mv.2.1], by
      simp [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub (u l).1.integrable v.1.integrable, (mu l).2.2, mv.2.2]⟩
    obtain ⟨i, σ, x, τ, y, unit, near⟩ := (M.tame (ψ := ψ) (D • (u l - v)).2
      (fun e => ne (sub_eq_zero.1 ((smul_sub ..).symm.trans (Subtype.ext (congrArg Exponent.val e))))) ps pε).exists
    rw [map_mul, show UltraPower.diag late (M.x (-⟨ψ.val, _⟩)) = mono M (D • v - D • u l) from congrArg (mono M) (show -(D • (u l - v)) = _ by module)] at near
    exact ⟨_, (𝓖.u ψ i).rep.isUnit.map Volume.ofMap, σ, x, unit, τ, y, near⟩
  choose f unit one using one
  obtain ⟨σ, m, uσ, near⟩ := exists_common (fun _ p => ⟨_, theta_mem mem p, (scalar_theta _).1⟩) one .univ (t := t)
    (by rw [lt_div_iff₀ (by positivity)] at small; have : (0 : ℝ) < s := (by positivity); rw [Finset.card_univ]; linarith)
  let F (l) : M.X.Lim := UltraPower.diag late (Variety.emb _ M.X.F (f l))
  obtain ⟨g, apart⟩ := exists_apart_copy (fun l => ev (F l), od σ) z
  have uσ' : IsUnit (g • od σ) := by rw [isUnit_iff_rank, rank_smul]; exact isUnit_iff_rank.1 (uσ.map od)
  refine ⟨g • od σ, Image.copy_mem g (Image.move_mem _ m), uσ', g • fun l => ev (F l),
    ((lies_pi.2 fun l => Variety.lies_ev (F l)).apart (Variety.lies_range_odd_oddEmbedding σ) Variety.disjoint_halves).smul g, apart, fun l => ⟨⟨g • ev (f l), ?_⟩, ?_⟩⟩
  · exact (congrArg (UltraPower.diag late) (Q.fixed_eq _)).trans (by simp only [map_smul, map_ev]; rfl)
  obtain ⟨τ, m, le⟩ := near l (by simp)
  have c := isScalar_mono (M := M) (D • v - D • u l)
  rw [← rank_smul (g := g), map_mul, c.ev_eq, smul_sub, smul_mul', smul_mul', c.fixed, mul_assoc] at le
  refine ⟨g • τ, Image.copy_mem g m, ?_, le_trans (le_of_eq ?_) ((rank_mul_le_right (mono M (D • u l)) _).trans le)⟩
  · have := (norm_sub_norm_le ..).trans le
    rw [rank_unit_mul c.1, ← smul_mul', rank_smul, isUnit_iff_rank.1 (((((unit l).map (Variety.emb _ M.X.F)).map (UltraPower.diag late)).map ev).mul (uσ.map od))] at this
    linarith
  · rw [mul_sub, ← mul_assoc (mono M (D • u l)), ← AddChar.map_add_eq_mul, add_sub_cancel]; rfl

variable (M) in
theorem eventually_nearly_surjective {Z : Set ℝ} (compact : IsCompact Z) {ζ : ℝ≥0∞} (p : 0 < ζ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Z, ∀ e ≤ ε + ε, ∀ τ ∈ Blur.sec M.X.Lim e, 1 - ε ≤ ‖τ‖ → (𝕐).G ((𝕐).Γ t) ((𝕐).im τ (t - e)) ≤ ζ := by
  have : Continuous fun x : ℝ × ℝ => ENNReal.ofReal (M.X.geometry.len (M.X.geometry.Γ x.2) - (1 - x.1) * M.X.geometry.len (M.X.geometry.Γ (x.2 - (x.1 + x.1)))) :=
    ENNReal.continuous_ofReal.comp (by simp only [M.X.len_eq]; fun_prop)
  refine compact.eventually_forall_of_forall_eventually fun t _ => ((this.tendsto (0, t)).eventually_le_const (u := ζ) (by simpa)).mono fun x h e l τ m big => ?_
  have := coker_le 𝕐 m (x.2 - e)
  rw [add_sub_cancel] at this
  refine this.trans (le_trans (ENNReal.ofReal_le_ofReal (sub_le_sub_left (mul_le_mul big ?_ ((𝕐).len_nonneg _) (norm_nonneg _)) _)) h)
  have := M.X.tower.v_pos
  simp only [M.X.len_eq, FormsAsCovers.Blur.True.Tower.len, Function.const]; gcongr

variable (M) in
theorem exists_scalars {b t : ℚ} (pb : 0 < b) (pt : 0 < t) {ζ : ℝ≥0∞} (p : 0 < ζ) : ∃ (ι : Type) (_ : Fintype ι) (u : ι → V), (∀ l, (u l).1 ∈ thetas n) ∧
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ D ∈ Set.Icc 0 b, ∀ e : ℚ, e ≤ ε + ε → ∀ τ : ι → M.X.Lim, (∀ l, τ l ∈ Blur.sec M.X.Lim e ∧ 1 - ε ≤ ‖τ l‖) →
      (𝕐).G ((𝕐).Γ (b + t : ℚ)) (idealInDegree 𝕐 (.range fun l => (D + e, mono M (D • u l) * τ l)) (b + t)) ≤ ζ := by
  have pv := mul_pos M.X.tower.v_pos (FormsAsCovers.Blur.True.Pos.monomial (t := fun _ : Unit => b + t) (fun _ => add_pos pb pt) (2 * frank n - 2))
  have len : (𝕐).G ((𝕐).Γ (b + t : ℚ)) ⊥ = _ := (M.X.tower.Rk_Γ _).trans (congrArg _ (show _ = M.X.tower.v * FormsAsCovers.Blur.True.monomial (2 * frank n - 2) fun _ : Unit => b + t by
    simp [FormsAsCovers.Blur.True.Tower.len, FormsAsCovers.Blur.True.monomial, show (0 : ℝ) ≤ b + t by positivity]))
  obtain ⟨x, lt, px, small⟩ := ((eventually_gt_nhds pv).and (((ENNReal.continuous_ofReal.comp (continuous_sub_left
    (M.X.tower.v * FormsAsCovers.Blur.True.monomial (2 * frank n - 2) fun _ : Unit => b + t))).tendsto _).eventually_le_const (u := ζ / 2) (by simpa using p.ne'))).exists_lt
  obtain ⟨C, sub, fin, big⟩ := M.X.tower.generate (a := fun _ => b) (t := fun _ => t) (fun _ => pb) (fun _ => pt) px lt
  have := fin.fintype
  have low := le_Rk_image M.X.tower (s := fun (c : C) _ => c) (t := fun _ => FormsAsCovers.Blur.True.real fun _ => t) (c := 1) (v := x) (by positivity)
    fun ε p => .of_forall fun _ => (big _ (sub_lt_self 1 p)).mono fun i l => by
      rw [← Variety.excess_image_oddEmbedding (fin.mul (M.X.tower.finite ..)) Set.finite_empty, Set.image_empty] at l
      refine l.trans (Variety.excess_mono le_rfl ?_ le_rfl)
      rintro _ ⟨_, ⟨c, x, z, y, rfl⟩, rfl⟩
      have k := M.X.tower.scalar (sub x)
      exact Set.mem_iUnion_of_mem ⟨c, x⟩ ⟨_, ⟨c, rfl, rfl⟩, _, ⟨z, by simpa using y, rfl⟩, by simp only [map_mul, k.ev_eq, k.odd_eq_self]⟩
  have each (c : C) : ∃ u : V, u.1 ∈ thetas n ∧ M.x (b • u) = c := by obtain ⟨_, ⟨u, m, rfl⟩, e⟩ := (M.scalars pb.le).le (sub c.2); exact ⟨u, m, e⟩
  choose u mu eu using each
  replace low : .ofReal x ≤ (𝕐).G (⨆ c, (𝕐).im (mono M (b • u c)) t) ⊥ := by simp only [one_mul, ← eu] at low; exact low
  refine ⟨C, ‹_›, u, mu, (eventually_nearly_surjective M (isCompact_Icc (a := (t : ℝ)) (b := b + t)) (ENNReal.div_pos (ENNReal.half_pos p.ne').ne' (b := Fintype.card C) (by simp))).mono
    fun ε slim D i e l τ h => ((𝕐).G.triangle _ (⨆ c, (𝕐).im (mono M (D • u c)) ((b + t : ℚ) - D)) _).trans ((add_le_add ?_ ?_).trans (ENNReal.add_halves ζ).le)⟩
  · refine ((𝕐).G.anti_right (Y' := ⨆ c, (𝕐).im (mono M (b • u c)) t) (iSup_mono fun c => ?_)).trans (le_trans ?_ small)
    · have := (𝕐).im_mul_le (mono M (D • u c)) (mono_sec (sub_nonneg.2 i.2) (mu c)) t
      rwa [← AddChar.map_add_eq_mul, ← add_smul, add_sub_cancel, Rat.cast_sub, sub_add_eq_add_sub, ← Rat.cast_add] at this
    rw [Function.comp, ENNReal.ofReal_sub _ px.le, ← len, ← (𝕐).G.add_of_le (Y := ⨆ c, (𝕐).im (mono M (b • u c)) t)
      (iSup_le fun c => by simpa using (𝕐).im_le (mono_sec pb.le (mu c)) t) bot_le]
    exact ENNReal.le_sub_of_add_le_right (by simp) (add_le_add le_rfl low)
  refine ((𝕐).G.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun c _ => le_trans ((𝕐).G.anti_right ?_) (((𝕐).G.map_le ((𝕐).act (mono M (D • u c))) ..).trans
    (slim _ ⟨by norm_cast; linarith [i.2], by norm_cast; linarith [i.1]⟩ e l _ (h c).1 (h c).2))).trans (by simpa using ENNReal.mul_div_le))
  rw [idealInDegree, iSup_range]
  exact le_iSup_of_le c (((𝕐).times_mul ..).ge.trans (by rw [Rat.cast_add D, sub_sub]))

def Locally (le : 𝔾 ≤ Label n) (P : 𝔾 → Set (Label n) → ℝ → Prop) : Prop := ∀ᶠ δ in 𝓝[>] 0, ∀ x, ∀ᶠ U in (𝓝 x).smallSets, ∀ g, Subgroup.inclusion le g ∈ U → P g U δ

variable (Q mem) in
theorem locally_nearly [Finite ι] (le : 𝔾 ≤ Label n) {a : ι → M.X.Lim} (m : ∀ i, a i ∈ Set.range Q.pair.fam) {ε} (p : 0 < ε) :
    Locally le fun g U δ => ∀ i, (𝕊).Nearly U δ ε ((𝕊).fst (shift M g (a i)) - (𝕊).snd (a i)) := by
  suffices ∀ i, Locally le fun g U δ => (𝕊).Nearly U δ ε ((𝕊).fst (shift M g (a i)) - (𝕊).snd (a i)) from
    (eventually_all.2 this).mono fun _ h x => (eventually_all.2 (h · x)).mono fun _ h g m i => h i g m
  intro i
  obtain ⟨b, e⟩ := m i
  obtain ⟨θ, pθ, near⟩ := (𝕊).congruence b (div_pos p three_pos)
  filter_upwards [Ioc_mem_nhdsGT pθ] with δ l x
  obtain ⟨U₀, nhds, near⟩ := near x
  filter_upwards [eventually_smallSets_subset.2 (inter_mem nhds (eventually_translate x b (div_pos p three_pos)))] with U sub g m
  have : shift M g (a i) = (𝕊).fam (Diagonal.translate (Subgroup.inclusion le g) b) := e ▸ (UltraPower.map_diag ..).trans
    (congrArg _ ((congrArg _ (Q.fixed_eq _)).trans ((M.hom_emb ..).trans (Q.fixed_eq _).symm)))
  have far : ‖(𝕊).fst (shift M g (a i)) - (𝕊).fst ((𝕊).fam (Diagonal.translate x b))‖ ≤ ε / 3 := by
    rw [this, ← map_sub, ← map_sub, OpHom.rank_map, norm_ringHom, norm_sub_rev]; exact (sub m).2
  rw [← sub_add_sub_cancel _ ((𝕊).fst ((𝕊).fam (Diagonal.translate x b)))]
  exact ((Pair.Nearly.of_norm far).add (e ▸ near.subset fun _ k => (sub k).1)).mono l.2 (by linarith)

theorem nearly_cross {S : Square L n} {U δ ε} (y x : S.R₁ →+* S.R) (py : ∀ s, y s ∈ S.poly) (px : ∀ s, x s ∈ S.poly) {a f σ q s : S.R₁} (one : ‖a * σ - q‖ ≤ ε)
    (two : ‖f * σ - s‖ ≤ ε) (na : S.Nearly U δ ε (y a - x a)) (nf : S.Nearly U δ ε (y f - x f)) (c₁ : Commute (y σ) (x f)) (c₂ : Commute (x σ) (y f)) (c₃ : Commute (x σ) (y σ)) :
    S.Nearly U δ (6 * ε) (y q * x s - x q * y s) := by
  have far (y x : S.R₁ →+* S.R) : ‖y q * x s - y (a * σ) * x (f * σ)‖ ≤ ε + ε := (Hall.IsRank.mul_sub_le ..).trans <| by
    rw [← map_sub, ← map_sub, norm_ringHom, norm_ringHom, norm_sub_rev, norm_sub_rev s]; exact add_le_add one two
  convert ((Pair.Nearly.of_norm (far y x)).sub (.of_norm (far x y))).add (((na.mul_right (px f)).sub (nf.mul_left (px a))).mul_right (S.poly.mul_mem (py σ) (px σ))) using 1
  · ring
  · simp only [map_mul, c₁.mul_mul_mul_comm, c₂.mul_mul_mul_comm, c₃.eq]; noncomm_ring

variable (Q mem) in
def Moved (g : 𝔾) (N : M.X.Lim) (q : κ → M.X.Lim) (σ : ι → M.X.Lim) (U : Set (Label n)) (δ ε : ℝ) (q' : κ → M.X.Lim) : Prop := ∀ l, ∃ θ : (consts M.X.Lim)ˣ,
  ∀ i, (𝕊).Nearly U δ ε ((𝕊).fst (q' i) * (𝕊).snd (od (σ l) : M.X.Lim) - (𝕊).snd (q i) * od ((𝕊).snd N * (𝕊).fst (θ.1.1 * shift M g (σ l) * θ⁻¹.1.1)))

variable (Q mem) in
theorem exists_moved [Fintype ι] [Finite κ] (le : 𝔾 ≤ Label n) (settles : NearlyContainsFixedTheta γ) {u : ι → V} (mu : ∀ l, (u l).1 ∈ thetas n) {g₀ : 𝔾} {D w : ℚ} {ε : ℝ} (pD : 0 ≤ D)
    (pw : 0 ≤ w) (pε : 0 < ε) {q : κ → M.X.Lim} {σ} (mσ : σ ∈ Blur.sec M.X.Lim w) (uσ : IsUnit σ)
    (fixed : ∀ i, ∃ a : M.X.Lim, a ∈ Set.range Q.pair.fam ∧ ‖shift M g₀ (HodgeSquare.theta M γ (D - w)) * ev a * od σ - q i‖ ≤ ε) :
    ∃ (e : ℚ) (τ : ι → M.X.Lim), 0 ≤ e ∧ e ≤ w + ε ∧ (∀ l, τ l ∈ Blur.sec M.X.Lim e ∧ 1 - ε ≤ ‖τ l‖) ∧
      ∃ N ∈ Blur.sec M.X.Lim e, IsUnit N ∧ ∃ z : Option ι → M.X.Lim, Locally le fun g U δ => ∀ (c : Laurent.Sym) (θ : (consts M.X.Lim)ˣ), c • z ⫫ z →
        (∀ i, θ.1.1 * shift M g (z i) = c • shift M g (z i) * θ.1.1) →
          Moved Q mem g N q (fun l => mono M (D • u l) * τ l) U δ (8 * ε) fun i => od θ.1.1 * shift M g (q i) * od (shift M g N * θ⁻¹.1.1) := by
  choose a fa near using fixed
  obtain ⟨t, pt, lt⟩ := exists_pos_rat_lt (half_pos pε)
  obtain ⟨η, pη, lη⟩ := exists_pos_mul_lt pt D
  obtain ⟨v, mv, m₂⟩ := exists_settled (M := M) le settles g₀ pη pD
  obtain ⟨σ₀, m₀, u₀, f, apart, apart', rest⟩ := exists_ratios Q mem mu mv D σ (Rat.cast_pos.2 pt) pε
  choose ff τ mτ big ratio using rest
  rw [prod_apart] at apart'
  have Θ (t) := (scalar_theta (M := M) (γ := γ) t).map (shift M g₀)
  have X := isScalar_mono (M := M)
  have m₁ := mul_mem_sec (shift_mem g₀ (theta_mem (M := M) mem (Rat.cast_nonneg.2 pw))) (mono_sec (t := η * D) (by positivity) mv)
  have s₁ := (Θ w).mul (X ((η * D) • v)); have s₂ := (Θ D).mul (X ((η * D - D) • v))
  have eq : shift M g₀ (HodgeSquare.theta M γ (D - w)) * (shift M g₀ (HodgeSquare.theta M γ w) * mono M ((η * D) • v)) =
      shift M g₀ (HodgeSquare.theta M γ D) * mono M ((η * D - D) • v) * mono M (D • v) := by
    rw [← mul_assoc, ← map_mul, mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← add_smul, sub_add_cancel, sub_add_cancel]
  have s₀ := Θ (D - w); replace X := X (D • v)
  generalize shift M g₀ (HodgeSquare.theta M γ w) * mono M ((η * D) • v) = ϑ₁, shift M g₀ (HodgeSquare.theta M γ D) * mono M ((η * D - D) • v) = ϑ₂,
    shift M g₀ (HodgeSquare.theta M γ (D - w)) = ϑ, mono M (D • v) = x at eq m₁ m₂ s₀ s₁ s₂ near X ratio
  have mτ' (l) : τ l * (σ * ϑ₂) ∈ Blur.sec M.X.Lim (t + (w + η * D) : ℚ) := by simpa using mul_mem_sec (mτ l) (mul_mem_sec mσ m₂)
  have mN : σ₀ * ϑ₁ ∈ Blur.sec M.X.Lim (t + (w + η * D) : ℚ) := by simpa using mul_mem_sec m₀ m₁
  obtain ⟨Z, apart, one, two⟩ : ∃ Z, f ⫫ Z ∧ (∀ i, ‖ev (a i) * od Z - q i * od (σ₀ * ϑ₁)‖ ≤ ε) ∧ ∀ l, ‖f l * Z - mono M (D • u l) * (τ l * (σ * ϑ₂))‖ ≤ ε := by
    refine ⟨σ₀ * σ * (ϑ₂ * x), ((apart.symm.of₂ apart'.1.symm fun g x y => by rw [smul_mul', smul_mul', x, y, (s₂.mul X).fixed])).symm,
      fun i => le_trans (le_of_eq ?_) ((rank_mul_le_left _ (od (σ₀ * ϑ₁))).trans (near i)), fun l => le_trans (le_of_eq ?_) ((rank_mul_le_left _ (σ * ϑ₂)).trans (ratio l))⟩
    · rw [← eq, apart'.2.comm.eq]; simp only [map_mul, sub_mul, mul_assoc, s₀.odd_eq_self, (s₀.commute (od _)).symm.left_comm, (s₀.commute (ev _)).symm.left_comm]
    · rw [← (X.commute ϑ₂).eq]; simp only [sub_mul, mul_assoc, (X.commute σ).symm.left_comm, (X.commute σ₀).symm.left_comm, (X.commute (f l)).symm.left_comm]
  refine ⟨_, _, by positivity, by have := Rat.cast_lt (K := ℝ) |>.2 lη; push_cast at this ⊢; linarith,
    fun l => ⟨mτ' l, by linarith [big l, rank_sylvester (τ l) (σ * ϑ₂), isUnit_iff_rank.1 (uσ.mul s₂.1)]⟩, _, mN, u₀.mul s₁.1, (·.elim Z f),
    (locally_nearly Q mem le (a := Sum.elim a f) (Sum.rec fa ff) pε).mono fun δ h p => (h p).mono fun U h g mg c₀ θ₀ away swap₀ => ?_⟩
  replace h := h g mg
  obtain ⟨c, fix, same⟩ := apart.exists_glue (g := 1) (h := c₀) (by rw [one_smul]; exact pi_apart.2 fun l => (away.apply none).symm.apply (some l))
  rw [one_smul] at fix
  have off : c • Z ⫫ Z := same ▸ ((away.apply none).symm.apply none).symm
  obtain ⟨θ, swap⟩ := exists_swap_const c fun i : Option ι => shift M g (i.elim Z f)
  let θ' := Units.map (od.comp (consts M.X.Lim).subtype).toMonoidHom θ
  let conj : M.X.Lim →+* M.X.Lim := (MulSemiringAction.toRingHom _ M.X.Lim (ConjAct.toConjAct θ')).comp (shift M g).toRingHom
  have val (s) : conj s = od θ.1.1 * shift M g s * od θ⁻¹.1.1 := rfl
  have inv : θ.1.1 * θ⁻¹.1.1 = 1 := congrArg Subtype.val θ.mul_inv
  have odds (i : Option ι) : conj (od (i.elim Z f)) = od (shift M g (c • i.elim Z f)) := by rw [val, map_oddEmbedding, ← map_mul, ← map_mul, swap, mul_assoc, inv, mul_one, map_smul (shift M g)]
  have evens (s) : conj (ev s) = ev (shift M g s) := by rw [val, map_ev, ← (commute_evenEmbedding_oddEmbedding ..).eq, mul_assoc, ← map_mul, inv, map_one, mul_one]
  have comm {s s' : M.X.Lim} (h : s ⫫ s') : Commute ((𝕊).fst (od (shift M g s) : M.X.Lim)) ((𝕊).snd (od s' : M.X.Lim)) := by
    erw [map_oddEmbedding (𝕊).fst, map_oddEmbedding (𝕊).snd]
    exact ((h.of (y := (𝕊).fst (shift M g s)) fun c e => (map_smul (𝕊).fst c _).symm.trans (congrArg _ ((map_smul (shift M g) c s).symm.trans (congrArg _ e)))).symm.of
      (y := (𝕊).snd s') fun c e => (map_smul (𝕊).snd c _).symm.trans (congrArg _ e)).symm.comm.map od
  have close {θ : (consts M.X.Lim)ˣ} (swap : θ.1.1 * shift M g Z = shift M g (c₀ • Z) * θ.1.1) (i) :
      ‖ev (shift M g (a i)) * od (shift M g (c₀ • Z)) - od θ.1.1 * shift M g (q i * od (σ₀ * ϑ₁)) * od θ⁻¹.1.1‖ ≤ ε := by
    refine le_trans (le_of_eq (congrArg _ ?_)) ((rank_mul_le_mid (od θ.1.1) _ (od θ⁻¹.1.1)).trans (((shift M g).rank_map _).trans_le (one i)))
    rw [map_sub, mul_sub, sub_mul, map_mul _ (ev _), map_ev, map_oddEmbedding _ Z, ← (commute_evenEmbedding_oddEmbedding ..).left_comm, mul_assoc (ev _), ← map_mul od, ← map_mul od, swap, mul_assoc _ θ.1.1,
      show θ.1.1 * θ⁻¹.1.1 = 1 from congrArg Subtype.val θ.mul_inv, mul_one]
  suffices Moved Q mem g (σ₀ * ϑ₁) q (fun l => mono M (D • u l) * (τ l * (σ * ϑ₂))) U δ (6 * ε) fun i => conj (q i * od (σ₀ * ϑ₁)) by
    refine fun l => (this l).imp fun _ k i => ?_
    have far := (norm_sub_le ..).trans (add_le_add (close ((swap none).trans (by rw [← same, map_smul (shift M g)]; rfl)) i) (close ((swap₀ none).trans (by rw [map_smul (shift M g)]; rfl)) i))
    rw [sub_sub_sub_cancel_left, ← val, map_mul (shift M g) (q i), map_oddEmbedding, ← mul_assoc, mul_assoc _ (od _), ← map_mul od] at far
    replace far := (rank_mul_le_left _ ((𝕊).snd (od (mono M (D • u l) * (τ l * (σ * ϑ₂))) : M.X.Lim))).trans (((𝕊).fst.rank_map _).trans_le far)
    erw [map_sub (𝕊).fst, sub_mul] at far
    have := (Pair.Nearly.of_norm far).add (k i)
    rw [sub_add_sub_cancel] at this; exact this.mono le_rfl (by linarith)
  refine fun l => ⟨θ, fun i => ?_⟩
  have ef := (odds (some l)).trans (congrArg (fun s => od (shift M g s)) (congrFun fix l))
  have := nearly_cross (S := 𝕊) (U := U) (δ := δ) ((𝕊).fst.toRingHom.comp conj) (𝕊).snd.toRingHom (fun _ => Pair.fst_mem _) Pair.snd_mem (f := (od (f l) : M.X.Lim))
    (s := (od (mono M (D • u l) * (τ l * (σ * ϑ₂))) : M.X.Lim)) (one i) (le_trans (le_of_eq (by rw [← norm_ringHom od (f l * Z - _), map_sub, map_mul od (f l)]; rfl)) (two l))
    (by convert (h (.inl i)).move even using 1; exact (congrArg₂ _ ((congrArg _ (evens _)).trans (map_ev (𝕊).fst _)) (map_ev (𝕊).snd _)).trans (map_sub ev ..).symm)
    (by convert (h (.inr l)).move odd using 1; exact (congrArg₂ _ ((congrArg _ ef).trans (map_oddEmbedding (𝕊).fst _)) (map_oddEmbedding (𝕊).snd _)).trans (map_sub od ..).symm)
    (by have := comm ((apart.apply l).smul c).symm; rwa [show c • f l = f l from congrFun fix l, ← show conj (od Z) = od (shift M g (c • Z)) from odds none] at this)
    (by have := (comm (apart.apply l)).symm; rwa [← ef] at this) (by have := (comm off).symm; rwa [← show conj (od Z) = od (shift M g (c • Z)) from odds none] at this)
  refine Eq.mp (congrArg ((𝕊).Nearly U δ (6 * ε)) (congrArg₂ _ rfl ?_)) this
  refine .trans ?_ ((mul_assoc ..).trans (congrArg _ (map_mul od ..).symm))
  exact congrArg₂ _ ((map_mul (𝕊).snd ..).trans (congrArg _ (map_oddEmbedding (𝕊).snd _)))
    ((congrArg (𝕊).fst ((val _).trans (by simp only [map_oddEmbedding, ← map_mul]; rfl))).trans (map_oddEmbedding (𝕊).fst _))

end FormsAsCovers.Blur.ModuleRanks.Layer
