import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.LatticeLengths
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.LimitClassTower
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Automorphisms
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Volume.IntersectionNumbers
import Gln.GaussianModel.AllRanks.Variety.FreePolytopes

noncomputable section
namespace FormsAsCovers.Blur.True.Bases
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety Periods
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
open Grand.Volume (vol)
open Toric (points lin seg)
open Chow (of)

variable {K F E ι : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] {d : ℕ} {Y : Numbers E d} (B : Bases K F Y late) {D D' Q : Val E → ℝ}

local notation "R" => UltraPower F late

def Γ (D : Val E → ℝ) : Submodule (Values K)ᵐᵒᵖ (Ambient K F iteratedPairUltrafilter (B.κ ·.2)) := Ambient.of K _ _ fun q => od '' B.pad D q.2

abbrev act (s : R) : Ambient K F iteratedPairUltrafilter (B.κ ·.2) →ₗ[(Values K)ᵐᵒᵖ] Ambient K F iteratedPairUltrafilter (B.κ ·.2) := DistribSMul.toLinearMap _ _ s

def unit : AddChar E R := (UltraPower.diag late).toRingHom.toMonoidHom.compAddChar B.x

theorem unit_eq (φ) : B.unit φ = .mk late fun _ => B.x φ := rfl

theorem map_mk (s : ℕ → F) (D) : (B.Γ D).map (B.act (.mk late s)) = Ambient.of K _ _ fun q => tens {s q.1} (B.pad D q.2) := by
  have k (z) : UltraPower.mk late s • Ambient.mk K iteratedPairUltrafilter (B.κ ·.2) z = Ambient.mk K _ _ fun q => ev (ev (s q.1)) * z q :=
    show UltraPower.reindex _ tendsto_fst_pairFilter (ev (UltraPower.mk late s)) • Ambient.mk K iteratedPairUltrafilter (B.κ ·.2) z = _ by rw [ev_mk, UltraPower.reindex_mk, Ambient.mk_smul]
  have e (s : F) (A) : span Kᵐᵒᵖ (ev '' tens {s} A) = (span Kᵐᵒᵖ (ev '' (od '' A))).map (lmul K (ev (ev s))) := by simp [Submodule.map_span, tens_eq, image_image]
  simp only [Γ, Ambient.of, e]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨z, m, rfl⟩, rfl⟩; exact ⟨_, fun q => Submodule.mem_map_of_mem (m q), (k z).symm⟩
  · rintro _ ⟨w, m, rfl⟩; choose z m e using m; exact ⟨_, ⟨z, m, rfl⟩, (k z).trans (congrArg _ (funext e))⟩

theorem of_iUnion [Fintype ι] {κ} (A : ι → ℕ × ℕ → Set F) : ⨆ i, Ambient.of K iteratedPairUltrafilter κ (A i) = Ambient.of K _ _ fun q => ⋃ i, A i q := by
  classical
  have (S : Finset ι) : ⨆ i ∈ S, Ambient.of K iteratedPairUltrafilter κ (A i) = Ambient.of K _ _ fun q => ⋃ i ∈ S, A i q := by
    induction S using Finset.induction with
    | empty => simp only [Finset.notMem_empty, iSup_false, iSup_bot, iUnion_false, iUnion_empty, Ambient.of_empty]
    | insert j t _ i => rw [Finset.iSup_insert, i]; simp only [Finset.set_biUnion_insert, Ambient.of, image_union, Submodule.span_union, Ambient.lim_sup]
  simpa only [Finset.mem_univ, iSup_true, iUnion_true] using this .univ

theorem Γ_cover [Fintype ι] {P : ι → Val E → ℝ} (h : ∀ φ ∈ points D, ∃ i, φ ∈ points (P i)) : B.Γ D ≤ ⨆ i, B.Γ (P i) := by
  simp only [Γ, of_iUnion]
  refine Ambient.lim_mono fun q => Submodule.span_mono (image_mono ?_)
  rintro _ ⟨_, ⟨_, ⟨φ, m, rfl⟩, s, k, rfl⟩, rfl⟩
  exact mem_iUnion.2 ((h φ m.2).imp fun i l => ⟨_, ⟨_, ⟨φ, ⟨m.1, l⟩, rfl⟩, s, k, rfl⟩, rfl⟩)

theorem Γ_mono : Monotone B.Γ := fun _ D l => (B.Γ_cover (P := fun _ : Unit => D) fun _ m => ⟨(), le_trans m l⟩).trans_eq iSup_const

theorem map_unit (φ D) : (B.Γ D).map (B.act (B.unit φ)) = B.Γ (lin φ + D) := by
  have le (φ D) : (B.Γ D).map (B.act (B.unit φ)) ≤ B.Γ (lin φ + D) := (B.map_mk (fun _ => B.x φ) D).trans_le <| Ambient.of_le_of fun ε p =>
    (tendsto_snd_pairFilter.eventually (B.mem_grid φ)).mono fun q g => (excess_eq_zero (tens_subset.2 <| by
      rintro _ rfl s m
      exact subset_span ⟨_, B.mul_mem g m fun _ => le_rfl, by rw [map_mul, (B.scalar φ).odd_eq_self, (B.scalar φ).ev_eq]⟩)).trans_le p.le
  exact (le φ D).antisymm fun ξ m => ⟨B.unit (-φ) • ξ, by simpa using le (-φ) _ ⟨ξ, m, rfl⟩, by simp [← mul_smul, ← AddChar.map_add_eq_mul]⟩

theorem isStable_image_od_pad (p : IsPolytope D) : IsStable K iteratedPairUltrafilter (B.κ ·.2) (fun q => od '' B.pad D q.2) (vol Y D) :=
  isStable_odd_image (fun Λ z => (B.stable p Λ z).comp tendsto_snd_pairFilter) fun _ => B.finite_pad ..

theorem Rk_Γ (p : IsPolytope D) : Rk (B.Γ D) ⊥ = .ofReal (vol Y D) := (B.isStable_image_od_pad p).Rk_of (fun _ => B.κ_pos _) fun _ => (B.finite_pad ..).image _

theorem saturated (D) : Saturated (B.Γ D) := Ambient.saturated_lim _

theorem Γ_sup (φ) (p : IsPolytope D) : B.Γ (D + seg φ + seg (-φ)) ≤ B.Γ (D + seg φ) ⊔ B.Γ (D + seg (-φ)) :=
  (B.Γ_cover (P := fun b => bif b then D + seg φ else D + seg (-φ)) fun ψ m =>
    (le_half (φ := φ) p fun G => (m G).trans (by simp [seg, add_assoc])).elim (fun h => ⟨true, h⟩) fun h => ⟨false, fun G => by simpa [seg] using h G⟩).trans_eq iSup_bool_eq

variable [NeZero d]

theorem vol_nonneg' (p : IsPolytope D) : 0 ≤ vol Y D :=
  div_nonneg (by simpa using Y.prod_nonneg (s := .univ) (F := fun _ : Fin d => D) Finset.univ_nonempty fun _ _ => p) (by positivity)

theorem Γ_inf (φ) (p : IsPolytope D) : B.Γ (D + seg φ) ⊓ B.Γ (D + seg (-φ)) ≤ B.Γ D := by
  have le (φ) := B.Γ_mono (le_add_of_nonneg_right (a := D) (Toric.seg_nonneg φ))
  have q : IsPolytope (D + seg φ + seg (-φ)) := by fun_prop
  refine ((B.saturated D).eq_of_le (le_inf (le _) (le _)) bot_le ?_ (B.Rk_Γ p ▸ ENNReal.ofReal_ne_top)).ge
  rw [← ENNReal.add_le_add_iff_left (a := Rk (B.Γ (D + seg φ + seg (-φ))) ⊥) (B.Rk_Γ q ▸ ENNReal.ofReal_ne_top)]
  refine (add_le_add (Rk.mono_left (B.Γ_sup φ p)) le_rfl).trans ?_
  rw [Rk.sup_add_inf bot_le, B.Rk_Γ p, B.Rk_Γ q, B.Rk_Γ (by fun_prop), B.Rk_Γ (by fun_prop), ← ENNReal.ofReal_add (vol_nonneg' (by fun_prop)) (vol_nonneg' (by fun_prop))]
  refine le_of_eq_of_le (congrArg _ ?_) ENNReal.ofReal_add_le
  have := congrArg (Y.num · / d.factorial) (add_pow_add (d := d) (x := of D) (Chow.of_mul_of_eq_zero (D := seg φ) (D' := seg (-φ)) fun G => by simpa [seg] using le_total ..))
  have e (φ) := Chow.of_add p.toric (Toric.isToric_seg φ)
  simp only [vol, Chow.of_add (p.toric.add (Toric.isToric_seg φ)) (Toric.isToric_seg _), e]
  simpa only [map_add, add_div, add_assoc] using this

theorem tendsto_Rk (p : IsPolytope D) (q : IsPolytope Q) (z : 0 ≤ Q) : Tendsto (fun k : ℕ => Rk (B.Γ (D + ((2⁻¹ ^ k : ℚ) : ℝ) • Q)) (B.Γ D)) atTop (𝓝 0) := by
  have e (k : ℕ) : Rk (B.Γ (D + ((2⁻¹ ^ k : ℚ) : ℝ) • Q)) (B.Γ D) = .ofReal (vol Y (D + ((2⁻¹ ^ k : ℚ) : ℝ) • Q) - vol Y D) := by
    rw [ENNReal.ofReal_sub _ (vol_nonneg' p)]
    refine ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ?_
    rw [← B.Rk_Γ p, ← B.Rk_Γ (p.add (q.ratCast_smul (by positivity)))]
    exact Rk.add_of_le (B.Γ_mono (le_add_of_nonneg_right (smul_nonneg (by positivity) z))) bot_le
  have c : Continuous fun t : ℝ => Y.num ((of D + t • of Q) ^ d) := by
    simp only [add_pow, smul_pow, mul_smul_comm, smul_mul_assoc, map_sum, LinearMap.map_smul]; fun_prop
  simp only [e, vol, Chow.of_add p.toric (q.toric.ratCast_smul _), Chow.of_ratCast_smul q.toric]
  simpa using ENNReal.tendsto_ofReal ((((c.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num))).div_const
    d.factorial).sub_const (Y.num (of D ^ d) / d.factorial))

def total {m : ℕ} (dim : d = m + 2) {S} (sees : Volume.Sees Y S) : Total R S m where
  Λ := (Values K)ᵐᵒᵖ
  G := Rk
  Amb := Ambient K F iteratedPairUltrafilter (B.κ ·.2)
  x := B.unit
  commute φ := (isScalar_mk (.of_forall fun _ => B.scalar φ)).commute
  Γ := B.Γ
  closed := B.saturated
  closed_bot := Ambient.saturated_bot
  mono {D D'} p q l := (B.Γ_mono (le_sup_left (b := D'))).trans_eq <| .symm <| (B.saturated D').eq_of_le (B.Γ_mono le_sup_right) bot_le (by
    obtain ⟨x, e⟩ := sub_dvd_pow_sub_pow (of (D ⊔ D')) (of D') d
    have := congrArg Y.num e
    rw [sub_mul, map_sub, map_sub, sees.congr (p.sup q).toric q.toric (fun G m => sup_eq_right.2 (l G m)), sub_self, sub_eq_zero] at this
    rw [B.Rk_Γ (p.sup q), B.Rk_Γ q, vol, vol, this]) (B.Rk_Γ q ▸ ENNReal.ofReal_ne_top)
  unit_mem φ D ξ _ m := (B.map_unit φ D).le ⟨ξ, m, rfl⟩
  numbers := dim ▸ Y
  vol p := by subst dim; exact B.Rk_Γ p
  inf φ _ := B.Γ_inf φ
  sup φ _ := B.Γ_sup φ
  generate {ι _ _} z {a T D} p pos sum := Rk.eq_zero <| B.Γ_cover fun _ m => by
    classical
    have pT := (Finset.sum_nonneg fun i _ => pos i).trans sum
    obtain ⟨φ, mφ, ψ, k, rfl⟩ := (Toric.points_add p ((isPolytope_hull z).ratCast_smul pT)).le m
    obtain ⟨c, nn, rfl, one⟩ := Toric.exists_mean (s := .univ) (a := (T • z ·)) (ψ := ψ) fun G =>
      (exists_hull z G).imp fun i e => ⟨Finset.mem_univ _, (k G).trans (by simp [Val.map_rat, e])⟩
    obtain ⟨i, -, l⟩ := Finset.exists_le_of_sum_le (f := a) (g := (c · * T)) Finset.univ_nonempty (by rwa [← Finset.sum_mul, one, one_mul])
    refine ⟨i, fun G => ?_⟩
    have one : ∑ j, (c j : ℝ) = 1 := mod_cast one
    have := Finset.single_le_sum (f := fun j => (c j * T : ℝ) * (hull z G - G (z j)))
      (fun j _ => mul_nonneg (mod_cast mul_nonneg (nn j) pT) (sub_nonneg.2 (le_hull z j G))) (Finset.mem_univ i)
    have l := mul_le_mul_of_nonneg_right (show (a i : ℝ) ≤ c i * T from mod_cast l) (sub_nonneg.2 (le_hull z i G))
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, one] at this
    simp only [Toric.lin_apply, G.map_add, map_sum G, Val.map_rat, ← mul_assoc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sub]
    linarith [show G φ ≤ D G from mφ G]

variable [Serves K F] {𝔾 : Type} [Group 𝔾] [DistribMulAction 𝔾 E]

omit [Module ℚ E] in
theorem smul_mem_points (g : 𝔾) {φ : E} : g • φ ∈ points (push g D) ↔ φ ∈ points D :=
  ⟨fun m G => le_of_eq_of_le (by simp) ((m (G.comp (DistribSMul.toAddMonoidHom E g⁻¹))).trans_eq (congrArg D (by ext; simp))),
    fun m G => m (G.comp (DistribSMul.toAddMonoidHom E g))⟩

theorem exists_net (p : IsPolytope D) {φ} (m : φ ∈ points D) (l : lin (-φ) + D ≤ Q) (k : ℕ) :
    ∃ C : Finset E, (∀ ψ ∈ C, ψ ∈ points D) ∧ ∀ χ ∈ points D, ∃ ψ : C, χ ∈ points (lin ψ.1 + ((2⁻¹ ^ k : ℚ) : ℝ) • Q) := by
  have z : 0 ≤ ((2⁻¹ ^ k : ℚ) : ℝ) • (lin (-φ) + D) := smul_nonneg (by positivity) fun G => by simpa using m G
  obtain ⟨C, f, e⟩ := exists_tiles (((Toric.isPolytope_lin _).add p).ratCast_smul (by positivity)) z k
  rw [smul_smul, show ((2 ^ k : ℚ) : ℝ) * (2⁻¹ ^ k : ℚ) = 1 by simp, one_smul] at e
  refine ⟨(f.image (φ + ·)).toFinset, ?_, fun χ m => ?_⟩
  · simp only [Finite.mem_toFinset, forall_mem_image]
    exact fun ψ i G => by simpa using e.le (add_mem_add i (show 0 ∈ points _ from (map_zero Toric.lin).trans_le z)) G
  obtain ⟨ψ, i, ω, j, e⟩ := e.ge (show -φ + χ ∈ _ from Toric.add_mem_points (Toric.mem_points.2 le_rfl) m)
  obtain rfl : φ + ψ + ω = χ := by rw [add_assoc, show ψ + ω = _ from e]; abel
  exact ⟨⟨φ + ψ, by simpa⟩, Toric.add_mem_points (Toric.mem_points.2 le_rfl) (le_trans j (smul_le_smul_of_nonneg_left l (by positivity)))⟩

def polar (q : IsPolytope Q) (z : 0 ≤ Q) (big : 0 < vol Y Q) : Polar Unit d Y :=
  ⟨fun _ _ => Q, fun _ _ => q, fun _ _ => z, monotone_const, _, big, fun {t} _ => by 
    simp [vol, Chow.of_ratCast_smul q.toric, smul_pow, monomial, field]⟩

theorem of_after {p : ℕ → Prop} (h : ∀ᶠ q : ℕ × ℕ in Polar.after late, p q.2) : ∀ᶠ j in late, p j := (Polar.tendsto_after.frequently h.frequently).eventually

variable (narrow : Tendsto B.base late B.narrow)

theorem scalar_one (t : Unit → ℚ) : IsScalar ((1 : AddChar (Unit → ℚ) F) t) := ⟨isUnit_one, smul_one⟩

def tower (q : IsPolytope Q) (z : 0 ≤ Q) (big : 0 < vol Y Q) : Tower K F late Unit d :=
  let X := (polar q z big).tower narrow scalar_one
  ⟨fun t j => X.pad t (0, j), fun _ _ => X.finite .., fun z _ => X.empty z _, B.κ, B.κ_pos, X.v, big, fun p Λ z _ m => of_after (X.stable p Λ z m),
    fun p q e => of_after ((X.mul p q e).mono fun _ h => of_after h), X.scalars, X.scalar, fun p m => of_after (X.smul p m),
    fun p q z l => (X.generate p q z l).imp fun _ h => ⟨h.1, h.2.1, fun c l => of_after (h.2.2 c l)⟩⟩

theorem tower_image (q : IsPolytope Q) (z big) {t : ℚ} (p : 0 < t) (σ : R) (φ : ι → E) :
    (B.tower narrow q z big).image (fun i => σ * B.unit (φ i)) (fun _ => real fun _ => t) = (⨆ i, B.Γ (lin (φ i) + (t : ℝ) • Q)).map (B.act σ) := by
  have : (B.tower narrow q z big).Γ (real fun _ => t) = B.Γ ((t : ℝ) • Q) := congrArg (Ambient.of K iteratedPairUltrafilter (B.κ ·.2)) <| funext fun j => by
    rw [approx_rat]; simp [tower, Polar.tower, Polar.pad, Pos, p, Polar.body, polar]
  rw [Submodule.map_iSup]
  exact iSup_congr fun i => by rw [Tower.im_mul, Tower.im, this, ← map_unit]; rfl

include narrow

theorem Rk_net_le {γ : F →ₒ F} (auto : IsAuto K γ) {g : 𝔾} (hx : ∀ φ, γ (B.x φ) = B.x (g • φ)) (keeps : Tendsto (γ '' B.base ·) late B.narrow) (q : IsPolytope Q)
    (z : 0 ≤ Q) (big : 0 < vol Y Q) (same : vol Y (push g Q) = vol Y Q) {t : ℚ} (p : 0 < t) (σ : R) (C C' : Finset E) :
    Rk ((⨆ φ : C, B.Γ (push g (lin φ.1 + (t : ℝ) • Q))).map (B.act (UltraPower.map late γ σ))) (⨆ φ : C', B.Γ (push g (lin φ.1 + (t : ℝ) • Q))) ≤
      Rk ((⨆ φ : C, B.Γ (lin φ.1 + (t : ℝ) • Q)).map (B.act σ)) (⨆ φ : C', B.Γ (lin φ.1 + (t : ℝ) • Q)) := by
  have q' := isPolytope_push q g
  have z' : 0 ≤ push g Q := fun G => z (G.comp _)
  have big' := big.trans_eq same.symm
  have eq (a) : γ '' (polar q z big).scalars B 1 ((1 : ℚ) • a) = (polar q' z' big').scalars B 1 a := by
    simp only [one_smul, Polar.scalars, AddChar.one_apply, one_mul, image_comm hx]
    refine congrArg _ (Set.ext ((MulAction.surjective g).forall.2 fun φ => ?_))
    rw [(MulAction.injective g).mem_set_image]
    simp only [Polar.body, polar, Finset.univ_unique, Finset.sum_singleton]
    exact and_congr_right' (exists_congr fun _ => (smul_mem_points g).symm)
  have above : (B.tower narrow q' z' big').Above ((B.tower narrow q z big).map auto one_pos) :=
    ⟨fun {a} p t ε pt e => (keeps.eventually ((polar q' z' big').eventually_terms narrow scalar_one p pt e)).mono fun n k => of_after <| by
      obtain ⟨C, s, f, e⟩ := (polar q z big).exists_pad B 1 ((pos_smul one_pos).2 p) (0, n)
      have := k _ ((image_mono s).trans (eq a).le) (f.image γ)
      rwa [← image_mul, ← e] at this, fun _ => (eq _).ge⟩
  have := Tower.Rk_termwise (γ := fun _ => γ) (h := fun _ => auto) (fun _ => above) (fun φ : C => σ * B.unit φ) (fun φ : C' => 1 * B.unit φ)
    (fun _ => real fun _ => t) fun _ => real fun _ => t
  have e (φ) : UltraPower.map late γ (B.unit φ) = B.unit (g • φ) := (UltraPower.map_diag ..).trans (congrArg _ (hx φ))
  have v : (B.tower narrow q' z' big').v / (B.tower narrow q z big).v = 1 := (div_eq_one_iff_eq big.ne').2 same
  have one (Z) : Submodule.map (B.act 1) Z = Z := by ext; simp
  simp only [termwise_const, map_mul, map_one, e, one_smul, B.tower_image narrow _ _ _ p, Rat.cast_one, one_pow, mul_one, v, ENNReal.ofReal_one] at this
  rwa [one, one, one_mul] at this

theorem Rk_push_le {γ : F →ₒ F} (auto : IsAuto K γ) {g : 𝔾} (hx : ∀ φ, γ (B.x φ) = B.x (g • φ)) (keeps : Tendsto (γ '' B.base ·) late B.narrow)
    (big : ∃ Q, IsPolytope Q ∧ 0 < vol Y Q) (same : ∀ Q, IsPolytope Q → vol Y (push g Q) = vol Y Q) (σ : R) (p : IsPolytope D) (p' : IsPolytope D') :
    Rk ((B.Γ (push g D)).map (B.act (UltraPower.map late γ σ))) (B.Γ (push g D')) ≤ Rk ((B.Γ D).map (B.act σ)) (B.Γ D') := by
  obtain ⟨⟨φ, m⟩, φ', m'⟩ := And.intro p.nonempty p'.nonempty
  obtain ⟨Q, q, z, big, l, l'⟩ : ∃ Q, IsPolytope Q ∧ 0 ≤ Q ∧ 0 < vol Y Q ∧ lin (-φ) + D ≤ Q ∧ lin (-φ') + D' ≤ Q := by
    obtain ⟨Q, q, big⟩ := big
    have : IsPolytope ((Q ⊔ 0) ⊔ ((lin (-φ) + D) ⊔ (lin (-φ') + D'))) := by fun_prop
    exact ⟨_, this, le_sup_of_le_left le_sup_right, big.trans_le (Lower.vol_mono Y q this (le_sup_of_le_left le_sup_left)), le_sup_of_le_right le_sup_left, le_sup_of_le_right le_sup_right⟩
  have lim := ((B.tendsto_Rk p q z).add_const (Rk ((B.Γ D).map (B.act σ)) (B.Γ D'))).add (B.tendsto_Rk (isPolytope_push p' g) (isPolytope_push q g) fun G => z (G.comp _))
  rw [zero_add, add_zero] at lim
  refine ge_of_tendsto' lim fun k => ?_
  obtain ⟨⟨C, sub, net⟩, C', sub', net'⟩ := And.intro (exists_net p m l k) (exists_net p' m' l' k)
  refine (Rk.triangle _ _ _).trans (add_le_add ?_ le_rfl)
  refine le_trans (Rk.mono (Submodule.map_mono ?_) ?_) ((B.Rk_net_le narrow auto hx keeps q z big (same Q q) (t := 2⁻¹ ^ k) (by positivity) σ C C').trans ?_)
  · exact B.Γ_cover ((MulAction.surjective g).forall.2 (by simpa only [smul_mem_points] using net))
  · exact iSup_le fun ψ => B.Γ_mono fun G => add_le_add (sub' ψ ψ.2 _) le_rfl
  have one : ⨆ ψ : C, B.Γ (lin ψ.1 + ((2⁻¹ ^ k : ℚ) : ℝ) • Q) ≤ B.Γ (D + ((2⁻¹ ^ k : ℚ) : ℝ) • Q) := iSup_le fun ψ => B.Γ_mono (add_le_add (sub ψ ψ.2) le_rfl)
  have two := B.Γ_cover net'
  exact (Rk.mono (Submodule.map_mono one) two).trans ((Rk.triangle _ ((B.Γ D).map (B.act σ)) _).trans (add_le_add (Rk.map_le ..) le_rfl))

end FormsAsCovers.Blur.True.Bases
