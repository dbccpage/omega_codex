import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.BoxCovering
import Gln.GaussianModel.RankTwo.Square.FarImages.LiouvilleInequality
import Gln.GaussianModel.RankTwo.Square.FarImages.SectionsTaylorTests
import Gln.GaussianModel.RankTwo.Square.Kernels.TriangleRule

noncomputable section
namespace RankTwoForms.Arithmetic.Stepanov
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Integers GaussianFoundations.Graphs Square Lin.Sub Filter Topology MeasureTheory Real Finset

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {χ φ : Posn → ℝ} {ξ a h : ℝ} {σ : Posn} {U V Z : L.Sub Unit} {i : ℕ}

theorem strip_long (l : 1 < a) : strip (ξ, 0) a h σ = if ξ < σ.1 ∧ σ.1 < ξ + a then h else 0 := by simp [strip, boxAt_eq l, Set.indicator]

theorem rankModulo_le_sum_strips (F : Q.Factor) (c : Profile χ) (q : Profile φ) (p : 0 ≤ h) (l : U ≤ F.K χ) (T : Finset Posn)
    (cover : ∀ σ, φ σ ≠ 0 → ∃ ξ ∈ T, φ σ ≤ strip ξ a h σ) : exc U (F.K (χ + φ)) ≤ ∑ ξ ∈ T, exc U (F.K (χ + strip ξ a h)) := by
  obtain ⟨ψ, r, big, e⟩ : ∃ ψ, Profile ψ ∧ (∀ ξ ∈ T, strip ξ a h ≤ ψ) ∧ exc U (F.K (χ + ψ)) ≤ ∑ ξ ∈ T, exc U (F.K (χ + strip ξ a h)) := by
    clear cover
    induction T using Finset.cons_induction with
    | empty => exact ⟨0, by simp [excess_eq_zero₂.2 l]⟩
    | cons ξ T n ih =>
      obtain ⟨ψ, r, big, e⟩ := ih
      refine ⟨strip ξ a h ⊔ ψ, by profile, (forall_mem_cons ..).2 ⟨le_sup_left, fun _ m => le_sup_of_le_right (big _ m)⟩, ?_⟩
      grw [sum_cons, ← e, add_sup, F.K_sup (by profile) (by profile), excess_inf_le₂]
  refine (excess_mono₃ le_rfl (F.K_anti (c.add q) (c.add r) (add_le_add le_rfl fun σ => ?_))).trans e
  by_cases z : φ σ = 0
  exacts [z.trans_le (r.1 σ), let ⟨ξ, m, l⟩ := cover σ z; l.trans (big ξ m σ)]

theorem rk_inf_T (F : Q.Factor) (c : Profile χ) (m : mass χ = a) (w : a ≤ F.width) (l : F.K χ ≤ U) : rk (U ⊓ F.T a) = rk U - rk (F.K χ) := by
  have := rk_sup_add_inf (F.K χ) (F.T a ⊓ U)
  rw [← sup_inf_assoc_of_le _ l, sup_comm, F.T_sup_K c m.le, ← inf_assoc, F.K_inf_T_eq_bot c m.ge w, inf_comm (F.T a)] at this
  simp at this; linarith

variable (Q) in
structure LayerParameters₂ where
  F : Q.Factor
  n : ℕ
  (ℓ τ : ℝ)
  n_pos : 0 < n
  ℓ_pos : 0 < ℓ
  small : sideOf ℓ ≤ 1 / 2
  thick : 1 ≤ τ
  wide : 4 * (n * τ) ≤ F.width

namespace LayerParameters₂
variable (s : LayerParameters₂ Q)

def len : ℝ := 2 + sideOf s.ℓ
def layerStrip (ξ : ℝ) (i : ℕ) : Posn → ℝ := strip (ξ, 0) s.len (i * s.τ)
def μ : ℝ := s.len * (s.n * s.τ)
abbrev probe (σ : Posn) : Posn → ℝ := strip σ s.ℓ s.ℓ

def chain (U : L.Sub Unit) (i : ℕ) : L.Sub Unit := (U ⊔ s.F.K (s.layerStrip 0 s.n)) ⊓ (s.F.K (s.layerStrip 2 i) ⊓ s.F.T s.μ)

def mean (σ : Posn) (U Z : L.Sub Unit) : ℝ := (∑ i ∈ range s.n, s.F.jets (s.probe σ) (s.chain U i) Z) / s.n

theorem τ_pos : 0 < s.τ := one_pos.trans_le s.thick

theorem ℓ_le : s.ℓ ≤ 1 / 2 := (le_sideOf _).trans s.small
theorem long : 2 ≤ s.len := le_add_of_nonneg_right (sideOf_nonneg _)
theorem short : s.len ≤ 5 / 2 := by unfold len; linarith [s.small]

theorem layerStrip_apply : s.layerStrip ξ i σ = if ξ < σ.1 ∧ σ.1 < ξ + s.len then i * s.τ else 0 := strip_long (by linarith [s.long])

theorem profile_layerStrip (ξ i) : Profile (s.layerStrip ξ i) := profile_strip (by have := s.τ_pos; positivity)
theorem profile_testElement (σ) : Profile (s.probe σ) := profile_strip s.ℓ_pos.le
@[simp] theorem mass_testElement : mass (s.probe σ) = s.ℓ * s.ℓ := mass_strip s.ℓ_pos.le
@[simp] theorem mass_layerStrip : mass (s.layerStrip ξ s.n) = s.μ := mass_strip (by linarith [s.long])
theorem τ_le : s.τ ≤ s.n * s.τ := le_mul_of_one_le_left s.τ_pos.le (mod_cast s.n_pos)
theorem τ_le_μ : s.τ ≤ s.μ := by unfold μ; nlinarith [s.long, s.τ_le, s.thick, s.ℓ_pos]
theorem μ_le : s.μ ≤ 3 * (s.n * s.τ) := by unfold μ; nlinarith [s.short, s.τ_le, s.thick]
theorem μ_le_width : s.μ ≤ s.F.width := by linarith [s.μ_le, s.wide, s.τ_le, s.thick]
theorem ell_mul_self_le_mu : s.ℓ * s.ℓ ≤ s.μ := by nlinarith [s.τ_le_μ, s.thick, s.ℓ_le, s.ℓ_pos]

@[simp] theorem bdl_K_band (ξ i) : Bdl (s.F.K (s.layerStrip ξ i)) := s.F.bundle_K (Q.tame_strip (by have := s.τ_pos; positivity))
@[simp] theorem bdl_K_testElement (σ) : Bdl (s.F.K (s.probe σ)) := s.F.bundle_K (Q.tame_strip s.ℓ_pos.le)

theorem chain_mem {C : Class L} (u : C U) (t : ∀ w, C (s.F.T w)) (k : ∀ ξ i, C (s.F.K (s.layerStrip ξ i))) (i) : C (s.chain U i) :=
  C.inf (C.sup u (k ..)) (C.inf (k ..) (t _))

theorem bdl_chain_of_bdl (u : Bdl U) (i) : Bdl (s.chain U i) := s.chain_mem u s.F.bundle_T s.bdl_K_band i

theorem chain_succ (U i) : s.chain U (i + 1) ≤ s.chain U i :=
  inf_le_inf_left _ (inf_le_inf_right _ (s.F.K_anti (s.profile_layerStrip ..) (s.profile_layerStrip ..) (strip_mono (by have := s.τ_pos; gcongr; simp))))

@[simp] theorem chain_last : s.chain U s.n = ⊥ := by rw [chain, s.F.K_inf_T_eq_bot (s.profile_layerStrip ..) (by simp) s.μ_le_width, inf_bot_eq]

def share : ℝ := s.ℓ * s.ℓ / s.F.width

theorem share_pos : 0 < s.share := div_pos (mul_pos s.ℓ_pos s.ℓ_pos) s.F.width_pos

theorem share_mul_jets (σ) (X Z : L.Sub Unit) : s.share * s.F.jets (s.probe σ) X Z = exc X (Z ⊔ s.F.K (s.probe σ)) := by
  have := s.ℓ_pos; have := s.F.width_pos
  rw [share, Factor.jets, mass_testElement, pow_unit]; field_simp

theorem chain_le (U i) : s.chain U i ≤ s.F.T s.μ := inf_le_right.trans inf_le_right

variable (Q) in
theorem exists_height_band_le_mul_width : ∃ C ≥ 1, ∀ (s : LayerParameters₂ Q), ∀ ξ ≤ 2, ∀ i ≤ s.n, ht (s.F.K (s.layerStrip ξ i)) ≤ C * s.F.width := by
  have f : Q.Tame (strip 0 2 1) := Q.tame_strip zero_le_one
  have c := f.E_nonneg
  refine ⟨2 * (2 * exp 5 + exp 3 * Q.E (strip 0 2 1)), by nlinarith [add_one_le_exp 5, exp_pos 3], fun s ξ x i l => ?_⟩
  have := s.τ_pos; have w := s.F.width_pos
  have p : 0 ≤ i * s.τ := by positivity
  have q : i * s.τ ≤ s.F.width := by grw [l]; linarith [s.wide]
  have b ξ : Bdl (s.F.K (strip ξ 2 (i * s.τ))) := s.F.bundle_K (Q.tame_strip p)
  have one {ξ : Posn} (x : ξ.1 ≤ 3) : ht (s.F.K (strip ξ 2 (i * s.τ))) ≤ (2 * exp 5 + exp 3 * Q.E (strip 0 2 1)) * s.F.width := by
    have e := (f.smul p).E_shift ξ
    rw [f.E_smul p, smul_strip, shift_strip, zero_add, mul_one] at e
    grw [s.F.ht_K_le (Q.tame_strip p), e, comass_strip_le zero_le_two p, sideOf_of_one_le one_le_two, q, x]; norm_num; field_simp; rfl
  have e : s.layerStrip ξ i = strip (ξ, 0) 2 (i * s.τ) ⊔ strip (ξ + sideOf s.ℓ, 0) 2 (i * s.τ) := funext fun σ => by
    have := s.small; have := sideOf_nonneg s.ℓ
    simp only [layerStrip_apply, Pi.sup_apply, strip_long one_lt_two, len]; grind
  grw [e, s.F.K_sup (by profile) (by profile), ht_inf_le (b _) (b _), one, one] <;> linarith [s.small]

theorem ht_chain_le (u : Bdl U) (i) : ht (s.chain U i) ≤ ht U + ht (s.F.K (s.layerStrip 0 s.n)) + ht (s.F.K (s.layerStrip 2 i)) := by
  grw [chain, ht_inf_le (Bdl.sup u (by simp)) (Bdl.inf (by simp) (by simp)), ht_sup_le u (by simp), ht_inf_le (by simp) (by simp)]; simp

theorem jets_le_layers (U : L.Sub Unit) {T : Finset Posn} (cover : ∀ σ : Posn, 2 < σ.1 ∧ σ.1 < 2 + s.len → ∃ ξ ∈ T, σ ∈ boxAt ξ s.ℓ) :
    s.len / s.ℓ * (s.n * s.F.jets (s.layerStrip 0 s.n) U ⊥) ≤ ∑ ξ ∈ T, ∑ i ∈ range s.n, s.F.jetsOver (s.layerStrip 2 i) (strip ξ s.ℓ s.τ) (s.chain U i) ⊥ := by
  have t := s.τ_pos; have l := s.ℓ_pos; have := s.F.width_pos
  have first : rk (s.chain U 0) = exc U (s.F.K (s.layerStrip 0 s.n)) := by
    simpa [chain, show s.layerStrip 2 0 = 0 by simp [layerStrip], exc] using rk_inf_T s.F (s.profile_layerStrip 0 _) s.mass_layerStrip s.μ_le_width (le_sup_right (a := U))
  have step i : rk (s.chain U i) - rk (s.chain U (i + 1)) = exc (s.chain U i) (s.F.K (s.layerStrip 2 i + strip (2, 0) s.len s.τ)) := by
    have := s.chain_succ U i
    rw [excess_eq_rank_sub_rank_inf₂, show s.layerStrip 2 i + _ = s.layerStrip 2 (i + 1) by simp [layerStrip, add_mul, strip_add]]
    congr 2; unfold chain at *; order
  have sum := sum_range_sub' (fun i => rk (s.chain U i)) s.n
  rw [s.chain_last, rk_bot, sub_zero, first] at sum
  calc _ = s.F.width * exc U (s.F.K (s.layerStrip 0 s.n)) / (s.ℓ * s.τ) := by
        have := s.n_pos; have := s.long
        simp only [Factor.jets, mass_layerStrip, μ, bot_sup_eq, pow_unit]; field_simp
    _ ≤ _ := by
      rw [sum_comm, ← sum]; simp only [Factor.jetsOver, mass_strip l.le, ← sum_div, ← mul_sum, step, bot_sup_eq, pow_unit]
      gcongr with i
      refine rankModulo_le_sum_strips s.F (s.profile_layerStrip ..) (by profile) t.le (inf_le_right.trans inf_le_left) T fun σ n => ?_
      refine (cover σ (sideOf_of_one_le (one_le_two.trans s.long) ▸ mem_of_strip n)).imp fun ξ h => ⟨h.1, ?_⟩
      exact (strip_le t.le _).trans (strip_of_mem h.2).ge

theorem jets_le_of_mean [Q.Crossings] {g : ℝ} (h : ∀ᶠ σ in Posn.atTop, s.mean σ U ⊥ ≤ g) : s.F.jets (s.layerStrip 0 s.n) U ⊥ ≤ g + slack s.ℓ := by
  have t := s.τ_pos; have l := s.ℓ_pos; have a := sideOf_pos l; have := s.F.width_pos; have long := s.long
  have n : (0 : ℝ) < s.n := mod_cast s.n_pos
  suffices key : ∀ ξ, ∑ i ∈ range s.n, s.F.jetsOver (s.layerStrip 2 i) (strip ξ s.ℓ s.τ) (s.chain U i) ⊥ ≤ s.n * (g + 4 * sideOf s.ℓ) by
    obtain ⟨T, few, cover⟩ := exists_cover l (by linarith [s.small])
    have := (s.jets_le_layers U cover).trans (sum_le_sum fun j _ => key _)
    have j₀ := s.F.jets_nonneg (s.profile_layerStrip 0 s.n) U ⊥
    have j₁ : s.F.jets (s.layerStrip 0 s.n) U ⊥ ≤ 1 := by simpa using s.F.jets_le_card (s.profile_layerStrip 0 s.n) U ⊥
    have g₀ : 0 ≤ g + 4 * sideOf s.ℓ := let ⟨_, m⟩ := ((Posn.tendsto_mk_atTop 0).eventually h).exists
      add_nonneg (m.trans' (div_nonneg (sum_nonneg fun _ _ => s.F.jets_nonneg (s.profile_testElement _) ..) n.le)) (by positivity)
    have : s.F.jets (s.layerStrip 0 s.n) U ⊥ ≤ overlap s.ℓ * (g + 4 * sideOf s.ℓ) := by
      rw [sum_const, nsmul_eq_mul] at this; field_simp at this
      linarith [mul_le_mul_of_nonneg_right few g₀, mul_le_mul_of_nonneg_right long j₀]
    unfold slack
    rcases le_total 1 (g + 4 * sideOf s.ℓ) with c | c <;> nlinarith only [this, c, j₁, one_le_overlap s.ℓ]
  intro ξ
  have lim : Tendsto (fun x => ∑ i ∈ range s.n,
      s.F.layerLoss x (s.ℓ * exp ξ.1 / 2) (s.layerStrip 2 i) (strip ξ s.ℓ s.τ) ⌈s.τ / (sideOf s.ℓ * s.ℓ)⌉₊ (s.chain U i)) Q.huge (𝓝 _) :=
    tendsto_finsetSum _ fun i _ => s.F.tendsto_layerLoss le_top trivial (by positivity)
  rw [sum_const_zero] at lim
  refine sub_nonpos.1 (ge_of_tendsto lim ?_)
  have far : Tendsto (fun x : PrimePlace L => ξ + x.1.frob) Q.huge Posn.atTop :=
    Posn.tendsto_atTop.2 (tendsto_atTop_add_const_left _ ξ.1 (Q.tendsto_log_large.mono_left Q.hugeFor_le_large))
  filter_upwards [Q.eventually_unit, far.eventually (h.and (Posn.eventually_ge_atTop (2 + sideOf s.len)))] with x u ⟨m, far⟩
  have e : min ξ.1 (ξ + x.1.frob).1 = ξ.1 := by simp [(log_prime_pos _).le]
  have scales i (k : i ∈ range s.n) : s.F.Scales (sideOf s.ℓ) (s.layerStrip 2 i) s.ℓ s.τ s.ℓ ⌈s.τ / (sideOf s.ℓ * s.ℓ)⌉₊ := by
    refine ⟨s.profile_layerStrip .., s.small, l, le_rfl, l, (le_sideOf _).trans (le_mul_of_one_le_right a.le s.thick), (div_le_iff₀' (by positivity)).1 (Nat.le_ceil _), ?_⟩
    grw [layerStrip, mass_strip (by positivity), (mem_range.1 k).le, s.short, s.ℓ_le]; linarith [s.wide, s.τ_le, s.thick, s.ℓ_le]
  grw [sum_le_sum fun i k => (scales i k).far_image (U := s.chain U i) (ξ := ξ) (t := ξ + x.1.frob) (n := 1) (τ := s.ℓ * exp ξ.1 / 2) u (by simp) one_ne_zero
    (by rw [e]; linarith) (by rw [pow_unit]; exact inf_le_right.trans inf_le_left)]
  have : ∑ i ∈ range s.n, s.F.width / (s.ℓ * s.ℓ) * Q.reductionRankModulo x (s.τ * exp ξ.1) (s.chain U i) (s.F.K (s.layerStrip 2 i + s.probe (ξ + x.1.frob))) ≤ g * s.n := by
    refine (sum_le_sum fun i _ => ?_).trans ((div_le_iff₀ n).1 m)
    grw [Q.reductionRankModulo_le_excess, s.F.K_add (s.profile_layerStrip ..) (s.profile_testElement _) (strip_inf_strip (by positivity) l.le (disjoint_boxAt (.inl far))), excess_inf_le₂,
      excess_eq_zero₂.2 (show s.chain U i ≤ _ from inf_le_right.trans inf_le_left)]
    simp [Factor.jets, div_mul_eq_mul_div]
  rw [e]; simp [sum_add_distrib]; linarith

end LayerParameters₂
end RankTwoForms.Arithmetic.Stepanov
