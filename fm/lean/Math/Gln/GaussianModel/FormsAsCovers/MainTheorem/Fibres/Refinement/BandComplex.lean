import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.CoverEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.BoxValue
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.QuotientConeApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.KernelSplitting

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Filter Transport Finset
open Grand.Limit (Divisors)
open FormsAsCovers.Tests (Cox RegularFrom)
open FormsAsCovers.Tests.Cox (IsomorphismClass ob ext_ob_iff_isExt)
open FormsAsCovers.Tests.Sheaves (thick_liesOn)
open FormsAsCovers.Language (Rich)
open Robustness.Hodge (IsPlain IsGauge Under factors reach)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] [NeZero r] [Algebra ℚ R]

section
variable {A : Rich 𝔸} {h : G} {y : Form 𝒜} {X : 𝔸.Mod R} (nef : h ∈ A.nef)
include nef

theorem size_cut' {K} (d : Dom A (K • h) y.g) : size h (cut y X) ≤ (1 + cost r K) * size h X := by
  grw [(isSize_size h).1.le₃ (Tests.Mods.ext_res' y X), size_tw nef d.neg]; linarith

theorem loss_cut' {K g s} (d : Dom A (K • h) y.g) : loss h g s (cut y X) ≤ (1 + cost r K) * loss h g s X := by
  grw [(isSize_loss h g s).1.le₃ (Tests.Mods.ext_res' y X), loss_tw nef d.neg]; linarith

variable (d : Dom A h y.g)
include d

theorem size_cut : size h (cut y X) ≤ (1 + cost r 1) * size h X := size_cut' nef (by simpa)

theorem loss_cut {g s} : loss h g s (cut y X) ≤ (1 + cost r 1) * loss h g s X := loss_cut' nef (by simpa)

theorem under_cut : Under A h (1 + cost r 1) (cut y X) X := ⟨by have := cost_twist_constant_pos r 1; positivity, fun
  | _, .size => size_cut nef d
  | _, .loss _ _ _ _ => by dsimp only; grw [size_cut nef d, loss_cut nef d]; linarith⟩


end

def bandTailCostConstant (r d : ℕ) [NeZero r] : ℝ := cost r (reach r + 1 + 1 + 1) * (1 + cost r 1) ^ 2 * (128 * (d + 1))

theorem bandTailCostConstant_pos {d} : 0 < bandTailCostConstant r d := by have := cost_twist_constant_pos r 1; have := cost_twist_constant_pos r (reach r + 1 + 1 + 1); unfold bandTailCostConstant; positivity

def bandCostConstant (r : ℕ) [NeZero r] : ℝ := splitCostConstant r * ((1 + cost r 1) * (1 + cost r 1))

variable {P P' A' k ι : Type} {K : Cox 𝔸 P} [Divisors P'] [Ring A'] {d : ℕ} {F : Tests.Filtration (convex P') d A'} {w w' : P' → ℝ} {O : Over 𝒜} {z z' h : G}
  {α : Acts F w w' O K z z'} {A : Rich (O.axes 𝔸)} {𝓡 : Set (Form O.deg)} [Field k] [NumberField k] {Y : GaussianFoundations.Flow} {𝓑 : Period.Boxes k Y ι} {𝒯 : AddSubmonoid (Y → ℝ)}
  (X : Cover R α A 𝓡 𝓑 𝒯) (reg : RegularFrom 𝔸 0) {ψ : Y → ℝ} {m : ℕ}

def Cover.IsUnder (ψ : Y → ℝ) (ε : ℝ) (E : eqns F w w') : Prop := E ∈ milds X.Ω ∧ ∃ e ∈ milds X.Ω, (degrees E).2 ≤ (∫ σ, ψ σ) + 1 ∧ (degrees e).2 ≤ ε ∧
  ∀ p, w p = 0 → zeros E p ≤ X.order p ψ + zeros e p

def Cover.IsOver (φ : Y → ℝ) (ε : ℝ) (E : eqns F w w') : Prop := (degrees E).2 - (∫ σ, φ σ) ∈ Set.Ico 0 ε ∧ ∀ p, w p = 0 → X.order p φ ≤ zeros E p

variable (A 𝓡) in
structure IsLight (U : Set O.B') (h : G) (μ : ℝ) (V : (O.axes 𝔸).Mod R) (ν : ℝ → ℝ) : Prop where
  tied : ∀ ρ ∈ 𝓡, Annihilates₂ ρ (ob V)
  size : size h V ≤ μ
  loss {s g} {δ : ℝ} : s ∈ U → s ∈ O.deg g → 0 ≤ δ → δ ≤ 1 → Dom A (δ • h) g → loss h g s V ≤ ν δ * μ
  le {δ : ℝ} : 0 ≤ δ → δ ≤ ν δ

local notation "𝕋" => K.sheaves reg R
local notation "𝐅" => low (O.map 𝔸)
local notation "𝕊" => Cox.sheaves (O.cox K) A.regular R

theorem Cover.exists_bound (J) (am : IsAmple A h) : ∃ C, ∀ ⦃p : ℕ⦄ ⦃U V μ ν a δ φ v⦄ (k : IsLight A 𝓡 U (h + (4 * p) • z) (μ * p) V ν), 0 < p →
    (𝕋).IsTest ((𝕋).LiesOn (X.toFibre k.tied J).special) a δ → (X.system k.tied).Has reg J φ δ v → |v| ≤ a * C * μ * ∫ σ, φ σ := by
  obtain ⟨c, c0, grows⟩ := (X.spot (𝓑.prime J)).grows 𝕊 rfl
  obtain ⟨κ, κ0, polar⟩ : ∃ κ ≥ (0 : ℝ), κ • h - 𝔸.h ∈ A.nef := let ⟨c, p, n⟩ := am; ⟨c⁻¹, by positivity, by simpa [smul_sub, p.ne'] using A.nef.smul_mem (inv_nonneg.2 p.le) n⟩
  refine ⟨(1 + 4 * (𝕋).cost 1) * c * cost r κ * (1 + cost r 1), fun p U V μ ν a δ φ v k p0 test ⟨y, x, s, rep, mean⟩ => ?_⟩
  have nz : z ∈ A.nef := X.nef ▸ (X.spot (𝓑.prime J)).nef; have nef := add_mem am.nef (nsmul_mem nz (4 * p)); have := cost_twist_constant_pos r κ; have := cost_twist_constant_pos r 1
  let f := X.toFibre k.tied J
  have mass : ((ob V).cone (f.j ^ p)).mass ≤ cost r κ * ((1 + cost r 1) * (μ * p)) := by
    grw [← obj_cut_eq_cone, Cox.mass_isoClass, ← size_polar, Transport.size_le (K := κ) nef (.of_nef A.mem (by rw [smul_add, add_sub_right_comm]; exact add_mem polar (A.nef.smul_mem κ0 (nsmul_mem nz _)))),
      size_cut nef (by rw [pow_g, f.deg]; exact .of_nef (nsmul_mem nz p) (by convert add_mem am.nef (nsmul_mem nz (3 * p)) using 1; module)), k.size]
  have := ((X.system k.tied).seq J x).abs_le (c := c * (cost r κ * ((1 + cost r 1) * (μ * p)))) p0 (by
    rintro _ b ⟨b0, a, rfl⟩
    have := grows _ (f.lies (f.fades _) (fades_cone (f.j ^ p) _).of_pow) a b b0
    rw [twist_ord] at this
    exact this.trans (by gcongr; exact mass)) test rep mean
  rw [abs_mul, Nat.abs_cast] at this
  exact le_of_mul_le_mul_left (this.trans_eq (by ring)) (Nat.cast_pos.2 p0)

set_option maxHeartbeats 600000 in
theorem Cover.exists_box (mem : ψ ∈ 𝒯) (J) (m0 : 0 < m) (am : IsAmple A h) (dU : Dom A h (power r • m • X.band ψ)) (dz : Dom A h ((2 * m * ((∫ σ, ψ σ) + 1)) • z'))
    (dρ : ∀ ρ ∈ 𝓡, Dom A h (2 • 2 • ρ.g)) : ∃ C ≥ 0, ∀ ε > (0 : ℝ), 128 * (d + 1) * ε ≤ 1 → ∀ E, X.IsUnder ψ ε E → ∀ᶠ p : ℕ in atTop,
    Dom A (h + (4 * p) • z) (α.form (X.fibre J) ^ p).g ∧ Dom A (h + (4 * p) • z) (α.form E ^ m).g ∧
    ∀ ⦃U V μ ν⦄ (k : IsLight A 𝓡 U (h + (4 * p) • z) μ V ν), (∀ e, (α.form e).x ∈ U) → letI Y := cut (α.form E ^ m) (cut (α.form (X.fibre J) ^ p) V)
      (∀ N, Shares Y (h + (4 * p) • z) A N → (𝕊).LiesOn (X.spot (𝓑.prime J)).wide (ob N)) ∧
      ∃ N, IsSplit ((O.cox K).form (X.band ψ) ^ m) Y (h + (4 * p) • z) A N (splitCostConstant r) (bandTailCostConstant r d * (ν (128 * (d + 1) * ε) * μ)) ∧
        ∀ ⦃a δ φ v⦄, (𝕋).IsTest ((𝕋).LiesOn (X.toFibre k.tied J).special) a δ → X.IsOver φ ε E → (X.system k.tied).Has reg J φ δ v →
          |m * p * v - δ (𝐅 (ob N))| ≤ a * (C * (ν (128 * (d + 1) * ε) * μ)) := by
  obtain ⟨c, c0, grows⟩ := (X.spot (𝓑.prime J)).grows 𝕊 rfl
  obtain ⟨κ, polar⟩ : ∃ κ ≥ (0 : ℝ), κ • h - 𝔸.h ∈ A.nef := let ⟨c, p, n⟩ := am; ⟨c⁻¹, by positivity, by simpa [smul_sub, p.ne'] using A.nef.smul_mem (inv_nonneg.2 p.le) n⟩
  have int : 0 ≤ ∫ σ, ψ σ := MeasureTheory.integral_nonneg (X.supply.profile mem).1
  have := cost_twist_constant_pos r 1; have := cost_twist_constant_pos r κ; have := cost_twist_constant_pos r (reach r + 1 + 1 + 1); have := splitCostConstant_nonneg (r := r)
  have := bandTailCostConstant_pos (r := r) (d := d); have := Tests.Sheaves.cost_cut_constant_pos (T := 𝕋) le_rfl
  refine ⟨(1 + 4 * (𝕋).cost 1) * cost r κ * (splitCostConstant r * bandTailCostConstant r d + c * (1 + cost r 1) * m), by positivity, ?_⟩
  rintro ε pos small E ⟨mild, e, mild', near, slack, le⟩
  obtain ⟨e', -, deg, div⟩ := Cover.exists_divides mem mild mild' le pos
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [eventually_gt_atTop 0, large (m * (degrees E).1), large (m * (degrees e').1 / (128 * (d + 1) * ε))] with p p0 l₁ l₂
  have nz : z ∈ A.nef := X.nef ▸ (X.spot (𝓑.prime J)).nef
  have up {g} (d : Dom A h g) : Dom A (h + (4 * p) • z) g :=
    ⟨by rw [add_right_comm]; exact add_mem d.1 (nsmul_mem nz _), by rw [add_sub_right_comm]; exact add_mem d.2 (nsmul_mem nz _)⟩
  have dom {t : ℝ} (n : ℕ) (e : eqns F w w') (x : n * (degrees e).1 ≤ t * (4 * p)) (y : n * (degrees e).2 ≤ t * (2 * m * ((∫ σ, ψ σ) + 1))) :
      Dom A (t • (h + (4 * p) • z)) (α.form e ^ n).g := by
    have q : 0 < 2 * m * ((∫ σ, ψ σ) + 1) := by positivity
    have : 0 ≤ (degrees e).1 := (degrees_nonneg e).1; have : 0 ≤ (degrees e).2 := (degrees_nonneg e).2
    have a := dom_smul dz ((abs_of_nonneg (by positivity)).trans_le ((div_le_iff₀ q).2 y))
    rw [smul_smul, div_mul_cancel₀ _ q.ne'] at a
    convert a.add (dom_smul (.refl nz) ((abs_of_nonneg (by positivity)).trans_le x)) using 1
    exacts [by module, by rw [pow_g, α.form_g, plane_apply]; module]
  have dj (n : ℕ) (l : n ≤ 4 * p) := one_smul ℝ (h + (4 * p) • z) ▸ dom (t := 1) n (X.fibre J) (by simp [X.deg]; exact_mod_cast l) (by simp [X.deg]; positivity)
  have dy (n : ℕ) (l : n ≤ 2 * m) := have l : (n : ℝ) ≤ 2 * m := mod_cast l
    have x : 0 ≤ (degrees E).1 := (degrees_nonneg E).1; have y : 0 ≤ (degrees E).2 := (degrees_nonneg E).2
    one_smul ℝ (h + (4 * p) • z) ▸ dom (t := 1) n E (by grw [l]; linarith [p.cast_nonneg (α := ℝ)]) (by grw [l, one_mul]; gcongr)
  refine ⟨dj p (by omega), dy m (by omega), fun U V μ ν k all => ?_⟩
  have more : ε ≤ ν (128 * (d + 1) * ε) := (le_mul_of_one_le_left pos.le (by norm_cast; omega)).trans (k.le (by positivity))
  have ν0 := pos.trans_le more
  replace am := am.add (nsmul_mem nz (4 * p))
  have μ0 := (size_nonneg ..).trans k.size
  have de := dom (t := 128 * (d + 1) * ε) m e' (by grw [(div_le_iff₀' (by positivity)).1 l₂]; gcongr; linarith [p.cast_nonneg (α := ℝ)]) (by
    grw [deg, slack, ← int]; linarith [show 0 ≤ m * (d + 1) * ε by positivity])
  have dw (n) (l : n ≤ power r) : Dom A (h + (4 * p) • z) (n • m • X.band ψ) := up <| by
    obtain z | z := eq_or_ne (power r) 0
    · rwa [show n = power r by omega]
    simpa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← mul_assoc, z] using dom_smul (a := 1) (c := n / power r) dU
      ((abs_of_nonneg (by positivity)).trans_le (div_le_one_of_le₀ (mod_cast l) (by positivity)))
  replace polar : Dom A (κ • (h + (4 * p) • z)) 𝔸.h := .of_nef A.mem (by rw [smul_add, add_sub_right_comm]; exact add_mem polar.2 (A.nef.smul_mem polar.1 (nsmul_mem nz _)))
  have loss := k.loss (all (m • e')) (α.form _).mem (by positivity) small (by rwa [AddChar.map_nsmul_eq_pow])
  rw [AddChar.map_nsmul_eq_pow] at loss
  have size := k.size; have tied := k.tied
  have mass (N : (O.axes 𝔸).Mod R) := ((Cox.mass_isoClass (M := N)).trans (size_polar N).symm).trans_le (Transport.size_le am.nef polar N)
  let f := X.toFibre tied J
  have box : ob (cut (α.form E ^ m) (cut (α.form (X.fibre J) ^ p) V)) = ((ob V).cone (f.j ^ p)).cone (α.form E ^ m) := by rw [obj_cut_eq_cone, obj_cut_eq_cone]; rfl
  obtain ⟨N, split⟩ := exists_isSplit (w := (O.cox K).form (X.band ψ) ^ m) (E := cut (α.form E ^ m) (cut (α.form (X.fibre J) ^ p) V)) (m := bandTailCostConstant r d * (ν (128 * (d + 1) * ε) * μ)) (by positivity) am dw
    fun i x n y => by
      have dead := div tied J m (ob _) (box ▸ (sq_annihilates_cone ..).dvd (dvd_pow_self _ two_ne_zero)) (fun _ k => box ▸ (k.cone _).cone _) (box ▸ (fades_cone ..).of_pow.cone _)
      have row := cost_lossAt_le_const_mul_loss (K := reach r + 1 + 1 + 1) (a := n • (h + (4 * p) • z) + i • ((O.cox K).form (X.band ψ) ^ m).g - (α.form e' ^ m).g) (R := R) am.nef (by
        convert ((dom_smul (.refl am.nef) (c := n) (a := reach r + 1) (by rw [Nat.abs_cast]; exact_mod_cast mem_range_succ_iff.1 y)).add
          (dw i ((mem_range.1 x).le.trans (Nat.le_mul_of_pos_right _ (by positivity))))).add (de.neg.add (dom_smul (.refl am.nef) (abs_zero.trans_le (sub_nonneg.2 small)))) using 1 <;>
            (try simp only [pow_g, Cox.form_g]) <;> module) (α.form e' ^ m).g
      simp only [sub_add_cancel] at row
      grw [rk_le_loss (α.form e' ^ m), ← mul_pow, row, loss_cut am.nef (dy m (by omega)), loss_cut am.nef (dj p (by omega)), loss,
        rk_ext ((IsExt.zero_id (Limits.isZero_zero _) _).of_iso (.refl _) (Cox.outIso _) (.refl _)), rk_eq_zero_of_mem_nullForms dead, Tests.Mods.row_zero (Limits.isZero_zero _), add_zero, add_zero]
      generalize ν _ = ξ at ν0
      unfold bandTailCostConstant; grw [← show (1 : ℝ) ≤ 128 * (d + 1) by norm_cast; omega]; linarith only
  have on (I) (k : Shares (cut (α.form E ^ m) (cut (α.form (X.fibre J) ^ p) V)) (h + (4 * p) • z) A I) :=
    have fades {y : Form O.deg} (d : Dom A (h + (4 * p) • z) y.g) (x : Annihilates₂ y (((ob V).cone (f.j ^ p)).cone (α.form E ^ m))) := fades_ob_iff_nil.2 (k y d (annihilates_ob_iff.1 (box ▸ x)))
    X.meets tied J mild (N := ob I) (fun ρ x => (fades (up (dρ ρ (X.relations_le tied J x))) (((f.dies ρ x).cone _).cone _)).of_pow.of_pow)
      (fades (dj (p * 2 * 2) (by omega)) (by simp only [pow_mul]; exact (sq_annihilates_cone ..).cone _)).of_pow (fades (dy (m * 2) (by omega)) (by rw [pow_mul]; exact sq_annihilates_cone ..)).of_pow
  refine ⟨on, N, split, ?_⟩
  obtain ⟨σ, t, Z, null, made, made', good, bad, tiny, -⟩ := split.made
  have u := X.holds _ f mem rfl
  have parts {Y t} (made : Made IsomorphismClass.Ext (σ.map ob) (Multiset.map ob t) Y) (bad : ∀ I ∈ t, (𝕊).LiesOn f.wide (ob I)) :
      Near 𝕋 f.special f.wide ((σ.map ob).map 𝐅) (cost r κ * tot t (Transport.size (h + (4 * p) • z))) (𝐅 Y) := by
    refine ⟨_, made.map _ fun _ _ _ => low_ext _, ?_, ?_, ?_⟩ <;> simp only [Multiset.forall_mem_map_iff, tot_map]
    exacts [fun I m => liesOn_low reg (u.cross ((on I (good I (by simp [m])).1).mono fun p _ => f.mem.2 p) ((liesOn_iff u.nonneg).2 (.of_pow ⟨_, annihilates_ob_iff.2 (good I (by simp [m])).2⟩))),
      (liesOn_low reg <| bad · ·), tot_le_mul fun I _ => (mass_low _).trans_le (mass I)]
  rintro a δ φ v test ⟨near, le⟩ ⟨y, x, s, rep, mean⟩
  obtain ⟨e, zero, leads⟩ := Cover.exists_leads tied (J := J) (E' := fun _ => E) ⟨fun _ => mild, tendsto_const_nhds⟩ (sub_nonneg.1 near.1) one_pos
    (fun _ p z => (min_le_right ..).trans (le p z)) x
  have := test.nonneg
  have value := leads.value (c := c * (cost r κ * ((1 + cost r 1) * μ))) ((X.system tied).seq J x) (by simpa using! (X.system tied).seq J zero) (X.meets tied J mild) (α.slow E) p0 m0
    (by
      rintro _ b ⟨b0, a, rfl⟩
      have := grows _ (f.lies (f.fades _) (fades_cone (f.j ^ p) _).of_pow) a b b0
      rw [twist_ord] at this
      exact this.trans (by gcongr; exact obj_cut_eq_cone (X := V) ▸ (mass _).trans (by grw [← size]; gcongr; exact size_cut am.nef (dj p (by omega))))) test rep mean
    (parts (box ▸ made) (on _ <| bad · ·))
  have same := (parts (t := {Z}) made' fun I m => on I fun y _ _ => (Tests.Mods.nilClass y).fin.zero (Multiset.mem_singleton.1 m ▸ null)).unique (f.swaps reg) test
    ⟨0, .good _, by simpa using! liesOn_low reg (u.cross ((on N (good N (by simp)).1).mono fun p _ => f.mem.2 p)
      ((liesOn_iff u.nonneg).2 (.of_pow ⟨_, annihilates_ob_iff.2 (good N (by simp)).2⟩))), by simp, le_refl 0⟩
  simp only [tot_one, (isSize_size _).iso null.isoZero, (isSize_size _).zero, mul_zero, add_zero, abs_nonpos_iff, sub_eq_zero] at same
  grw [← same, value, tiny, near.2.le.trans more]; linarith only

end FormsAsCovers.Summit.Fibres.Finer
