import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.CentredSheaf.Chain
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.CentredSheaf.GeneralFibre
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.CentredSheaf.GaussianMoments
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.CentredSheaf.BinomialLaw
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Gap.LowerBound

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finset Recording MeasureTheory Filter SlopeInstability Plane
open GaussianFoundations.Flag hiding Chain

namespace Plane.Member
variable {Z : Flow} {S : Zeros.Spectrum Z} {e : S.N} {I α : Type*} [Fintype I] [DecidableEq I] [Lattice α] [BoundedOrder α] [RankLattice α] (M : Member e I α)

def withChain (c : Chain M.V.Fin) (f : M.V.FiniteMeanSquareSlope c) (r : ℝ) : Member e I α := { M with chain := c, finite_chain := f, scale := r }

def summands : Summands α M.ι where
  part := M.H
  sup_eq := top_unique (le_of_tendsto' (M.Φ 0).tendsto_atBot fun _ => (M.Φ_apply ..).trans_le (sup_mono (subset_univ _)))
  sum_rk := M.rk_H

theorem Φ_eq_label (f) : M.Φ f = M.summands.label f := Flag.ext fun _ => (M.Φ_apply ..).trans (M.summands.label_apply ..).symm

theorem mismatch_eq [CompleteSpace α] (ξ) :
    M.summands.mismatch M.chain M.chain.n (entry .A ξ ξ <| M.γ ·) (entry .M ξ ξ <| M.γ ·) =
      2 * M.forgets ξ + M.summands.size fun a => entry .A ξ ξ (M.γ a) + entry .M ξ ξ (M.γ a) := by
  have k y := M.chain.isChain.grades.norm_sq y
  simp only [one_mul] at k
  simp only [Summands.mismatch, Flag.norm_add_sq, sum_add_distrib, k, Summands.norm_label, ← mul_sum, forgets, flag, Φ_eq_label, Summands.size, add_sq, mul_add,
    mul_assoc, mul_left_comm _ (2 : ℝ)]
  simp only [summands]; ring

end Plane.Member

namespace GaussianMixingBounds
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {C K : ℝ} {n N R : ℕ} {b : WeightedConfiguration.Bond c.spectrum} {e : c.spectrum.N}

def scale (R : ℕ) : ℝ := √(4 * √R)⁻¹

theorem scale_sq (R) : scale R ^ 2 = (4 * √R)⁻¹ := Real.sq_sqrt (by positivity)

theorem scale_four (R) : scale R ^ 4 = (16 * R : ℝ)⁻¹ := by rw [pow_mul _ 2 2, scale_sq, inv_pow, mul_pow]; norm_num

def good (ρ : Rec N R) : Finset (Fin R) := {i | kept ρ (false, i) ≠ ∅}

def flips (ρ : Rec N R) (v : Bool × Fin R) : ℝ := bif v.1 then 1 else lineSign ρ v

@[simp] theorem flips_sq (ρ : Rec N R) : ∀ v, flips ρ v ^ 2 = 1 := by simp [flips, -sq_eq_one_iff]

def scarcity (ρ : Rec N R) : ℝ := (∑ v, (#(kept ρ v) + 1 : ℝ)⁻¹) / R

theorem bad_le (ρ : Rec N R) : #(good ρ)ᶜ / R ≤ scarcity ρ := by
  rw [scarcity, Fintype.sum_prod_type, Fintype.sum_bool, good, compl_filter, natCast_card_filter]
  gcongr
  refine le_add_of_nonneg_of_le (by positivity) (sum_le_sum fun i _ => ?_)
  split <;> [simp_all; positivity]

variable {P α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

structure Realises (s : Setup b C n N) (l : Filter P) (lines : P → Lines c s.h.R) (ρ : Rec N s.h.R) (M : Member e (Bool × Fin s.h.R) α) (F₁ : Flag α)
    (φ : ∀ p, α → (s.fibre (lines p)).Member ρ) (K : ℝ) : Prop where
  fibres : Fibres l φ
  finite : F₁.IsFinite
  mem : F₁.In M.V.Fin
  fibre_F₁ : ∀ᶠ p in l, ∀ t, (s.fibre (lines p)).F₁ ρ t = φ p (F₁ t)
  summands : ∃ π : M.ι → Equiv.Perm (Fin s.h.R), (∀ᶠ p in l, ∀ a, (s.fibre (lines p)).summands ρ a = φ p (M.summands.coarse π a)) ∧ ∀ a ξ,
    entry .A ξ ξ (M.γ a) = 4 * ∑ i ∈ good ρ, lineSign ρ (false, i) * (ξ (false, i) * ξ (true, π a i)) ∧
    entry .M ξ ξ (M.γ a) = -4 * ∑ i, lineSign ρ (false, i) * (ξ (false, i) * ξ (true, π a i))
  signs (t) : ∃ τ : Flag.Map α α, τ.IsEmb ∧ Function.Surjective τ ∧ (∀ a, M.V.Fin (τ a) ↔ M.V.Fin a) ∧ (∀ a, M.V.Fin a → M.V.deg (τ a) = M.V.deg a) ∧
    ∀ a, ∀ᶠ p in l, (s.fibre (lines p)).signs ρ t (φ p a) = φ p (τ a)
  size (σ) (ξ : Bool × Fin s.h.R → ℝ) : (∀ v, ξ v ^ 2 = 1) → ∑ a, entry σ ξ ξ (M.size a) ^ 2 ≤ K * rk (⊤ : α) * ∑ v, (#(kept ρ v) + 1 : ℝ)⁻¹

namespace Realises
variable {s : Setup b C n N} {l : Filter P} {lines : P → Lines c s.h.R} {ρ : Rec N s.h.R} {M : Member e (Bool × Fin s.h.R) α} {F₁ : Flag α}
  {φ : ∀ p, α → (s.fibre (lines p)).Member ρ} (h : Realises s l lines ρ M F₁ φ K)
include h

theorem rk_top : ∀ᶠ p in l, rk (⊤ : (s.fibre (lines p)).Member ρ) = rk (⊤ : α) := by
  filter_upwards [h.fibres.top, h.fibres.rk_eq ⊤] with _ a b using a ▸ b

theorem member_entries_eq_reading : ∃ π : M.ι → Equiv.Perm (Fin s.h.R), (∀ᶠ p in l, ∀ a, (s.fibre (lines p)).summands ρ a = φ p (M.summands.coarse π a)) ∧ ∀ a ξ,
    entry .A (scale s.h.R • ξ) (scale s.h.R • ξ) (M.γ a) = reading (good ρ) (flips ρ * ξ) (π a) ∧
    entry .M (scale s.h.R • ξ) (scale s.h.R • ξ) (M.γ a) = -reading univ (flips ρ * ξ) (π a) := by
  refine h.summands.imp fun π k => ⟨k.1, fun a ξ => ?_⟩
  simp only [k.2, reading, mul_sum, sum_div, ← sum_neg_distrib, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (scale _) _ (scale _), ← sq, scale_sq]
  constructor <;> refine sum_congr rfl fun i _ => ?_ <;> simp [flips] <;> ring

theorem mild (pos : 0 < n) : Mild M (scale s.h.R) (K / 16 * (rk (⊤ : α) * scarcity ρ)) where
  ne := by have := pos.trans_le s.h.le; unfold scale; positivity
  diag := by obtain ⟨π, -, k⟩ := h.summands; rintro ⟨⟩ a ⟨⟨⟩, i⟩ <;> simp [k]
  size σ ξ k := by grw [h.size σ ξ k, scale_four, scarcity]; exact le_of_eq (by ring)

theorem norm_le [l.NeBot] : ‖F₁‖ ^ 2 ≤ rk (⊤ : α) := by
  obtain ⟨p, a, r⟩ := (h.fibre_F₁.and (eventually_steps h.finite h.fibres.rk_eq)).exists
  have k : ((s.fibre (lines p)).F₁ ρ).LawSupportedIn (.Icc 0 1) := (s.h.levels.map _).map _
  rw [LawSupportedIn, law_eq _ (μ := F₁.law) fun t => by rw [a, r, law_Ici]] at k
  rw [norm_sq]
  exact (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const 1) (k.mono fun _ m => pow_le_one₀ m.1 m.2)).trans (by simp)

theorem moment_le (c f σ k) : (M.withChain c f (scale s.h.R)).gauss ((M.withChain c f (scale s.h.R)).moment σ k) ≤ rk (⊤ : α) * (exists_moment_le k).choose := by
  obtain ⟨π, -, e⟩ := h.member_entries_eq_reading
  have m {R} := (exists_moment_le k).choose_spec (R := R)
  have this A : ∫ ξ, ∑ a, rk (M.H a) * reading A (flips ρ * ξ) (π a) ^ (2 * k) ∂gauss _ ≤ rk (⊤ : α) * (exists_moment_le k).choose := by
    rw [integral_signs (flips_sq ρ) fun ξ => ∑ a, rk (M.H a) * reading A ξ (π a) ^ (2 * k), integral_finsetSum _ fun _ _ => (m ..).1.const_mul _, ← M.rk_H, sum_mul]
    exact sum_le_sum fun a _ => (integral_const_mul ..).trans_le (mul_le_mul_of_nonneg_left (m ..).2 (rk_nonneg _))
  change ∫ ξ, ∑ a, rk (M.H a) * entry σ (scale s.h.R • ξ) (scale s.h.R • ξ) (M.γ a) ^ (2 * k) ∂gauss _ ≤ _
  cases σ <;> simpa only [e, (even_two_mul k).neg_pow] using this _

variable [CompleteSpace α]

theorem mismatch (c f) : ∀ᶠ p in l, ∫ ξ, (s.fibre (lines p)).mismatch ρ (fun j => φ p (c.step j)) c.n (reading (good ρ) ξ) (-reading univ ξ) ∂gauss _ =
    2 * (M.withChain c f (scale s.h.R)).gauss (M.withChain c f (scale s.h.R)).forgets + rk (⊤ : α) * (#(good ρ)ᶜ / s.h.R) := by
  obtain ⟨π, k, e⟩ := h.member_entries_eq_reading
  filter_upwards [k, h.fibres.mismatch (M.summands.coarse π) c c.n] with p k m
  have q ξ : 2 * (M.withChain c f (scale s.h.R)).forgets (scale s.h.R • ξ) = (M.summands.coarse π).mismatch c c.n (reading (good ρ) (flips ρ * ξ))
      (-reading univ (flips ρ * ξ)) - (M.summands.coarse π).size (reading (good ρ)ᶜ (flips ρ * ξ)) := by
    refine (eq_sub_of_add_eq ((M.withChain c f (scale s.h.R)).mismatch_eq (scale s.h.R • ξ)).symm).trans (congrArg₂ _ ?_ ?_)
    · change M.summands.mismatch c c.n (entry .A _ _ <| M.γ ·) (entry .M _ _ <| M.γ ·) = _
      simp only [e, Summands.mismatch, Summands.label_coarse]; rfl
    · rw [(M.summands.coarse π).size_eq, Summands.label_coarse, ← Summands.size_eq]
      refine sum_congr rfl fun (a : M.ι) _ => congrArg _ ?_
      change (entry .A _ _ (M.γ a) + entry .M _ _ (M.γ a)) ^ 2 = reading _ _ (π a) ^ 2
      simp only [e, reading, ← sum_add_sum_compl (good ρ)]; ring
  have i : Integrable (fun ξ => (M.summands.coarse π).mismatch c c.n (reading (good ρ) ξ) (-reading univ ξ)) (gauss _) :=
    (M.summands.coarse π).integrable_mismatch (memLp_normal 2) c.isChain measurable_id _
  have j := (M.summands.coarse π).integral_rounded (memLp_normal 2) (good ρ)ᶜ
  rw [integral_normal_sq, mul_one, show rounded (fun x => x) = reading (R := s.h.R) from rfl] at j
  change ∫ ξ, ((s.fibre (lines p)).summands ρ).mismatch _ _ _ _ ∂_ = 2 * (∫ ξ, (M.withChain c f (scale s.h.R)).forgets (scale s.h.R • ξ) ∂gauss _) + _
  rw [m _ k, ← integral_const_mul, ← j.2, ← sub_eq_iff_eq_add, ← integral_sub i j.1, ← integral_signs (flips_sq ρ)]
  simp only [q]

theorem exists_chain [l.NeBot] (pos : 0 < n) {δ t : ℝ} (small : 0 < δ) (large : 4 ≤ t) : ∃ c f d,
    d ≤ t * K / 2 * (rk (⊤ : α) * scarcity ρ) + 4 / t * rk (⊤ : α) -
      (√s.h.R)⁻¹ * ∑ σ, ∑ v, flagDeg (M.V.along (entry σ (Pi.single v 1) (Pi.single v 1))) F₁ ∧
    (M.withChain c f (scale s.h.R)).warmth ≤ 2 * d + 3 * K / 8 * (rk (⊤ : α) * scarcity ρ) ∧
    ∀ᶠ p in l, ∃ F : Flag ((s.fibre (lines p)).Member ρ), Set.range F ⊆ Set.range (fun j => φ p (c j)) ∧
      d2 F ((s.fibre (lines p)).F₁ ρ) ^ 2 ≤ 2 * d + 2 * δ * rk (⊤ : α) ∧
      ∀ a, ((s.fibre (lines p)).signs ρ).moves a F ^ 2 ≤
        17 / 16 * ((s.fibre (lines p)).signs ρ).moves a ((s.fibre (lines p)).F₁ ρ) ^ 2 + 68 * δ * rk (⊤ : α) := by
  obtain ⟨c, F, d, f, sub, k₁, k₂, k₃, k₄⟩ := (h.mild pos).exists_chain h.finite h.mem (Real.sqrt_pos.2 small) large
  rw [Real.sq_sqrt small.le] at k₂ k₄
  refine ⟨c, f, d, ?_, ?_, ?_⟩
  · grw [k₁, h.norm_le, scale_sq]; exact le_of_eq (by ring)
  · have a := (h.mild pos).size_le
    simp only [mix_basis] at a k₃
    exact (sum_le_sum fun σ _ => add_le_add (k₃ σ) (a σ)).trans_eq (by rw [sum_side]; ring)
  have fin : F.IsFinite := ((Set.finite_Iic c.n).image c).subset <| sub.trans <| Set.range_subset_iff.2 fun j =>
    (le_total j c.n).elim (⟨j, ·, rfl⟩) fun k => ⟨c.n, Set.self_mem_Iic, by rw [c.top, c.eq_top k]⟩
  have map {F : Flag α} (k : F.IsFinite) (τ : Flag.Map α α) : (F.map τ).IsFinite := (Set.Finite.image τ k).subset (Set.range_comp τ F).le
  choose τ emb onto t₁ t₂ t₃ using h.signs
  have mv {F : Flag α} (k : F.IsFinite) (a) : ∀ᶠ p in l, ∀ F' : Flag _, (∀ t, F' t = φ p (F t)) → ((s.fibre (lines p)).signs ρ).moves a F' = d2 (F.map (τ a)) F := by
    filter_upwards [h.fibres.d2_eq (map k (τ a)) k, eventually_steps k (t₃ a)] with p x y F' e
    exact x _ _ (fun t => by simp only [Flag.map_apply, e, y]) e
  filter_upwards [h.fibres.exists_flag fin, h.fibre_F₁, h.fibres.d2_eq fin h.finite, eventually_all.2 (mv fin), eventually_all.2 (mv h.finite)]
    with p ⟨F', e⟩ e₁ x y z
  refine ⟨F', Set.range_subset_iff.2 fun t => (sub ⟨t, rfl⟩).imp fun j k => by simp only [k, e], x _ _ e e₁ ▸ k₂, fun a => ?_⟩
  rw [y a _ e, z a _ e₁]; exact k₄ _ (emb a) (onto a) (t₁ a) (t₂ a)

end Realises
end GaussianMixingBounds
end GaussianFoundations.Points.Construction
