import Gln.GaussianModel.RationalPoints.Construction.Fourier.HermitianMatrices

noncomputable section
namespace GaussianFoundations.Points.Construction.Fourier
open LineBundle Module Herm Filter
open Pic (Mor quad pair form)
variable (k : Type) [Field k] [Ground k] {F G : Type} [Fintype F] [Fintype G] {Q Q' : Herm (Fin 2)}

structure Big (Q : Herm (Fin 2)) : Prop where
  onto : Onto k Q
  onto' : Onto k (Q - diag ![1, 0])
  pos (i) : 0 < (Q i i).re

theorem Ample.big (h : Ample Q) (R) : ∀ᶠ n : ℕ in atTop, Big k (n • Q + R) := by
  filter_upwards [h.onto k R, h.onto k (R - diag ![1, 0]), h.effective (R - 1)] with n a b e
  rw [← add_sub_assoc] at b e
  exact ⟨a, b, fun i => by have := diag_nonneg e i; simp at this ⊢; omega⟩

structure Fits (m n : ℕ) (Q Q' : Herm (Fin 2)) : Prop where
  big : Big k Q
  big' : Big k Q'
  corner : Q 0 1 + Q' 0 1 = 0
  fst : m = 2 * ((Q 0 0).re + (Q' 0 0).re)
  snd : n = 2 * ((Q 1 1).re + (Q' 1 1).re)

variable {k} {ξ η : LineBundle (Fin 2 → M k)} (z : F ↪ M k) (z' : G ↪ M k)

theorem Fits.symm {m n} (h : Fits k m n Q Q') : Fits k m n Q' Q := ⟨h.2, h.1, by rw [add_comm, h.3], by rw [add_comm, h.4], by rw [add_comm, h.5]⟩

namespace Fits
variable (s : Fits k (Fintype.card F) (Fintype.card G) Q Q') (h : ξ.HasMatrix Q)
include s

theorem lt : 2 * (Q 0 0).re < Fintype.card F := by have := s.fst; have := s.big'.pos 0; omega
theorem lt' : 2 * (Q 1 1).re < Fintype.card G := by have := s.snd; have := s.big'.pos 1; omega

theorem add_eq : diag (fun i => (Q i i).re + (Q' i i).re) = Q + Q' := by
  obtain ⟨a, b, θ, rfl⟩ := exists_herm Q; obtain ⟨a', b', θ', rfl⟩ := exists_herm Q'
  obtain rfl : -θ = θ' := neg_eq_of_add_eq_zero_right s.corner
  exact ext' (by simp)

include h

theorem hasMatrix : (dual z z' ξ).HasMatrix Q' :=
  ((hasMatrix_box (d := fun i => (Q i i).re + (Q' i i).re) (by simp [s.fst]) (by simp [s.snd])).div h).cast (by simp [s.add_eq])

theorem inf_eq : rows z z' ξ ⊓ columns z z' ξ = composed (fun i => ![z i.1, z' i.2]) ξ.sec := by
  refine le_antisymm (fun v m => ?_) (Submodule.map_le_iff_le_comap.2 fun f m =>
    ⟨mem_byRows.2 fun b => ⟨_, comp_mem m (![·, z' b]), rfl⟩, mem_piSubmodule.2 fun a => ⟨_, comp_mem m (![z a, ·]), rfl⟩⟩)
  choose f r e using fun b => mem_composed.1 (mem_byRows.1 m.1 b)
  have col (a : M k) : (f · a) ∈ composed z' (column a ξ).sec := by
    rw [mem_iff_perp, perp_values z' (by simp [deg_column h, s.big.pos]) ((deg_column h _).trans_lt s.lt')]
    rintro _ ⟨_, ⟨g, c, rfl⟩, rfl⟩
    let ζ := dual z z' ξ / box (ofMap fun p => p) 1
    have q (a : M k) : column a ζ = ofGrid z' / column a ξ := by simp [ζ, dual]
    obtain ⟨θ, t, rfl⟩ := s.big'.onto' ζ ((s.hasMatrix z z' h).div (hasMatrix_box (by simp) (by simp))) a (q a ▸ c)
    have : (fun a => ∑ b, θ ![a, z' b] * f b a * weight z' b) ∈ (ofGrid z / ofMap fun p => p).sec :=
      mem_cast (Submodule.sum_mem _ (t := .univ) fun b _ => Submodule.smul_mem _ (weight z' b) (mem_cast (g := fun a => θ ![a, z' b] * f b a)
        (η := ofGrid z / ofMap fun p => p) (mul_mem (ξ := row (z' b) ζ) (comp_mem t (![·, z' b])) (r b)) (by simp [ζ, dual, div_right_comm _ (row _ ξ)]))) rfl (by simp [mul_comm])
    refine .trans (Finset.sum_congr rfl fun b _ => by simp; ring) (congrFun (eq_zero_of_values z (by simp) this fun i => ?_) a)
    obtain ⟨g, c, u⟩ := mem_composed.1 (mem_piSubmodule.1 m.2 i)
    simp only [fun b => (congrFun (e b) i).trans (congrFun u b).symm]
    exact sum_weight z' (f := fun b => θ ![z i, b] * g b) (mem_cast (mul_mem (ξ := column (z i) ζ) (comp_mem t (![z i, ·])) c) (by simp [q]))
  choose g c u using fun a => mem_composed.1 (col a)
  have := s.big.pos 1; have := s.lt'
  exact ⟨fun p => g (p 0) (p 1), (s.big.onto ξ h).mem_sec z' (d := (2 * (Q 1 1).re).toNat) (fun a => by rw [deg_column h]; omega) (by omega) (by omega) c
    fun b => mem_cast (r b) rfl fun a => (congrFun (u a) b).symm, funext fun i => (congrFun (u _) i.2).trans (congrFun (e _) i.1)⟩

theorem perp_sup : perp (rows z z' ξ ⊔ columns z z' ξ) = scaled (weights z z') (composed (fun i => ![z i.1, z' i.2]) (dual z z' ξ).sec) := by
  rw [perp_sup', perp_rows z z' h (s.big.pos 0) s.lt, perp_columns z z' h (s.big.pos 1) s.lt', ← s.symm.inf_eq z z' (s.hasMatrix z z' h)]
  exact (Submodule.map_inf _ (weights_injective z z')).symm

theorem finrank_dual : finrank k (dual z z' ξ).sec - 4 * det Q' = finrank k ξ.sec - 4 * det Q := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq (rows z z' ξ) (columns z z' ξ)
  have b := finrank_add_perp (rows z z' ξ ⊔ columns z z' ξ)
  have c : (finrank k (rows z z' ξ) : ℤ) = Fintype.card G * (2 * (Q 0 0).re) := by
    rw [rows, finrank_byRows]; simp [finrank_values, deg_row h, s.big.pos, s.lt]
  have d : (finrank k (columns z z' ξ) : ℤ) = Fintype.card F * (2 * (Q 1 1).re) := by
    rw [columns, finrank_piSubmodule]; simp [finrank_values, deg_column h, s.big.pos, s.lt']
  rw [s.inf_eq z z' h, finrank_composed (eq_zero_of_grid z z' h s.lt s.lt')] at a
  rw [s.perp_sup z z' h, ← (scaledEquiv _ (weights_ne z z')).finrank_eq, finrank_composed (eq_zero_of_grid z z' (s.hasMatrix z z' h) s.symm.lt s.symm.lt'),
    Nat.card_eq_fintype_card, Fintype.card_prod] at b
  zify at a b; rw [s.fst] at b d; rw [s.snd] at b c
  rw [det, det, eq_neg_of_add_eq_zero_left s.corner, Zsqrtd.norm_neg]; linarith

end Fits

theorem finrank_of_cls (e : ξ.cls = η.cls) : finrank k ξ.sec = finrank k η.sec := let ⟨_, n, e⟩ := exists_scaled e; e ▸ (scaledEquiv _ n).finrank_eq.symm

theorem finrank_pull {φ} (m : Morphism φ) (ψ : (Fin 2 → M k) → Fin 2 → M k) (e : ∀ p, ψ (φ p) = p) (e' : ∀ p, φ (ψ p) = p) (m' : Morphism ψ := by fun_prop) :
    finrank k (pull φ m ξ).sec = finrank k ξ.sec := by
  rw [sec_pull_eq ξ m ψ e e', finrank_composed fun f _ h => funext fun p => e' p ▸ h _]

theorem finrank_eq_finrank (h : ξ.HasMatrix Q) (h' : η.HasMatrix Q) (d : det Q ≠ 0) : finrank k ξ.sec = finrank k η.sec := by
  obtain ⟨b, e⟩ := HasMatrix.iff_mem.1 (h.div h')
  choose c q using fun j => zsmul_surjective d (b j)
  let a (l) := ∑ i, adj Q l i • c i
  refine .trans (finrank_of_cls ?_) (finrank_pull (φ := fun p j => p j + a j) (by fun_prop) (fun p j => p j - a j) (by simp) (by simp))
  rw [cls_pull, pull_eq_along _ (Mor.proj + fun j => Mor.const (a j)) (by intros; rfl), along_add h', ← pull_eq_along .id Mor.proj (by intros; rfl),
    ← pull_eq_along (.const a) (fun j => Mor.const (a j)) (by intros; rfl)]
  simp only [← map_smul, ← map_sum, a, smul_adj, q]
  simpa [eq_sub_iff_add_eq', Pic.ofPoint, eq_comm (b := ξ.cls)] using e

variable (k) in
private def defect (Q : Herm (Fin 2)) : ℤ := finrank k (Pic.L k Q).out.sec - 4 * det Q

private theorem eventually_det (R) : ∀ᶠ n : ℕ in atTop, det (n • 1 + R) ≠ 0 := by
  obtain ⟨a, b, θ, rfl⟩ := exists_herm R
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (-a), tendsto_natCast_atTop_atTop.eventually_gt_atTop (θ.norm - b)] with n h h'
  have := θ.norm_nonneg
  refine ne_of_gt ?_; simp [det]; nlinarith

private theorem defect_eq (b : Big k Q) (b' : Big k Q') (d : det Q ≠ 0) (d' : det Q' ≠ 0) (e : Q 0 1 = Q' 0 1) : defect k Q = defect k Q' := by
  obtain ⟨n, B, D⟩ := ((Ample.one.big k (-Q)).and (eventually_det (-Q))).exists
  have {N} (b : Big k N) (d : det N ≠ 0) (e : Q 0 1 = N 0 1) : defect k N = defect k (n • 1 + -Q) := by
    let c (i) := (2 * ((N i i).re + ((n • 1 + -Q) i i).re)).toNat
    have q (i) : Fintype.card (Fin (c i)) = 2 * ((N i i).re + ((n • 1 + -Q) i i).re) := by
      have := b.pos i; have := B.pos i; simp only [c, Fintype.card_fin]; omega
    have s : Fits k _ _ N _ := ⟨b, B, by simp [e], q 0, q 1⟩
    let z (i) : Fin (c i) ↪ M k := Fin.valEmbedding.trans (Infinite.natEmbedding _)
    have h := HasMatrix.of_cls (Pic.L k N).cls_out
    rw [defect, ← s.finrank_dual (z 0) (z 1) h, finrank_eq_finrank (s.hasMatrix _ _ h) (.of_cls (Pic.cls_out _)) D, defect]
  rw [this b d rfl, this b' d' e]

private theorem defect_diag {d : Fin 2 → ℤ} (b : Big k (diag d)) : defect k (diag d) = 0 := by
  obtain ⟨n, B⟩ := (Ample.one.big k (-diag d)).exists
  have pos (i) : 0 < d i := by simpa using b.pos i
  have s : Fits k (Fintype.card (Fin (2 * n))) (Fintype.card (Fin (2 * n))) _ _ := ⟨b, B, by simp, by simp, by simp⟩
  let z : Fin (2 * n) ↪ M k := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  let η (i) : LineBundle (M k) := (ofMap fun p => p) ^ d i
  have e (i) : (η i).deg = 2 * d i := by simp [η, mul_comm]
  have h := hasMatrix_box (e 0) (e 1)
  rw [defect, finrank_eq_finrank (.of_cls (Pic.cls_out _)) h (by simp [det, (pos _).ne']), ← finrank_composed (eq_zero_of_grid z z h s.lt s.lt'), ← s.inf_eq z z h,
    show _ ⊓ _ = tensor (composed z (η 0).sec) (composed z (η 1).sec) by ext; simp [rows, columns], finrank_tensor, Nat.cast_mul,
    finrank_values z (by simp [e, pos]) (by simpa [e] using s.lt), finrank_values z (by simp [e, pos]) (by simpa [e] using s.lt')]
  simp [e, det]; ring

theorem finrank_sec (h : ξ.HasMatrix Q) (b : Big k Q) (d : det Q ≠ 0) : finrank k ξ.sec = 4 * det Q := by
  rw [finrank_eq_finrank h (.of_cls (Pic.cls_out _)) d, ← sub_eq_zero, ← defect]
  obtain ⟨θ, e⟩ : ∃ θ, Q 0 1 = θ := ⟨_, rfl⟩
  let U : Herm (Fin 2) →+ Herm (Fin 2) := Herm.pull ![![1, θ], ![0, 1]]
  have du (N) : det (U N) = det N := by obtain ⟨a, b, c, rfl⟩ := exists_herm N; simp [det, U, pull_apply, Zsqrtd.norm_def]; ring
  have u {N} (d : det N ≠ 0) : defect k (U N) = defect k N := by
    rw [defect, finrank_eq_finrank (.of_cls (Pic.cls_out _)) ((HasMatrix.of_cls (Pic.L k N).cls_out).pull (φ := fun p => ![p 0 + θ • p 1, p 1]) (by fun_prop) 0
      ![![1, θ], ![0, 1]] (by simp [M.row])) (by rwa [← du] at d), du, finrank_pull _ (fun p => ![p 0 - θ • p 1, p 1]) (by simp [funext_iff]) (by simp [funext_iff]), defect]
  have this (R) : ∀ᶠ n : ℕ in atTop, Big k (n • 1 + R) ∧ Big k (U (n • 1 + R)) ∧ det (n • 1 + R) ≠ 0 := (Ample.one.big k R).and <| .and (by
    simpa only [map_add, map_nsmul] using (ample_of_det (Q := U 1) (by simp [U, pull_apply]) (by rw [du]; simp [det])).big k (U R)) (eventually_det R)
  obtain ⟨n, ⟨b₁, u₁, d₁⟩, b₂, u₂, d₂⟩ := ((this (herm 0 0 θ)).and (this (herm 1 0 0))).exists
  rw [defect_eq b b₁ d d₁ (by simpa), ← u d₁, defect_eq u₁ u₂ (by rwa [du]) (by rwa [du]) (by simp only [U, pull_apply]; simp; ring), u d₂]
  rw [show n • 1 + herm 1 0 0 = diag ![n + 1, n] from ext' (by simp)] at b₂ ⊢
  exact defect_diag b₂

end GaussianFoundations.Points.Construction.Fourier
