import Gln.GaussianModel.Varieties.CycleClasses.PairingInvariance
import Gln.GaussianModel.Varieties.CycleClasses.Windows

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

noncomputable section

namespace GaussianVarieties.Class
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function Family TensorProduct
open Omega (rows cross extend IsWindow)
open Fintype (card)

variable {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} {γ : Germs F R}

variable [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [γ.HasSections] {a₀ : ℕ}

theorem negligible {K : Type} [Fintype K] {α : K → Type} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] {c : K → ℝ} {W : ∀ k, Problem S F (α k)}
    (r : ∀ k, γ.RegularFrom a₀ (W k)) (h : ∀ y, Λ.dot y (∑ k, c k • γ.cl (S.var Qbar) (W k)) = 0) : γ.Negligible c W := by
  refine ((eventually_block S γ).mono fun a H => (H.mono fun l H => ?_).frequently).frequently
  obtain ⟨B⟩ := H (Prod.snd : Thick × ℕ → ℕ) (·.1) (·.1.2)
  obtain ⟨n, le, y, gauge, dies, line⟩ := B.kernel.exists_testFamily_kernel
  obtain ⟨G, lost⟩ := exists_lost _ gauge dies line a₀
  refine Eventually.frequently (((tendsto_atTop_add_const_right _ (-n) tendsto_natCast_atTop_atTop).eventually ((eventually_ge_atTop (G + a₀ : ℤ)).and
    (eventually_all.2 fun k => (follows_of_regularFrom (X := S.var Qbar) (r k)).hasClass (eventually_atTop.2 ⟨_, (r k).defect⟩)))).mono fun g ⟨big, has⟩ d _ len m => ?_)
  obtain ⟨δ, e⟩ := exists_steps a g m
  erw [← e, len]
  refine (eventually_ge_atTop n.toNat).mono fun b hb u v disj => ⟨b + n.toNat, fun t ε pos => ?_⟩
  refine (exists_of_seq (γ := γ) (T := Window S γ t (b + n.toNat)) (fun _ x => x.η) (p := fun i x =>
    |(∑ k, c k * rdim R (cross (extend (Pairing.copies Qbar R u v disj).left (x.A b)) (γ.smoothed (W k) (Pairing.copies Qbar R u v disj).right (steps a g δ l) i).val)) /
      (card x.κ * S.volume (γ.n i) ^ (l + 1 + 1))| ≤ ε) fun x small => ?_).imp fun η H => ⟨H.1, H.2.mono fun i k κ _ A w => ?_⟩
  swap
  · obtain _ | _ := isEmpty_or_nonempty κ
    · simp [fun A : Submodule R (_ → κ → R ⊗[Qbar] S.Ring) => show rdim R A = 0 by simp [rdim]]
    have p := mul_pos (Nat.cast_pos.2 (Fintype.card_pos (α := κ))) (pow_pos (γ.volume_pos S i) (l + 1 + 1))
    rw [length_steps, ← div_le_iff₀ p, ← abs_of_pos p, ← abs_div]
    exact k ⟨A, η, w⟩ (abs_of_pos H.1).le
  obtain ⟨M, _, p, hP, hw, hA, real⟩ := exists_realises_rows_inf_eq (n := n) x small (by omega) (b := b) (P := .copies Qbar R u v disj) (ClassSpace.box_copies disj.symm)
  have this (k) : Tendsto (fun i => rdim R (cross (extend p.P.left ((x i).A b)) (γ.smoothed (W k) p.P.right (steps a g δ l) i).val) /
      (card (x i).κ * S.volume (γ.n i) ^ (l + 1 + 1))) γ.filter (𝓝 (Λ.dot (ray _ γ n * y (δ, p) * ray _ γ (g + -n)) (γ.cl _ (W k)))) := by
    have := (((nul_times_abs_iff_tendsto fun i => mul_pos (pow_pos (γ.volAt_pos S i) _) (p.pos i)).1 (Block.near_cross (δ := fun _ => δ) ⟨B.comap (δ, ·), fun i => B.left (δ, i),
      fun i => B.right (δ, i)⟩ (r k) p le (g := g) (by omega) hA real)).add ((gauge (δ, p)).tendsto ((follows_of_regularFrom (r k)).mono (j := g + -n) (by omega)).small)).add
        ((has k).tendsto (computes_coord (Λ.dot (ray _ γ n * y (δ, p))).1))
    rw [lost (δ, p) ⟨_, r k⟩ _ (by omega), zero_add, zero_add] at this
    convert this using 2 with i
    · simp only [twist_eq, ← add_smul, add_add_neg_cancel'_right, hw, S.cast_volume, Pi.one_apply]
      exact show _ / (_ * S.volAt (γ.n i) ^ _) = (_ - pair p.P (B.kernel.cx (δ, i)) _ _) / _ / _ + _ + _ by ring
    · simp [Λ.dot_def, mul_assoc]
  have := (tendsto_finsetSum .univ fun k _ => (this k).const_mul (c k)).abs
  simp only [map_sum, map_smul, smul_eq_mul] at h
  simp only [h, abs_zero, ← mul_div_assoc, ← Finset.sum_div] at this
  exact hP ▸ this.eventually_le_const pos

end GaussianVarieties.Class
