import Gln.GaussianModel.MaassForms.Subsystems.Compactness.Subsystems
import Gln.GaussianModel.MaassForms.RichFields.Cancellation
namespace Maass.Ladder.Compact
open GaussianFoundations GaussianFoundations.Galois Lin.Sub
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {ι κ : Type} [Finite ι] [Finite κ] {Λ : ℝ}

theorem excess_image_eq_excess_preimage₂ (f : Ω.Map ι κ) (N K) : exc (f.image N) K = exc N (f.preimage K) := by
  refine le_antisymm (le_trans ?_ (f.excess_image_le₄ _ _)) (le_trans ?_ (f.excess_preimage_le₄ _ _))
  · gcongr; exact f.gc.l_u_le _
  · gcongr; exact f.gc.le_u_l _

theorem unnormalisedHull_image {f : Ω.Map ι κ} (h : k.toClass.HasMap f) (l : 0 ≤ Λ) (N A) : rawHull k Λ (f.image N) A = rawHull k Λ N (f.preimage A) := by
  refine le_antisymm (le_rawHull fun K c => ?_) (le_rawHull fun K c => ?_)
  · grw [rawHull_le l (h.image c), f.excess_image_le₄, excess_image_eq_excess_preimage₂]
  · grw [rawHull_le l (h.preimage c), f.excess_preimage_le₄, excess_image_eq_excess_preimage₂]

theorem rawHull_pow (l : 0 ≤ Λ) (N A : Ω.Sub Unit) (n : ℕ) : rawHull k Λ (N.pow (Fin n)) (A.pow (Fin n)) = n * rawHull k Λ N A := by
  apply le_antisymm
  · rw [rawHull.eq_1 k Λ N, Real.mul_iInf_of_nonneg n.cast_nonneg]
    have : Nonempty {K : Ω.Sub Unit // k K} := ⟨⊤, by simp⟩
    refine le_ciInf fun K => (rawHull_le l (k.toClass.pow K.2)).trans (le_of_eq ?_)
    simp only [exc, ← pow_sup, rk_pow, Nat.card_fin]; ring
  induction n with
  | zero => simpa using unnormalisedHull_nonneg l
  | succ n ih =>
    refine le_rawHull fun K c => ?_
    let f : Ω.Map (Fin (n + 1)) (Fin n) := .ofMat (.pull Fin.succ)
    let g : Ω.Map (Fin (n + 1)) Unit := .ofMat (.pull fun _ => 0)
    have mf : k.toClass.HasMap f := .ofMat _
    have mg : k.toClass.HasMap g := .ofMat _
    have z : k f.ker := mf.preimage (by simp)
    grw [← rawHull_le l c, ← unnormalisedHull_inf_add_quot z l, Nat.cast_succ, add_mul, one_mul, add_comm, ih]
    refine add_le_add (le_trans ?_ ((unnormalisedHull_image mg l _ A).trans_le (unnormalisedHull_mono l le_rfl le_rfl ?_)))
      (le_trans ?_ ((unnormalisedHull_image mf l _ (A.pow _)).trans_le (unnormalisedHull_mono l le_rfl le_rfl (sup_le ?_ (f.preimage_mono bot_le)))))
    · refine unnormalisedHull_mono l le_rfl (fun x m => Lin.Map.mem_image.2 ⟨Fin.cons (x ()) 0, ?_, by simp [g]⟩) le_rfl
      simpa [f, Fin.forall_fin_succ] using And.intro m (rfl : (fun _ : Fin n => (0 : Ω.M)) = 0)
    · intro x m; simp_all [g]
    · refine unnormalisedHull_mono l le_rfl (fun x m => Lin.Map.mem_image.2 ⟨Fin.cons 0 x, ?_, by simp [f]⟩) le_rfl
      simpa [Fin.forall_fin_succ] using mem_pow.1 m
    · intro x m; simp_all [f]

variable [Complete Ω] {S : Set Site} {E' E N A : Ω.Sub Unit} {P Q : Sys Ω}

theorem rawHull_down (r : k.Rich) {c : Cancel S E' E} (h : c.In k.toClass) (e : k E') (l : 0 ≤ Λ) (n : k N) (hi : N ≤ E) (lo : E' ≤ A)
    (o : On c.newᶜ N) (o' : On c.newᶜ A) : rawHull k Λ (c.down N) (c.down A) = rawHull k Λ N A / (rk E - rk E') := by
  have d (X : Ω.Sub Unit) : c.down X = c.ψ.preimage ((X ⊔ E').pow _) := by ext y; simp only [c.mem_down, Lin.Map.mem_preimage, mem_pow, pow_unit]
  have z : k (E'.pow (Fin c.n)) := k.toClass.pow e
  have q := c.on_Q
  have b := c.off_new c.on_bot
  have : (E' ⊔ E ⊓ c.Q) ⊓ (N ⊔ E') = N ⊓ c.Q ⊔ E' := by
    rw [sup_inf_assoc_of_le _ le_sup_right, inf_right_comm, inf_eq_right.2 (sup_le hi c.le), Indep.sup_inf (by sites) (by sites)]
    order
  rw [d A, ← unnormalisedHull_image h.1 l, sup_eq_left.2 lo, ← unnormalisedHull_sup_of_le z l (pow_mono lo), d, Lin.Map.image_preimage, sup_comm,
    ← sup_inf_assoc_of_le _ (pow_mono le_sup_right), sup_comm, c.range, ← pow_inf, this, rawHull_pow l, unnormalisedHull_sup_of_le e l lo,
    unnormalisedHull_inf_const r l n h.2 o o' (by simpa), eq_div_iff c.pos.ne']
  linear_combination rawHull k Λ N A * c.scale

theorem Within.exists_shrink (h : Within P (sys ⊤ A * Q)) (r : k.Rich) (p : k P.source) (q : Q.Over k k) :
    ∃ K, k K ∧ exc K A * Q.rank = P.rank ∧ ∀ M : Sys Ω, M.Over k ⊤ → ∀ Λ, 0 ≤ Λ → (sys K A * M).hull k Λ = (P * M).hull k Λ := by
  obtain ⟨R, cR, a⟩ := exists_on A
  obtain ⟨E, G, S, cS, d, oE, oG, rfl⟩ := Q.exists_off cR
  obtain ⟨kE, kG, pos⟩ := Sys.over_sys.1 q
  rw [sys_mul_of_disjoint d (by simp) a oE oG, top_inf_eq] at h
  obtain ⟨K, B, le, e, rfl⟩ := h.exists_eq
  replace p : k K := by obtain ⟨g, n, -⟩ := Sys.exists_perm K B; simpa [n] using p
  replace e : K ⊓ B = K ⊓ (A ⊔ E ⊓ G) := by
    rw [e, ← inf_eq_left.2 le, inf_assoc, inf_assoc, ← top_inf_eq E, kernel_inf_sup (S := R) (by simp) a (by sites) (by sites),
      kernel_inf_sup (S := R) (by simp) a (by sites) (by sites)]
    simp
  obtain ⟨T, cT, oK, oB⟩ := Sys.exists_sites K B
  have kI := k.inf kE kG
  obtain ⟨c, m, new⟩ := r.exists_cancel (le_baseConstantPart (k := k) kI) kE (inf_le_left.lt_of_ne fun h => by simp [excess_eq_rank_sub_rank_inf₂, h] at pos) cS (by sites) oE (cR.union cT)
  have dA : c.down (A ⊔ E ⊓ G) = A := by simpa using (c.down_sup_kernel A).trans (c.down_off (by sites))
  have rank : exc (c.down K) A = exc K B / (rk E - rk (E ⊓ G)) := by
    conv_lhs => rw [← dA, c.excess_down (by sites) (by sites)]
    simp [inf_eq_left.2 le, excess_eq_rank_sub_rank_inf₂, e]
  have := c.pos
  refine ⟨c.down K, m.down kI p, by simp only [Sys.rank_sys, rank, excess_eq_rank_sub_rank_inf₂ E]; field_simp, fun M o Λ l => ?_⟩
  obtain ⟨N', A', U, -, dU, n', a', rfl⟩ := M.exists_off (((cR.union cS).union cT).union c.countable)
  have kN := (Sys.over_sys.1 o).1
  have dK : c.down (K ⊓ N') = c.down K ⊓ N' := by
    rw [← c.down_sup_kernel K, ← c.down_inf_off (by sites) le_sup_right, ← c.down_sup_kernel, eq_comm, ← c.down_sup_kernel, pow_unit,
      Indep.sup_inf (by sites) (by sites), sup_assoc, sup_eq_right.2 (inf_le_left : E ⊓ G ⊓ N' ≤ _)]
  have dB : c.down (A ⊔ E ⊓ G ⊔ A') = A ⊔ A' := by
    simpa [sup_right_comm] using (c.down_sup_kernel (A ⊔ A')).trans (c.down_off (by sites))
  rw [sys_mul (S := Uᶜ) (by sites) (by sites) (by simpa) (by simpa), sys_mul (S := Uᶜ) (by sites) (by sites) (by simpa) (by simpa), Sys.hull_sys, Sys.hull_sys,
    excess_inf_sup_of_on_compl₂ (S := Uᶜ) (by sites) (by sites) (by simpa) (by simpa), excess_inf_sup_of_on_compl₂ (S := Uᶜ) (by sites) (by sites) (by simpa) (by simpa), ← dK, ← dB,
    rawHull_down r m kI l (k.inf p kN) (inf_le_of_left_le le) (le_sup_of_le_left le_sup_right) (by sites) (by sites), rank,
    unnormalisedHull_congr (A' := B ⊔ A') (k.inf p kN) l]
  · field_simp
  rw [kernel_inf_sup (S := Uᶜ) (by sites) (by sites) (by simpa) (by simpa), kernel_inf_sup (S := Uᶜ) (by sites) (by sites) (by simpa) (by simpa), e]
end Maass.Ladder.Compact
