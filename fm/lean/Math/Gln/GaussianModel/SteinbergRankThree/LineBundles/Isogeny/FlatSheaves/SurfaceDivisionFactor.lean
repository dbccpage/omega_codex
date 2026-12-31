import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.LineCovers
namespace SteinbergRankThree.Isogeny.Layers.IsFlat
open scoped UpperHalfPlane
variable {S M α : Type} [Ring S] [Algebra ℂ S] [HasDim S] [AddCommGroup M] [Module S M] [Module ℂ M] [IsScalarTower ℂ S M] {d : ℤ} {a c : ℂ}
  {Φ : ℂ → ℂ → M} {B : Submodule S (ℂ → M)} [FinDim B] {τ : ℍ} {Γ : Line S M} (h : IsFlat τ Γ)
include h

theorem strict [Strict S M] (d : ℤ) (c : ℂ) : Strict S ((ℂ → M) ⧸ Γ d c) := by
  suffices ∃ P : Module.End S (ℂ → M), Γ d c = P.ker from
    have ⟨P, e⟩ := this; .of_injective _ (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ P e))
  obtain l | l := le_total d 0
  · exact ⟨1, eq_bot_iff.2 fun _ m => h.eq_zero_of_nonpos m l⟩
  obtain ⟨y, ap, -⟩ := exists_apart τ (Fin d.toNat) Set.countable_empty
  refine ⟨1 - .pi fun z => ∑ j, Γ.lag τ c y j z ∘ₗ .proj (y j), Submodule.ext fun φ => ⟨fun m => ?_, fun m => ?_⟩⟩
  · exact funext fun z => by simpa [sub_eq_zero] using h.eq_sum_lagrangeBasis m ap (by simpa) z
  · convert h.sum_lagrange_mem c y (φ ∘ y) with z
    · simpa
    · simpa [sub_eq_zero] using congrFun m z

variable (B) in
theorem mul_realDim_plane_le (d : ℕ) (a c : ℂ) : d * realDim (plane (Γ 1 a) B) ≤ realDim (plane (Γ d c) B) := by
  have := h.finDim_plane B
  obtain ⟨b, p⟩ := exists_notMem_of_countable (countable_periods τ)
  induction d with
  | zero => simp
  | succ d k =>
    push_cast
    rw [← realDim_map_add_realDim_inf_ker (.proj 0) (plane (Γ (d + 1) c) B), add_one_mul, add_comm]
    refine add_le_add ?_ (k.trans (realDim_le_of_injOn (.pi fun y => sigma τ y • .proj y)
      (fun Φ m => ⟨by rw [← add_zero c]; exact h.plane_mul (sigma_mem τ) m, by simp⟩) fun Φ m e => ?_))
    · rw [h.realDim_plane_twist_eq B 1 a (c - d * b)]
      refine realDim_le_of_injOn (sigma τ b ^ d • .proj 0) (fun Φ m => ⟨fun y => sigma τ (y + b) ^ d • Φ y, ?_, by simp⟩) fun Φ m e =>
        h.plane_eq_zero m (y := fun _ : Unit => 0) Subsingleton.pairwise le_rfl (by simpa [sigma_ne_zero p] using e)
      simpa [add_comm] using h.plane_mul (Sec.pow (sigma_add_mem τ b) d) m
    · obtain ⟨y, ap, p⟩ := exists_apart τ (Fin d) (countable_periods τ)
      exact h.plane_eq_zero m ap (by simp) fun i => by simpa [sigma_ne_zero (p i)] using congrFun e (y i)

variable [Strict S ((ℂ → M) ⧸ B)]

theorem mem_of_forall (m : ∀ z, (Φ · z) ∈ Γ d c) (k : ∀ y, y - a ∉ periods τ → Φ y ∈ B) : Φ a ∈ B := by
  let D := S ∙ B.mkQ (Φ a)
  have : FinDim D := .of_fg (Submodule.fg_span_singleton _)
  suffices realDim D = 0 by simpa [D] using realDim_eq_zero_iff₂.1 this
  suffices ∀ n : ℕ, n * realDim D ≤ (d + 2).toNat * realDim B from (realDim_nonneg D).antisymm' <| not_lt.1 fun p =>
    have ⟨n, l⟩ := exists_lt_nsmul p ((d + 2).toNat * realDim B); (this n).not_gt (nsmul_eq_mul n (realDim D) ▸ l)
  intro n
  obtain ⟨y, ap, -⟩ := exists_apart τ (Fin n) Set.countable_empty
  obtain ⟨x, ap', p⟩ := exists_apart τ (Fin (d + 2).toNat) (Set.countable_iUnion fun i => (countable_periods τ).preimage (sub_left_injective (b := y i)))
  choose g q e using fun i => Sec.exists_eq_one τ le_rfl (-(c + d * (a - y i))) (y i)
  let Ψ (i z) := g i z • Φ (z + (a - y i))
  have u (i z) (o : z - y i ∉ periods τ) : Ψ i z ∈ B := B.smul_of_tower_mem _ (k _ (by convert o using 2; ring))
  have v : .span S (.range Ψ) ≤ plane (Γ (d + 2) 0) ⊤ := Submodule.span_le.2 <| Set.range_subset_iff.2 fun i =>
    ⟨fun z => Line.cast (h.mul (q i) (h.shift (m z) (a - y i))) rfl (add_neg_cancel _), by simp⟩
  have : FinDim (.span S (.range Ψ)) := .of_fg (Submodule.fg_span (Set.finite_range _))
  calc _ = realDim (.pi .univ fun _ : Fin n => D) := by simp [realDim_pi]
    _ ≤ realDim ((Submodule.span S (.range Ψ)).map (.pi fun i => B.mkQ ∘ₗ .proj (y i))) := realDim_mono ?_
    _ ≤ realDim ((Submodule.span S (.range Ψ)).map (.funLeft S _ x)) :=
      realDim_map_le_realDim_map fun _ m z => by rw [h.plane_eq_zero (v m) ap' (by simp) (congrFun z), map_zero]
    _ ≤ realDim (.pi .univ fun _ => B) := realDim_mono <| (Submodule.map_span_le ..).2 <| Set.forall_mem_range.2 fun i j _ =>
      u i _ fun o => p j (Set.mem_iUnion.2 ⟨i, o⟩)
    _ = _ := by simp [realDim_pi]
  rw [← Submodule.iSup_map_single]
  refine iSup_le fun i => (Submodule.map_span_le ..).2 ?_
  rintro _ rfl
  refine ⟨Ψ i, Submodule.subset_span ⟨i, rfl⟩, funext fun j => ?_⟩
  obtain rfl | o := eq_or_ne j i
  · simp [Ψ, e]
  · simpa [o] using u i _ (ap o)

theorem plane_factor (m : Φ ∈ plane (Γ d c) B) (z : Φ a = 0) : ∃ Ψ ∈ plane (Γ (d - 1) (c + a)) B, ∀ y, Φ y = sigma τ (y - a) • Ψ y := by
  choose Ψ k e using fun x => h.exists_factor (m.1 x) (congrFun z x)
  replace e (y) : Φ y = sigma τ (y - a) • flip Ψ y := funext (e · y)
  have o (y) (p : y - a ∉ periods τ) : flip Ψ y ∈ B := by simpa [e, sigma_ne_zero p] using B.smul_of_tower_mem (sigma τ (y - a))⁻¹ (m.2 y)
  exact ⟨flip Ψ, ⟨k, fun y => (em _).elim (fun p => h.mem_of_forall (Φ := flip Ψ) k fun x q => o x fun r => q (by simpa using sub_mem r p)) (o y)⟩, e⟩

theorem plane_eq_zero_of_bot [Fintype α] {y : α → ℂ} (m : Φ ∈ plane (Γ d c) B) (ap : Apart τ y) (z : ∀ i, Φ (y i) = 0)
    (b : ∀ c, plane (Γ (d - Fintype.card α) c) B = ⊥) : Φ = 0 := by
  suffices ∀ s : Finset α, ∃ c, ∃ Ψ ∈ plane (Γ (d - s.card) c) B, ∀ x, Φ x = (∏ i ∈ s, sigma τ (x - y i)) • Ψ x from
    funext (by simpa [b] using this .univ)
  refine Finset.cons_induction ⟨c, Φ, by simpa⟩ fun i s n ⟨c, Ψ, m, e⟩ => ?_
  have p : ∏ j ∈ s, sigma τ (y i - y j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j m => sigma_ne_zero (ap (by grind))
  obtain ⟨X, m, k⟩ := h.plane_factor m (a := y i) (by simpa [e, p] using z i)
  exact ⟨c + y i, X, by simpa [sub_sub] using m, by simp [e, k, smul_smul, mul_comm]⟩

variable (B) in
theorem realDim_plane_add_le (d : ℤ) (n : ℕ) (c : ℂ) : realDim (plane (Γ (d + n) c) B) ≤ realDim (plane (Γ d c) B) + n * realDim B := by
  have := h.finDim_plane B
  have k (d) : realDim (plane (Γ (d + 1) c) B) ≤ realDim B + realDim (plane (Γ d c) B) := by
    rw [← realDim_map_add_realDim_inf_ker (.proj 0)]
    refine add_le_add (realDim_mono (Submodule.map_le_iff_le_comap.2 fun _ m => m.2 0))
      ((realDim_mono fun Φ m => ?_).trans (realDim_map_le (.pi fun y => sigma τ y • .proj y) _))
    obtain ⟨Ψ, k, e⟩ := h.plane_factor m.1 m.2
    exact ⟨Ψ, by simpa using k, funext (by simp [e])⟩
  induction n with
  | zero => simp
  | succ n i => push_cast; rw [← add_assoc]; linarith [k (d + n)]
