import Gln.GaussianModel.QuaternionForms.Position.Nahm.SphericalHarmonics
import Gln.GaussianModel.QuaternionForms.Position.Nahm.Eigenfunctions

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Module
open scoped ContDiff

variable {D C : Type} [TopologicalSpace C] [MeasurableSpace C] [Layered C] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Cylinder D C] {P : Profile D} {α β : ℝ → ℝ} {K : Set ℝ} {κ ε : ℝ}

theorem continuous_U {φ : C → ℝ} (a : Continuous α) (c : Continuous φ) (k : IsCompact K) (s : Supp K φ) (o : ∀ x ∈ K, ∀ y ∈ tsupport α, Off P (x - y)) :
    Continuous fun b => α (level b) * U P φ b := by
  simp only [U, ← integral_const_mul, ← continuousOn_univ]
  exact continuousOn_integral_of_compact_support (isCompact_level k) ((continuous_ker_mul a c k.isClosed s o).comp continuous_swap).continuousOn
    fun _ a _ n => by simp [s a n]

variable [Calculus C] [Solves D C] {S : End ℝ (El C)} {W : Submodule ℝ (El C)}

theorem Commutes.stable (h : Commutes S) (e : ε * ε = 1) (k : IsCompact K) (s : ∀ φ, Supp K (S φ)) (w : Stable W)
    (inj : ∀ φ ∈ W, S φ ∈ silent C ε P k → φ = 0) (μ : ℝ) : Stable (W ⊓ (casimir J).eigenspace μ) := by
  have := w.finite
  obtain ⟨n, b, κ, j⟩ := w.skew.exists_spins
  let Q : End ℝ W := b.constr ℝ fun i => (ε * κ i) • b i
  have q (i) : Q (b i) = (ε * κ i) • b i := b.constr_basis ..
  clear_value Q
  have sq : casimir w.op = Q * Q := b.ext fun i => by
    simp only [(j i).2, End.mul_apply, q, map_smul, smul_smul]; congr 1; linear_combination -κ i ^ 2 * e
  have r (φ : W) : R (S φ) - S (Q φ) ∈ silent C ε P k := by
    refine Submodule.span_le (p := (silent C ε P k).comap (R ∘ₗ S ∘ₗ W.subtype - S ∘ₗ W.subtype ∘ₗ Q)) |>.2 (range_subset_iff.2 fun i => ?_) (b.mem_span φ)
    change R (S (b i)) - S (Q (b i)) ∈ silent C ε P k
    have t : Supp K (R (S (b i)) - S (Q (b i)) : El C) := fun a n => by simp [s _ a n, (s _).R k a n]
    refine ⟨t, fun a m => ?_⟩
    obtain ⟨Λ, l⟩ := exists_linear k fun _ => far_off m
    have := homogeneous (κ := κ i) e k (s (b i)) (by linarith [(j i).1]) (h.spin (by simp [← w.coe_casimir, j])) m
    rw [l _ (s _), l _ ((s _).R k)] at this
    rw [l _ t]; simp [this, q]
  have c (i) := (w.skew.nahm_pole_commute_and_bracket Q (fun i => LinearMap.ext fun φ => Subtype.ext <| sub_eq_zero.1 <| inj _ (sub_mem (Subtype.prop _) (Subtype.prop _)) <| by
    convert sub_mem (J_silent (r φ) i) (r (w.op i φ)) using 1
    have := congr($(Calculus.nahmEquation i) (S φ))
    simp [h _ _] at this ⊢
    rw [← this]; abel) i).1
  refine ⟨inferInstance, fun i φ ⟨m, z⟩ => ⟨w.mem i φ m, End.mem_eigenspace_iff.2 ?_⟩⟩
  have : casimir w.op * w.op i = w.op i * casimir w.op := sq ▸ Commute.mul_left (c i) (c i)
  simpa [w.coe_casimir, End.mem_eigenspace_iff.1 z] using congr(($this ⟨φ, m⟩).1)

theorem total (e : ε * ε = 1) (cb : Cutoff β) {b : C} (m : level b ∈ far ε P (tsupport β)) {g : C → ℝ} (cg : Continuous g) (sg : HasCompactSupport g)
    (z : ∀ Y ∈ harm C, ∀ τ, mean (fun a => g a * Y a) τ = 0) : U P (fun a => β (level a) * g a) b = 0 := by
  obtain ⟨α, ca, ta, -, pa, -⟩ := exists_cutoff ((isOpen_far cb.compact).mem_nhds m)
  have o : ∀ x ∈ tsupport β, ∀ y ∈ tsupport α, Off P (x - y) := fun _ x _ y => far_off (ta y) x
  have kb := cb.continuous
  let κ (a b : C) := α (level b) * (ker P a b * β (level a))
  have l (f : C → ℝ) (b) : ∫ a, κ a b * f a ∂vol C = α (level b) * U P (fun a => β (level a) * f a) b := by
    simp only [κ, mul_assoc, integral_const_mul, U]
  have r (f : C → ℝ) (a) : ∫ b, κ a b * f b ∂vol C = β (level a) * U P.adj (fun b => α (level b) * f b) a := by
    rw [U, ← integral_const_mul]; congr with b
    by_cases x : β (level a) = 0; · simp [κ, x]
    by_cases y : α (level b) = 0; · simp [κ, y]
    simp only [κ, Cylinder.ker_adj (o _ (subset_closure x) _ (subset_closure y))]; ring
  obtain ⟨fin, tot⟩ := eigen (κ := κ) (vol C)
    (continuous_ker_mul (φ := fun a => β (level a)) ca.continuous (by fun_prop) isClosed_closure (fun _ => image_eq_zero_of_notMem_tsupport) o)
    (.intro ((isCompact_level cb.compact).prod (isCompact_level ca.compact)) fun z n => by
      rcases not_and_or.1 n with n | n <;> simp [uncurry, κ, image_eq_zero_of_notMem_tsupport n])
  suffices h : ∀ c f, IsEigen (vol C) κ c f → ∫ a, g a * f a ∂vol C = 0 by
    have := tot g cg sg h
    simp only [l] at this
    simpa [pa.ne'] using eq_zero_of_integral (continuous_U ca.continuous (by fun_prop) cb.compact (supp_level_mul β g) o)
      (hasCompactSupport_level ca.compact).mul_right this.le b
  intro c f i
  have c2 := ca.mul ca.smooth
  have t2 : (tsupport fun τ => α τ * α τ) ⊆ _ := tsupport_mul_subset_left.trans ta
  have eig (f) : IsEigen (vol C) κ c f ↔ Continuous f ∧
      ∀ a, f a = c * β (level a) * U P.adj (fun b => α (level b) * α (level b) * U P (fun a => β (level a) * f a) b) a := by
    simp only [IsEigen, l, r, mul_assoc]
  obtain ⟨f, rfl⟩ : ∃ g : El C, ⇑g = f := by
    obtain ⟨k, v⟩ := (eig f).1 i
    have o : ∀ x ∈ tsupport β, ∀ y ∈ tsupport fun τ => α τ * α τ, Off P (x - y) := fun _ x _ y => far_off (t2 y) x
    refine Solves.regular (D := D) {f, fun a => β (level a) * f a, fun b => α (level b) * α (level b) * U P (fun a => β (level a) * f a) b} ?_ f (.inl rfl)
    rintro _ (rfl | rfl | rfl)
    · exact ⟨k, _, .inr (.inr rfl), P.adj, fun τ => c * β τ, _, contDiff_const.mul cb.smooth, c2.compact, supp_level_mul (fun τ => α τ * α τ) _,
        fun _ x _ y => (o _ (tsupport_mul_subset_right y) _ x).adj, v⟩
    · exact ⟨by fun_prop, _, .inr (.inr rfl), P.adj, fun τ => β τ * (c * β τ), _, cb.smooth.mul (contDiff_const.mul cb.smooth), c2.compact,
        supp_level_mul (fun τ => α τ * α τ) _, fun _ x _ y => (o _ (tsupport_mul_subset_left y) _ x).adj, fun a => by rw [mul_assoc, ← v]⟩
    · exact ⟨continuous_U c2.continuous (by fun_prop) cb.compact (supp_level_mul β f) o, _, .inr (.inl rfl), P, _, _, c2.smooth, cb.compact,
        supp_level_mul β f, o, fun _ => rfl⟩
  let S : End ℝ (El C) := .mulLeft ℝ (rad C β)
  have hs : Commutes S := fun _ _ => by simp [S]
  have vs (φ) : ⇑(S φ) = fun a => β (level a) * φ a := by ext; simp [S, rad_apply cb.smooth]
  have s (φ) : Supp (tsupport β) (S φ) := vs φ ▸ supp_level_mul β φ
  obtain ⟨A, ha, va, -⟩ := hs.pot e cb.compact s c2.smooth t2
  obtain ⟨T, ht, vt, -⟩ := ha.pot (α := fun τ => c * β τ) (by simpa using e) c2.compact (fun φ => va φ ▸ supp_level_mul (fun τ => α τ * α τ) _)
    (contDiff_const.mul cb.smooth) (tsupport_mul_subset_right.trans (far_adj t2))
  have mem (φ : El C) : φ ∈ LinearMap.eqLocus 1 T ↔ ∀ a, φ a = c * β (level a) * U P.adj (fun b => α (level b) * α (level b) * U P (S φ) b) a := by
    simp [El.ext_iff, vt, va]
  have w : Stable (LinearMap.eqLocus 1 T) := by
    obtain ⟨V, _, v⟩ := fin c
    refine ⟨.of_injective (Calculus.ev.toLinearMap.restrict (q := V) fun φ m => v _ ((eig φ).2 ⟨El.continuous _, vs φ ▸ (mem φ).1 m⟩))
      fun _ _ e => Subtype.ext (Calculus.injective (congrArg Subtype.val e)), fun i φ m => ?_⟩
    have : φ = T φ := m
    simp [← ht i φ, ← this]
  have int (φ : El C) : Integrable (fun a => g a * φ a) (vol C) := (cg.mul (El.continuous φ)).integrable_of_hasCompactSupport sg.mul_right
  let Λ : El C →ₗ[ℝ] ℝ := ⟨⟨fun φ => ∫ a, g a * φ a ∂vol C, fun φ ψ => by simp [mul_add, integral_add (int φ) (int ψ)]⟩,
    fun c φ => by simp [mul_left_comm _ c, integral_const_mul]⟩
  refine w.le (N := Λ.ker) (fun φ m κ p sp => ?_) ((mem f).2 (vs f ▸ ((eig f).1 i).2))
  have st := hs.stable (P := P) e cb.compact s w (fun φ m j => El.ext fun a => by
    have this (b : C) : α (level b) * α (level b) * U P (S φ) b = 0 := by
      by_cases y : α (level b) = 0; exacts [by simp [y], by simp [j.2 b (ta (subset_closure y))]]
    rw [(mem φ).1 m a]; simp only [this]; simp [U]) (κ ^ 2)
  obtain ⟨Y, y, v⟩ := hs.extend (κ := κ) (φ := φ) e cb.compact s (by linarith) st (fun _ m => End.mem_eigenspace_iff.1 m.2)
    ⟨m, End.mem_eigenspace_iff.2 sp⟩ c2 t2
  have := integral_level_mul (f := fun a => g a * Y a) (by fun_prop) (cb.mul (α := fun τ => c * Real.exp (-(ε * κ * τ))) (by fun_prop))
  simp only [z Y y, mul_zero, integral_zero] at this
  refine Eq.trans (integral_congr_ae (.of_forall fun a => ?_)) this
  simp only [(mem φ).1 m a]
  by_cases x : β (level a) = 0; · simp [x]
  rw [v a (subset_closure x), Real.exp_neg]; field_simp

end QuaternionForms.Position
