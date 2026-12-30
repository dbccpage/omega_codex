import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.GaloisSpanStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.LatticeDoubleDual

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix CoreAux
open MumfordTateComplexity (zq)

theorem core : MumfordTateComplexity.C0 → MumfordTateComplexity.E2 → MumfordTateComplexity.E3 → MumfordTateComplexity.E4 → GaloisSpanPolynomialGenerators := by
  intro c0 e2 e3 e4 ι _ _
  obtain ⟨c₃, e3⟩ := e3 ι
  obtain ⟨c₄, e4⟩ := e4 ι
  refine ⟨c₃ + c₄, fun E j θ k η X R _ th dom std hX hj ex one cong dvd mul comm => ?_⟩
  obtain ⟨C, env⟩ := e2 ι E j th.pol
  obtain ⟨pr, e, he, mem, fix, adj, small, -, near⟩ := e4 E j X C th.pol std hX hj env
  let U : ℕ → Set (Matrix ι ι ℤ) := fun N => {u | ∃ σ : {σ // Fix k σ}, R σ.1 N u}
  let O := fun N => AddSubgroup.closure (U N)
  have f1 : Fix k 1 := fun _ _ => rfl
  have add {σ} {N : ℕ} {u} (m) (hN : 0 < N) (h : R σ N u) : R σ N (u + N • m) :=
    cong σ N u _ hN h fun a b => ⟨-m a b, by rw [sub_add_cancel_left, Matrix.neg_apply, Matrix.smul_apply, nsmul_eq_mul, mul_neg]⟩
  have O1 (N) : 1 ∈ O N := AddSubgroup.subset_closure ⟨⟨1, f1⟩, one N⟩
  have ON {N} (hN : 0 < N) (z) : N • z ∈ O N := by
    have : 1 + N • z ∈ O N := AddSubgroup.subset_closure ⟨⟨1, f1⟩, add z hN (one N)⟩
    simpa using sub_mem this (O1 N)
  have nr {N} (hN : 0 < N) (u) (hu : u ∈ U (e * N)) : ∃ m : Matrix ι ι ℤ, pr (toRat u) = toRat (u + N • m) := by
    obtain ⟨σ, h⟩ := hu
    obtain ⟨m, hm⟩ := near N u (by exact_mod_cast comm σ.1 _ u σ.2 (Nat.mul_pos he hN) h)
    exact ⟨m, by rwa [natCast_zsmul] at hm⟩
  have prO {N} (hN : 0 < N) (a) (ha : a ∈ O (e * N)) : ∃ a' ∈ O N, pr (toRat a) = toRat a' := by
    induction ha using AddSubgroup.closure_induction with
    | mem u hu =>
      obtain ⟨m, hm⟩ := nr hN u hu
      obtain ⟨σ, h⟩ := hu
      exact ⟨_, AddSubgroup.subset_closure ⟨σ, add m hN (dvd _ _ _ _ (Nat.mul_pos he hN) (Dvd.intro_left _ rfl) h)⟩, hm⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', m, hx⟩ := hx
      obtain ⟨y', m', hy⟩ := hy
      exact ⟨_, add_mem m m', by rw [map_add, map_add, hx, hy, map_add]⟩
    | neg x _ hx =>
      obtain ⟨x', m, hx⟩ := hx
      exact ⟨_, neg_mem m, by rw [map_neg, map_neg, hx, map_neg]⟩
  have EE : zq E * zq E = -1 := by
    change toRat E * toRat E = -1
    rw [← map_mul, std.1, map_neg, map_one]
  have key (N) (hN : 0 < N) : ∃ δ : ℕ, (δ : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c₃ ∧ 0 < δ ∧
      ∀ z, ∃ a ∈ O N, toRat a = (δ : ℚ) • pr (toRat z) := by
    have p := Nat.mul_pos he hN
    obtain ⟨δ, pos, le, h⟩ := e3 E j θ k η X C (O (e * N)) _ th dom std hX hj env p (ON p) (O1 _) fun σ hσ N₁ h₁ => by
      obtain ⟨u, c, r⟩ := ex σ _ hσ (Nat.mul_pos h₁ p)
      refine ⟨u, (c0 ι E θ σ u N₁ h₁).1 _ p c, fun a ha => ?_⟩
      have r' := dvd _ _ _ _ (Nat.mul_pos h₁ p) (Dvd.intro_left _ rfl) r
      induction ha using AddSubgroup.closure_induction with
      | mem v hv =>
        obtain ⟨τ, h⟩ := hv
        exact AddSubgroup.subset_closure ⟨⟨σ * τ.1, fun a ha => (congrArg σ (τ.2 a ha)).trans (hσ a ha)⟩, mul _ _ _ _ _ r' h⟩
      | zero => rw [mul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | neg x _ hx => rw [mul_neg]; exact neg_mem hx
    refine ⟨δ, le, pos, fun z => bidual _ hN (ON hN) _ fun B hB => ?_⟩
    have w : (-(B * zq E))ᵀᵀ * zq E = B := by rw [transpose_transpose, neg_mul, mul_assoc, EE, mul_neg, mul_one, neg_neg]
    obtain ⟨t, ht⟩ := h _ (mem (-(B * zq E))ᵀ) _ (mem (toRat z))
      (fun a ha => by
        obtain ⟨a', m, ea⟩ := prO hN a ha
        rw [adj, w, show zq a = toRat a from rfl, ea]
        exact hB a' m)
      fun a ha => by
        obtain ⟨a', m, ea⟩ := prO hN a ha
        rw [adj, show zq a = toRat a from rfl, ea]
        refine ⟨(zᵀ * E * a').trace, ?_⟩
        have : (toRat z)ᵀ * zq E * toRat a' = toRat (zᵀ * E * a') := by rw [map_mul, map_mul]; rfl
        rw [this]
        simp [trace, toRat]
    rw [adj, w, fix _ (mem _)] at ht
    exact ⟨t, by rw [Matrix.mul_smul, trace_smul, smul_eq_mul, ht]⟩
  obtain ⟨δ, le, h⟩ := exists_forall key fun δ N N' p d q => ⟨q.1, fun z => (q.2 z).imp fun a ha =>
    ⟨AddSubgroup.closure_mono (fun u hu => hu.imp fun σ r => dvd _ _ _ _ p d r) ha.1, ha.2⟩⟩
  have δ0 : (δ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (h 1 one_pos).1.ne'
  choose c _ hc using fun p : ι × ι => (h 1 one_pos).2 (single p.1 p.2 1)
  have sp (x) : x ∈ Submodule.span ℚ (Set.range fun i => intMat ℚ (c i)) ↔ x ∈ C := by
    refine ⟨fun hx => (Submodule.span_le (p := Subalgebra.toSubmodule C)).2 ?_ hx, fun hx => ?_⟩
    · rintro _ ⟨p, rfl⟩
      change toRat (c p) ∈ C
      rw [hc]
      exact C.smul_mem (mem _) _
    · rw [← fix x hx, eq_sum x, map_sum]
      refine sum_mem fun p _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ δ0).1 (Submodule.subset_span ⟨p, ?_⟩))
      rw [← cast_single]
      exact hc p
  refine ⟨c, fun p a b => ?_, ⟨fun N p hN => ?_, fun x hx hy => env.nd x ((sp x).1 hx) fun y m => hy y ((sp y).2 m),
    e, he, fun N hN u hu => ?_⟩, fun f => ?_⟩
  · have q : (c p a b : ℚ) = δ * pr (single p.1 p.2 1) a b := by
      rw [← cast_single]
      exact congrFun (congrFun (hc p) a) b
    have q' : (c p a b : ℝ) = δ * (pr (single p.1 p.2 1) a b : ℝ) := by exact_mod_cast q
    have η0 := dom.nonneg
    have k0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
    rw [q', abs_mul, Nat.abs_cast, pow_add]
    exact mul_le_mul le ((small _ _ _ _).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)) (abs_nonneg _) (by positivity)
  · obtain ⟨a, m, ha⟩ := (h N hN).2 (single p.1 p.2 1)
    rwa [cast_injective ((hc p).trans ha.symm)]
  · obtain ⟨m, hm⟩ := nr hN u hu
    exact ⟨m, (sp _).2 (show toRat _ ∈ C from hm ▸ mem _)⟩
  · rw [env.cen]
    refine ⟨fun hf p => cast_injective ?_, fun hf y hy => ?_⟩
    · rw [map_mul, map_mul]
      exact (sub_eq_zero.1 (hf _ ((sp _).1 (Submodule.subset_span ⟨p, rfl⟩)))).symm
    · refine sub_eq_zero.2 (Commute.span_right (R := ℚ) ?_ y ((sp y).2 hy))
      rintro _ ⟨p, rfl⟩
      exact (hf p).symm.map toRat

end AbelianMotives.ClassicalResults₂.PeriodTheorem
