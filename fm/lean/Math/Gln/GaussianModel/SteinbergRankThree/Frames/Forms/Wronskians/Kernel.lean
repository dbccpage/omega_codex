import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.Operator

noncomputable section

namespace SteinbergRankThree.Lam.Wronskian
open GaussianFoundations Maass RankTwoForms Half Filter Function

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J : Type} [Fintype J] [DecidableEq J] {t q h : ℝ}
  {L : Cuts K (Option J → Hs) (Option J → G)} {s F : L.Fun} {Δ : Set (GL (Fin 3) ℚ_[ℓ])}

structure Lifts (Δ : Set (GL (Fin 3) ℚ_[ℓ])) (t : ℝ) (s F : L.Fun) : Prop where
  same {τ} (y) : (∀ a, τ a ∈ Set.Icc 0 t) → box L (fun _ => y) τ F = box L (fun _ => y) τ s
  other {τ γ} {y : Option J → Hs} (j : J) : (∀ a, τ a ∈ Set.Icc 0 t) → γ ∈ Δ → γ • y none = y j → box L y τ F = 0

theorem Lifts.smul (l : Lifts Δ t s F) (a : (Bop K)ᵐᵒᵖ) : Lifts Δ t (a • s) (a • F) :=
  ⟨fun y h => by simp [l.same y h], fun j h m e => by simp [l.other j h m e]⟩

namespace Slow
variable (S : Slow σ J t q h)

theorem op_root (y u) : L.app S.op * L.along none (fun _ => y) u = L.along none (fun _ => y) u * L.app S.op := by
  have o := isOper_at (σ := σ) (none : Option J) y u
  rw [Cuts.along, ← L.app_comp S.isOper o, ← L.app_comp o S.isOper]
  refine app_ext (S.isOper.comp o) (o.comp S.isOper) ((at_outer (none : Option J) y u).mono fun i e f a => ?_)
  obtain ⟨_, k⟩ := isFn_update_taylor a none (expo u i) y
  obtain ⟨𝕜, m⟩ := (Coef.eventually_has y).exists
  rw [e _ _ (a _), op, subst_outer _ k, subst_outer _ a]
  ext; simp [taylorAlong, apply_const_mul (P := fun _ : Unit => Hs) (a := ()) (𝕜₀ := 𝕜) (fun _ l => isLinear_taylorPoly (fun v => l (m v)) _) (a none)]

theorem op_leaf (j : J) : L.app S.op * L.along j (fun _ => S.y) t = L.app S.op := by
  have o := isOper_at (σ := σ) (some j) S.y t
  rw [Cuts.along, ← L.app_comp S.isOper o]
  refine app_ext (S.isOper.comp o) S.isOper ((at_outer (some j) S.y t).mono fun i e f a => ?_)
  obtain ⟨_, k⟩ := isFn_update_taylor a j (expo t i) S.y
  rw [e _ _ (a _), op, subst_outer _ k, subst_outer _ a]
  rw [update_of_ne (Option.some_ne_none j).symm]
  congr! 5 with z d _ b
  obtain rfl | n := eq_or_ne b j
  · simp
  · simp [n]

theorem box_op (y τ s) : box L y τ (L.app S.op (box L (·.elim (y none) fun _ => S.y) (·.elim (τ none) fun _ => t) s)) = box L y τ (L.app S.op s) := by
  refine LinearMap.congr_fun (mul_box (X := box L y τ * L.app S.op) ?_) s
  rintro (_ | j) <;> dsimp only [Option.elim]
  · rw [mul_assoc, S.op_root, ← mul_assoc, box_mul_at _ le_rfl]
  · rw [mul_assoc, S.op_leaf]

theorem only_mem {θ} (o : IsMult θ) (l : Lifts Δ t (L.app S.op (L.mul θ s)) F) {x A}
    (k : s ∈ L.boxKer Finset.univ.toList (fun a => if a = none then x else point S.y) A) (b : ∀ a u, A a u ≤ t) {Z : Option J → Set G}
    (m : ∀ a, MeasurableSet (Z a)) (p : ∀ j : J, ∀ g ∈ Z j, t ≤ A j (onLeaf 1 g))
    (far : ∀ j : J, ∀ g ∈ Z none, ∀ g' ∈ Z j, ∀ u u', 0 < A none u → 0 < A j u' → ∀ δ ≠ 1, u' * u⁻¹ = shift g g' δ → unitMat δ ∈ Δ) :
    L.only (.pi .univ Z) F ∈ L.boxKer Finset.univ.toList (fun _ => x) A := mem_boxKer.2 fun Y y τ c => by
  rw [← only_box, L.only_only (.univ_pi fun a => (c a).1) (.univ_pi m), ← Set.pi_inter_distrib]
  obtain e | ⟨g, n⟩ := (Set.univ.pi fun a => Y a ∩ Z a).eq_empty_or_nonempty
  · rw [e, L.only_empty]; rfl
  by_cases! z : ∃ a, τ a ≤ 0
  · obtain ⟨a, z⟩ := z; rw [← box_mul_at a z, L.along_of_nonpos le_rfl]; simp
  choose u e r using fun a => (c a).out
  have i (a) : τ a ∈ Set.Icc 0 t := ⟨(z a).le, (r a _ (n a trivial).1).trans (b ..)⟩
  by_cases! d : ∃ j : J, ∃ γ ∈ Δ, γ • y none = y j
  · obtain ⟨j, γ, a, b⟩ := d; rw [l.other j i a b, map_zero]
  have : y = fun _ => y none := funext <| Option.rec rfl fun j => by
    obtain ⟨δ, a, b⟩ := (smul_place_eq_iff (u := onLeaf (u j) (g j) * (onLeaf (u none) (g none))⁻¹) (g := g none) (g' := g j) (z := y none) (z' := y j)).1
      (by rw [← onLeaf_smul (e none), ← onLeaf_smul (e j), mul_smul, inv_smul_smul])
    obtain rfl : δ = 1 := by_contra fun o => d j _ (far j _ (n _ trivial).2 _ (n _ trivial).2 _ _ ((z _).trans_le (r _ _ (n _ trivial).1))
      ((z _).trans_le (r _ _ (n _ trivial).1)) δ o a) b
    simpa using b.symm
  rw [this, l.same _ i, ← S.box_op, ← box_mul o, only_box, L.only_app _ S.isOper, only_box, L.only_mul _ o, mem_boxKer.1 k]
  · simp
  rintro (_ | j)
  exacts [⟨(c _).1.inter (m _), _, e none, fun g a => r _ g a.1⟩, ⟨(c _).1.inter (m _), 1, by simp, fun g a => p j g a.2⟩]

end Slow
end SteinbergRankThree.Lam.Wronskian
