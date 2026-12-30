import Gln.Reciprocity.FontaineMazur.Boxes.Trace.Lattice
import Gln.Reciprocity.FontaineMazur.Boxes.RandomWalk.Defs

noncomputable section

open NumberField Module Function Filter

namespace FontaineMazurTheory.Boxes

variable {Γ : Type} [Group Γ] {W : FrobeniusSetting Γ} {B : Base}

theorem determined_of_finite {X : Type} (N : Submodule B.Adic (X → B.Adic)) [Module.Finite B.Adic N] :
    ∃ s : Finset X, ∀ f ∈ N, (∀ x ∈ s, f x = 0) → f = 0 := by
  classical
  let ev (x : X) : Dual B.Adic N := (LinearMap.proj x).comp N.subtype
  obtain ⟨t, sub, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := B.Adic) (ev '' Set.univ)).1
    (IsNoetherian.noetherian _)
  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 sub
  refine ⟨s, fun f hf zero => funext fun x => ?_⟩
  have : Submodule.span B.Adic (ev '' Set.univ) ≤ (Dual.eval B.Adic N ⟨f, hf⟩).ker := by
    rw [e, Submodule.span_le, Finset.coe_image, Set.image_subset_iff]
    exact zero
  exact this (Submodule.subset_span ⟨x, trivial, rfl⟩)

theorem AdicRep.Reader.HasValues.integral {L : AdicRep Γ B} {R : L.Reader} {ι β e a}
    (h : R.HasValues W ι β e a) : R.IsIntegralVector W e :=
  h.imp fun _ h _ _ hφ γ => (h hφ γ).imp fun _ h => ⟨h.1, h.2.1⟩

namespace Trace

variable (T : Trace W B) (β : ℕ)

def tate (g : Γ) : B.Adic := T.χ g ^ β

theorem tate_translate (g : Γ) : (fun x => T.tate β (g * x)) = T.χ g ^ β • T.tate β := by
  ext; simp [tate, mul_pow]

def withTate : FunctionLattice Γ B where
  space := T.lattice.space ⊔ .span B.Adic {T.tate β}
  stable g := sup_le (c := Submodule.comap (.funLeft B.Adic B.Adic (g * ·)) (T.lattice.space ⊔ _))
    (fun f hf => Submodule.mem_sup_left (T.lattice.stable g f hf)) <| (Submodule.span_singleton_le_iff_mem _ _).2 <|
      Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨_, (T.tate_translate β g).symm⟩)
  determined := determined_of_finite _

variable {β}

theorem exists_sub_tate_mem {f : Γ → B.Adic} (h : f ∈ (T.withTate β).space) :
    ∃ c : B.Adic, f - c • T.tate β ∈ T.lattice.space := by
  obtain ⟨f, hf, _, h', rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h'
  exact ⟨c, by simpa using hf⟩

theorem eventually_level_le (β N : ℕ) : ∀ᶠ n in atTop, T.level n ≤ (T.withTate β).level N := by
  obtain ⟨d, hd⟩ := (T.withTate β).exists_mem_level
  filter_upwards [eventually_ge_atTop (N + d)] with n le
  refine (T.level_anti le).trans fun k hk => hd N k fun f hf x => ?_
  obtain ⟨c, mem⟩ := T.exists_sub_tate_mem hf
  convert (T.lattice.dvd_of_mem_congruence hk.1.1 mem x).add
    ((T.dvd_χ_pow_sub_one hk β).mul_left (c * T.tate β x)) using 1
  simp only [Pi.sub_apply, Pi.smul_apply, tate, map_mul, smul_eq_mul]
  ring

theorem exists_tateCoord (no : T.tate β ∉ T.lattice.hull.space) :
    ∃ l : (T.withTate β).space →ₗ[B.Adic] B.Adic, ∀ f c, f.1 - c • T.tate β ∈ T.lattice.space → l f = c := by
  choose l hl using fun f : (T.withTate β).space => T.exists_sub_tate_mem f.2
  have unique (f c) (h : f.1 - c • T.tate β ∈ T.lattice.space) : l f = c := by_contra fun ne =>
    no <| T.lattice.mem_hull_of_smul_mem (sub_ne_zero.2 ne) <| T.lattice.le_hull <| by
      convert sub_mem h (hl f) using 1; module
  refine ⟨⟨⟨l, fun f f' => unique _ _ ?_⟩, fun a f => unique _ _ ?_⟩, unique⟩
  · convert add_mem (hl f) (hl f') using 1; push_cast; module
  · simpa [smul_sub, mul_smul] using T.lattice.space.smul_mem a (hl f)

theorem exists_unmarked {p : ℕ} {φ : Γ} (h : W.IsFrob p φ) {κ : Type} [Finite κ] (g : κ → Γ) :
    ∃ x, ∀ᶠ n in atTop, ∀ i, (g i)⁻¹ * x ∉ T.level n := by
  have := charZero_of_injective_algebraMap (Completion.algebraMap_injective B)
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (Set.infinite_range_of_injective ((Nat.cast_injective (R := B.Adic)).comp
    (Nat.pow_right_injective (W.prime_of_isFrob h).two_le))).exists_notMem_finite (Set.finite_range (T.χ ∘ g))
  refine ⟨φ ^ k, eventually_all.2 fun i => ?_⟩
  obtain ⟨m, hm⟩ := FiniteMultiplicity.of_not_isUnit (Completion.not_isUnit_gen B)
    (b := T.χ (φ ^ k) - T.χ (g i)) (sub_ne_zero.2 fun e => hk ⟨i, by simp [← e, T.χ_frob h]⟩)
  filter_upwards [eventually_ge_atTop (m + 1)] with n le mem
  have := (T.dvd_χ_sub_one (T.level_anti le mem)).mul_left (T.χ (g i))
  rw [mul_sub, ← map_mul, mul_inv_cancel_left, mul_one] at this
  exact hm this

theorem exists_tateVector (no : T.tate β ∉ T.lattice.hull.space) {p₀ : ℕ} {φ₀ : Γ} (h₀ : W.IsFrob p₀ φ₀)
    {ι : InfinitePlace B.E} {a : ℕ → ℂ} {A : ℝ} (bounded : ∀ p, ‖a p‖ ≤ A)
    (value : ∀ {p φ}, W.IsFrob p φ → B.emb (T.value φ) ι = (p : ℝ) ^ (β : ℝ) • a p) (c : ℂ) :
    ∃ (L : AdicRep Γ B) (R : L.Reader) (a' : Γ → ℕ → ℂ), R.IsRealVector W ι β a' ∧ R.IsBalanced ∧ R.IsIntegral W ∧
      (∀ N, ∃ n, T.level n ≤ L.kernel N) ∧ (∀ g, R.weight g ≠ 0 → a' g = fun p => a p + c) ∧
      ∃ g, a' g = fun _ => c := by
  classical
  obtain ⟨l, hl⟩ := T.exists_tateCoord no
  let F := T.withTate β
  obtain ⟨g, basis⟩ := F.exists_isBasis
  obtain ⟨x, hx⟩ := T.exists_unmarked h₀ g
  obtain ⟨n, unmarked, le⟩ := (hx.and (T.eventually_level_le β 1)).exists
  let e₁ : F.space := ⟨T.τ, Submodule.mem_sup_left T.τ_mem⟩
  let e₂ : F.space := ⟨T.tate β, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩
  have l₁ (y) : l (F.ρ y e₁) = 0 := hl _ _ (by rw [zero_smul, sub_zero]; exact T.translate_mem _)
  have l₂ (y) : l (F.ρ y e₂) = T.χ y⁻¹ ^ β := hl _ _ (by
    rw [← T.tate_translate]; exact (sub_self (F.ρ y e₂).1).symm ▸ zero_mem _)
  have cancel (k y f) : F.ρ (k * y)⁻¹ (F.ρ k f) = F.ρ y⁻¹ f := by simp
  let w := markWeight (T.level n) g
  have w_mul {k} (hk : k ∈ T.level n) (y) : w (k * y) = w y := markWeight_mul g hk y
  have w_marked (i) : w (g i) ≠ 0 := by
    rw [show w (g i) = (T.level n).index from if_pos ⟨i, by simp⟩]
    exact mod_cast Subgroup.FiniteIndex.index_ne_zero
  let form (y) : F.space →ₗ[B.Adic] B.Adic := if w y = 0 then l ∘ₗ F.ρ y⁻¹ else F.eval y
  have form_apply (k y f) : form (k * y) (F.ρ k f) = if w (k * y) = 0 then l (F.ρ y⁻¹ f) else f.1 y := by
    unfold form
    split_ifs
    exacts [congrArg l (cancel k y f), by simp]
  have form₂ (k y) : form (k * y) (F.ρ k e₂) = T.χ y ^ β := by rw [form_apply, l₂, inv_inv]; exact ite_self _
  have form_mul {k} (hk : k ∈ T.level n) (y f) : form (k * y) (F.ρ k f) = form y f := by
    rw [form_apply, w_mul hk]; simpa using (form_apply 1 y f).symm
  have onto (y) : Surjective (form y) := fun b => ⟨b • F.ρ y e₂, by
    rw [map_smul, show form y (F.ρ y e₂) = 1 by simpa using form₂ y 1, smul_eq_mul, mul_one]⟩
  let L : AdicRep Γ B := ⟨F.space, F.ρ, T.level n, fun _ h => fixes_of_mem_congruence (le h).1⟩
  let R : L.Reader := ⟨form, fun _ => form_mul, onto, w, fun _ => w_mul⟩
  have v₁ : R.HasValues W ι β e₁ fun y p => if w y = 0 then 0 else a p :=
    T.exists_bound_le_pow.imp fun C hC p φ h γ => by
      rw [show R.form (γ * φ) (L.ρ γ e₁) = _ from form_apply γ φ e₁, l₁]
      beta_reduce
      split_ifs
      · exact ⟨0, by simp⟩
      · exact ⟨_, T.algebraMap_value h, (T.norm_value_le h).trans (hC p (W.prime_of_isFrob h)), value h⟩
  have v₂ : R.HasValues W ι β e₂ 1 := ⟨β, fun {p φ} h γ => ⟨p ^ β,
    Eq.trans (by simp [T.χ_frob h]) (form₂ γ φ).symm,
    (pi_norm_le_iff_of_nonneg (by positivity)).2 (by simp), by simp⟩⟩
  refine ⟨L, R, fun y p => (if w y = 0 then 0 else a p) + c, ⟨⟨A + ‖c‖, fun y p => ?_⟩, fun k hk y => ?_, ?_⟩,
    ⟨g, ?_⟩, ?_, fun N => ?_, fun y hy => ?_, x, ?_⟩
  · refine norm_add_le_of_le (le_trans ?_ (bounded p)) le_rfl
    split_ifs <;> simp
  · simp only [w_mul hk]
  · convert add_mem (Submodule.subset_span (R := ℂ) (s := {a | ∃ e, R.HasValues W ι β e a}) ⟨_, v₁⟩)
      (Submodule.smul_mem _ c (Submodule.subset_span ⟨_, v₂⟩)) using 1
    ext; simp
  · have eq (i) : form (g i) = F.eval (g i) := if_neg (w_marked i)
    have independent : LinearIndependent B.Adic fun i => form (g i) := by simpa only [eq] using basis.independent
    have near (i k) (hk : k ∈ T.level n) :
        ∃ μ : _ → B.Adic, form (k * g i) = form (g i) + B.gen • ∑ j, μ j • form (g j) := by
      simpa only [eq, show form (k * g i) = _ from if_neg ((w_mul hk _).trans_ne (w_marked i))] using
        basis.near (le hk) (g i)
    exact ⟨independent, near, fun y => by change markWeight _ _ _ = _; rw [markWeight]; congr⟩
  · have key (N : Submodule B.Adic F.space) (h₁ : ∀ y, F.ρ y e₁ ∈ N) (h₂ : F.ρ 1 e₂ ∈ N) : N = ⊤ := by
      have : F.space ≤ N.map F.space.subtype := sup_le
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun y => ⟨_, h₁ y⁻¹, by ext; simp [e₁]⟩))
        ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, h₂, by simp [e₂]⟩)
      exact top_unique fun f _ => by obtain ⟨f', h, e⟩ := this f.2; exact Subtype.ext e ▸ h
    exact key _ (fun y => Submodule.subset_span ⟨y, e₁, v₁.integral, rfl⟩)
      (Submodule.subset_span ⟨1, e₂, v₂.integral, rfl⟩)
  · obtain ⟨m, ge, hm⟩ := ((eventually_ge_atTop n).and (T.eventually_level_le β N)).exists
    exact ⟨m, L.kernel_eq_inf_congruence N ▸ le_inf (T.level_anti ge) (hm.trans inf_le_left)⟩
  · simp only [if_neg (show ¬w y = 0 from hy)]
  · simp [show w x = 0 from if_neg (not_exists.2 unmarked)]

end Trace

end FontaineMazurTheory.Boxes
