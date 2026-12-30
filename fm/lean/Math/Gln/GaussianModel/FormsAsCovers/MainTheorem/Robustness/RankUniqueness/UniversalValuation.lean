import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankUniqueness.PowerSubmodules

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Unique
open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter FormsAsCovers.Summit.Transport Products
open Products.Rough hiding rowLen
open Grand.Limit (Divisors IsConvex)
open GenericFibreTheory.Rational (Spaces)
open Values (spaces onSpaces len_spaces rank_onSpaces)
open scoped Classical

variable {P : Type} [Divisors P] {d N : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝔸 : Axes (Y.all.deg H) d} {F U V W : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)}
  {M M' : Y.Mod H} {δ η x : ℝ}

theorem exists_linear {I : Type} {C : Type 1} (g : I → C) : ∃ π : (I →₀ ℝ) →ₗ[ℝ] C → ℝ, ∀ a ∈ Set.range g, ∃ p, π p = Pi.single a 1 :=
  ⟨Finsupp.linearCombination ℝ fun i => Pi.single (g i) 1, Set.forall_mem_range.2 fun i => ⟨.single i 1, by simp⟩⟩

theorem exists_pre [HasLengths M] [HasLengths M'] (f : M ⟶ M') (b : ∀ a, Function.Bijective (f.app a)) (o) (Z : Products.GradedSubmodules (M'.twist o)) :
    ∃ Z' : Products.GradedSubmodules (M.twist o), own (GradedSubmodules.mod Z') = own (GradedSubmodules.mod Z) := ⟨_, moduleClass_preimage_of_bijective ⟨fun a => f.app (a + o), fun _ _ _ => f.comm ..⟩ (fun _ => b _) Z⟩

theorem exists_range {A : Type} {B : A → ℕ → Type} {C : Type 1} (g : ∀ a n, B a n → C) : ∃ (I : Type) (f : I → C), ∀ a n b, g a n b ∈ Set.range f :=
  ⟨Σ a n, B a n, fun i => g _ _ i.2.2, fun a n b => ⟨⟨a, n, b⟩, rfl⟩⟩

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] (π : V →ₗ[ℝ] Cls (GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)) → ℝ) (δ0 : 0 < δ) (η0 : 0 ≤ η)
include δ0 η0

theorem has_link {a z q a' z' q' A Z A' Z'} (link : Unique.IsExt a z q ∧ Unique.IsExt a' z' q' ∧ (setting 𝔸 N F).Near (x * δ) q q')
    (fit : letI S := setting 𝔸 N F; S.Fit δ x a ∧ S.Fit δ x z ∧ S.Fit δ x a' ∧ S.Fit δ x z') (e₁ : π A = Pi.single a 1) (e₂ : π Z = Pi.single z 1) (e₃ : π A' = Pi.single a' 1)
    (e₄ : π Z' = Pi.single z' 1) : (setting 𝔸 N F).Has δ η x (π (Z - A - (Z' - A'))) := by
  refine (congrArg _ (funext fun c => ?_)).mp (Setting.Pair.has (P := {z} + {a'}) (Q := {a} + {z'}) δ0 η0
    ⟨_, _, _, _, _, _, 0, 0, link, fit, (map_zero _).trans_le (mul_nonneg fit.1.nonneg δ0.le), .zero fit.1.nonneg η0, by simp⟩)
  simp only [Multiset.count_add, map_sub, e₁, e₂, e₃, e₄, Pi.sub_apply, Multiset.count_singleton, Pi.single_apply]; push_cast; ring

theorem has_copies {a b A B w} {n : ℕ} (fit : (setting 𝔸 N F).Fit δ (x * w) a) (e : b = n • a) (e₁ : π A = Pi.single a 1) (e₂ : π B = Pi.single b 1) :
    (setting 𝔸 N F).Has δ η (n * x * w) (π (B - (n : ℝ) • A)) := by simpa only [map_sub, map_smul, e₁, e₂, e, mul_assoc] using has_pow fit δ0 η0 n

end

set_option maxHeartbeats 300000 in
theorem exists_valuation [HasLengths M] {Γ} {m : ℕ} {G w : ℝ} (δ0 : 0 < δ) (η0 : 0 ≤ η) (G0 : 0 ≤ G) (wide : N ≤ m) (one : 1 ≤ w) (big : 3 * N * G ≤ w)
    (under : ∀ o ∈ Γ, Under F 1 (own (M.twist o))) : ∃ (I : Type) (v : Rough.Valuation 𝔸 M Γ (G * δ) m (I →₀ ℝ)) (π : (I →₀ ℝ) →ₗ[ℝ] Cls _ → ℝ),
      (∀ x p, v.Has x p → (setting 𝔸 N F).Has δ η (x * w) (π p)) ∧
        ∀ (κ : Type) [Fintype κ] (Z : Products.GradedSubmodules (power M κ)) o, π (v.u Z o) = Pi.single (own (GradedSubmodules.mod (twist Z o))) 1 := by
  obtain ⟨I, g, mem⟩ := exists_range fun o n (Z : Products.GradedSubmodules ((power M (Fin n)).twist o)) => own (GradedSubmodules.mod Z)
  obtain ⟨π, onto⟩ := exists_linear g
  have this (κ : Type) (_ : Fintype κ) (Z : Products.GradedSubmodules (power M κ)) (o) : ∃ p, π p = Pi.single (own (GradedSubmodules.mod (twist Z o))) 1 :=
    (exists_pre (M := power M (Fin (Fintype.card κ))) (M' := power M κ) (tuple fun k => entry (Fintype.equivFin κ k)) (fun _ => (Fintype.equivFin κ).bijective.comp_right)
      o (twist Z o)).elim fun Z' e => onto _ (Set.mem_of_eq_of_mem e.symm (mem o _ Z'))
  choose u eq using this
  have near (o : Deg H) {n} (l : n ≤ N) : n • 𝔸.h + o ∈ around 𝔸.h o m := ⟨n, by simp; omega, by module⟩
  have room {x : ℝ} (p : 0 ≤ x) : x ≤ x * w ∧ N * (x * (G * δ)) ≤ x * w * δ ∧ N * (3 * (x * (G * δ))) ≤ x * w * δ := by
    refine ⟨le_mul_of_one_le_right p one, ?_, ?_⟩ <;> grw [← big] <;> linarith only [show 0 ≤ N * (x * (G * δ)) by positivity]
  refine ⟨I, ⟨⟨fun x p => (setting 𝔸 N F).Has δ η (x * w) (π p), fun h l => h.mono δ0 η0 (by gcongr), by simpa using Setting.has_zero δ0 η0,
    fun p q => by simpa only [add_mul, map_add] using p.add q, fun t p => by simpa only [mul_assoc, map_smul] using p.smul t⟩, fun {κ} _ => u κ ‹_›, ?_, ?_⟩,
    π, fun _ _ => id, eq⟩
  · intro κ κ' _ _ e o f A Z A' Z' x _ p q l l' a
    obtain ⟨r₁, r₂, r₃⟩ := room ((Nat.cast_nonneg _).trans l)
    let g : (power M κ).twist o ⟶ (power M κ').twist (o + e) :=
      ⟨fun b => ModuleCat.ofHom (f.app (b + o) (b + (o + e))), fun _ _ s => ModuleCat.hom_ext (LinearMap.ext (f.comm (add_assoc ..) (add_assoc ..) s))⟩
    have maps (b) := a.maps (b + o)
    obtain ⟨_, _, link⟩ := exists_link (𝔸 := 𝔸) (F := F) (A := twist A o) (Z := twist Z o) (A' := twist A' (o + e)) (Z' := twist Z' (o + e)) g (fun _ => a.le.1 _) (fun _ => a.le.2 _)
      (fun b => by have := (maps b).1; rw [add_assoc] at this; exact Submodule.map_le_iff_le_comap.1 this)
      (fun b => by have := (maps b).2; rw [add_assoc] at this; exact Submodule.map_le_iff_le_comap.1 this)
      (fun n i => by have := And.intro (a.coker _ (near o i)) (a.size _ (near o i)); rwa [add_assoc] at this) r₃
    exact has_link π δ0 η0 link ⟨(under o p).fit_moduleClass_twist_of_defect_le (l.trans r₁) (fun _ i => (a.src _ (near o i)).1) r₂, (under o p).fit_moduleClass_twist_of_defect_le (l.trans r₁) (fun _ i => (a.src _ (near o i)).2) r₂,
      (under _ q).fit_moduleClass_twist_of_defect_le (l'.trans r₁) (fun _ i => add_assoc _ o e ▸ (a.tgt _ (near o i)).1) r₂,
      (under _ q).fit_moduleClass_twist_of_defect_le (l'.trans r₁) (fun _ i => add_assoc _ o e ▸ (a.tgt _ (near o i)).2) r₂⟩ (eq κ _ A o) (eq κ _ Z o) (eq κ' _ A' (o + e)) (eq κ' _ Z' (o + e))
  · intro κ _ n Z o x p l f
    obtain ⟨r₁, r₂, -⟩ := room ((Nat.cast_nonneg _).trans l)
    exact has_copies π δ0 η0 ((under o p).fit_moduleClass_twist_of_defect_le (l.trans r₁) (fun _ i => f _ (near o i)) r₂) (moduleClass_twist_uncurry_pow n Z o) (eq κ _ Z o) (eq ..)

end FormsAsCovers.Summit.Robustness.Unique
