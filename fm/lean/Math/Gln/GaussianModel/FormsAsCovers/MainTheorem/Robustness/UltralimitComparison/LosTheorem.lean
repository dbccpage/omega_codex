import Gln.GaussianModel.QuaternionForms.Length.Rank.Field

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations.Laurent Filter Topology Submodule MulOpposite
open QuaternionForms
open scoped ENNReal
variable {I : Type} {𝒰 : Ultrafilter I} {f g : I → ℝ≥0∞} {a : ℝ≥0∞}

variable (𝒰) in
def ulim (f : I → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map f).lim

variable (𝒰) in
theorem tendsto_ultralimit₂ (f : I → ℝ≥0∞) : Tendsto f 𝒰 (𝓝 (ulim 𝒰 f)) := (𝒰.map f).le_nhds_lim
attribute [irreducible] ulim

theorem ultralimit_eq_iff_tendsto : ulim 𝒰 f = a ↔ Tendsto f 𝒰 (𝓝 a) := ⟨(· ▸ tendsto_ultralimit₂ 𝒰 f), tendsto_nhds_unique (tendsto_ultralimit₂ 𝒰 f)⟩
@[simp] theorem ultralimit_const₂ : ulim 𝒰 (fun _ => a) = a := ultralimit_eq_iff_tendsto.2 tendsto_const_nhds
theorem ultralimit_add₂ : ulim 𝒰 (fun q => f q + g q) = ulim 𝒰 f + ulim 𝒰 g := ultralimit_eq_iff_tendsto.2 ((tendsto_ultralimit₂ ..).add (tendsto_ultralimit₂ ..))
theorem ultralimit_const_mul (h : a ≠ ∞) : ulim 𝒰 (fun q => a * f q) = a * ulim 𝒰 f := ultralimit_eq_iff_tendsto.2 (ENNReal.Tendsto.const_mul (tendsto_ultralimit₂ ..) (.inr h))
theorem ultralimit_sum {ι : Type*} (s : Finset ι) (f : ι → I → ℝ≥0∞) : ulim 𝒰 (fun q => ∑ i ∈ s, f i q) = ∑ i ∈ s, ulim 𝒰 (f i) :=
  ultralimit_eq_iff_tendsto.2 (tendsto_finsetSum _ fun _ _ => tendsto_ultralimit₂ ..)
theorem ultralimit_mono (h : ∀ᶠ q in 𝒰, f q ≤ g q) : ulim 𝒰 f ≤ ulim 𝒰 g := le_of_tendsto_of_tendsto (tendsto_ultralimit₂ ..) (tendsto_ultralimit₂ ..) h
@[gcongr] theorem ultralimit_mono₂ (h : ∀ q, f q ≤ g q) : ulim 𝒰 f ≤ ulim 𝒰 g := ultralimit_mono (.of_forall h)
theorem ultralimit_le (h : ∀ᶠ q in 𝒰, f q ≤ a) : ulim 𝒰 f ≤ a := le_of_tendsto (tendsto_ultralimit₂ ..) h
theorem le_ultralimit (h : ∀ᶠ q in 𝒰, a ≤ f q) : a ≤ ulim 𝒰 f := ge_of_tendsto (tendsto_ultralimit₂ ..) h
theorem ultralimit_eq_zero_iff : ulim 𝒰 f = 0 ↔ ∀ ε > 0, ∀ᶠ q in 𝒰, f q ≤ ε := ultralimit_eq_iff_tendsto.trans ENNReal.tendsto_nhds_zero

variable {S V V' : I → Type} [∀ q, Ring (S q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (S q) (V q)] [∀ q, AddCommGroup (V' q)] [∀ q, Module (S q) (V' q)]
  {X Y : ∀ q, Submodule (S q) (V q)}

def fam (X : ∀ q, Submodule (S q) (V q)) : Submodule (∀ q, S q) (∀ q, V q) where
  carrier := {x | ∀ q, x q ∈ X q}
  zero_mem' _ := zero_mem _
  add_mem' a b q := add_mem (a q) (b q)
  smul_mem' _ _ a q := smul_mem _ _ (a q)

@[simps] def famMap (u : ∀ q, V q →ₗ[S q] V' q) : (∀ q, V q) →ₗ[∀ q, S q] ∀ q, V' q :=
  ⟨⟨fun x q => u q (x q), fun _ _ => funext fun _ => map_add ..⟩, fun _ _ => funext fun q => (u q).map_smul ..⟩

@[simp] theorem mem_fam {x} : x ∈ fam X ↔ ∀ q, x q ∈ X q := .rfl
theorem fam_mono (h : X ≤ Y) : fam X ≤ fam Y := fun _ m q => h q (m q)
@[simp] theorem fam_bot : fam (fun q => (⊥ : Submodule (S q) (V q))) = ⊥ := by ext; simp [funext_iff]
theorem fam_sup : fam (fun q => X q ⊔ Y q) = fam X ⊔ fam Y := by ext; simp [Submodule.mem_sup, funext_iff, Classical.skolem, forall_and]
theorem fam_span (x : ∀ q, V q) : fam (fun q => S q ∙ x q) = (∀ q, S q) ∙ x := by ext; simp [mem_span_singleton, funext_iff, Classical.skolem]
theorem fam_map (u : ∀ q, V q →ₗ[S q] V' q) : fam (fun q => (X q).map (u q)) = (fam X).map (famMap u) := by ext; simp [funext_iff, Classical.skolem, forall_and]

theorem fam_span_finite {s : Set (∀ q, V q)} (h : s.Finite) : fam (fun q => span (S q) ((· q) '' s)) = span _ s := by
  induction s, h using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ h => simp only [Set.image_insert_eq, span_insert, fam_sup, fam_span, h]

theorem exists_spanning {C M : Type} [OpField C] [AddCommGroup M] [Module Cᵐᵒᵖ M] {X : Submodule Cᵐᵒᵖ M} (h : X.FG) (n : ℕ) (Y : Submodule Cᵐᵒᵖ M) :
    ∃ x : Fin n → M, (∀ i, x i ∈ X) ∧ min (n * 2⁻¹ : ℝ≥0∞) (Rk X Y) ≤ Rk (span Cᵐᵒᵖ (.range x)) Y := by
  have one {M : Type} [AddCommGroup M] [Module Cᵐᵒᵖ M] (s : Saturated (⊥ : Submodule Cᵐᵒᵖ M)) (X : Submodule Cᵐᵒᵖ M) (h : X.FG) :
      ∃ x ∈ X, 2⁻¹ ≤ Rk (Cᵐᵒᵖ ∙ x) ⊥ ∨ X = Cᵐᵒᵖ ∙ x := by
    induction X, h using fg_induction with
    | singleton x => exact ⟨x, mem_span_singleton_self x, .inr rfl⟩
    | sup A B a b p q =>
      obtain ⟨x, m, p⟩ := p; obtain ⟨y, k, q⟩ := q
      by_cases l : 2⁻¹ ≤ Rk (Cᵐᵒᵖ ∙ x) ⊥; · exact ⟨x, mem_sup_left m, .inl l⟩
      by_cases l' : 2⁻¹ ≤ Rk (Cᵐᵒᵖ ∙ y) ⊥; · exact ⟨y, mem_sup_right k, .inl l'⟩
      obtain ⟨z, e⟩ := exists_eq_span (a.sup b) s (by grw [Rk.sup_le_add, p.resolve_left l, q.resolve_left l', not_le.1 l, not_le.1 l', ENNReal.inv_two_add_inv_two])
      exact ⟨z, e ▸ mem_span_singleton_self z, .inr e⟩
  induction n generalizing Y with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨_, ⟨x, m, rfl⟩, k⟩ := one (M := M ⧸ Rk.closure Y) (fun Z z => by
      obtain ⟨Z, rfl⟩ := map_surjective_of_surjective (mkQ_surjective _) Z
      exact Submodule.map_le_iff_le_comap.2 (by simpa [Rk.map_left, Rk.le_closure_iff] using z)) _ (h.map (mkQ _))
    obtain ⟨y, i, l⟩ := ih (Cᵐᵒᵖ ∙ x ⊔ Y)
    refine ⟨Fin.cons x y, Fin.cases m i, ?_⟩
    have e (Z : Submodule Cᵐᵒᵖ M) : Rk (Z.map (Rk.closure Y).mkQ) ⊥ = Rk Z Y := by simp [Rk.map_left]
    rw [← Set.image_singleton, ← map_span, e] at k
    rw [Fin.range_cons, span_insert, Rk.sup_left]
    obtain k | k := k
    · grw [← l, add_min, ← Rk.sup_left, ← k, ← le_sup_right]; simp [add_mul, add_comm]
    · grw [min_le_right, ← e X, k, e, ← le_self_add]

open Gauge.Build in
theorem exists_gauge (𝒰 : Ultrafilter I) (C : I → Type) [∀ q, OpField (C q)] : ∃ G : Gauge (∀ q, (C q)ᵐᵒᵖ), ∀ {V : I → Type} [∀ q, AddCommGroup (V q)]
    [∀ q, Module (C q)ᵐᵒᵖ (V q)] (X Y : ∀ q, Submodule (C q)ᵐᵒᵖ (V q)), G (fam X) (fam Y) = ulim 𝒰 fun q => Rk (X q) (Y q) := by
  let Λ := ∀ q, (C q)ᵐᵒᵖ
  let ℓ (a : Λ) := ulim 𝒰 fun q => .ofReal (1 - ‖(a q).unop‖)
  have one {V : I → Type} [∀ q, AddCommGroup (V q)] [∀ q, Module (C q)ᵐᵒᵖ (V q)] (x : ∀ q, V q) (Y : ∀ q, Submodule (C q)ᵐᵒᵖ (V q)) :
      step ℓ x (fam Y) = ulim 𝒰 fun q => Rk ((C q)ᵐᵒᵖ ∙ x q) (Y q) := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_) (le_iInf₂ fun a m => ultralimit_mono₂ fun q => Bezout.Rk_span_le (a := (a q).unop) (m q))
    have this (q) := (Rk_span (x q) (Y q)).ge.trans_lt (ENNReal.lt_add_right (Rk_ne_top (fg_span_singleton _) _) (ENNReal.coe_pos.2 p).ne')
    simp only [iInf_lt_iff] at this
    choose a m l using this
    exact (step_le (a := fun q => op (a q)) (mem_fam.2 m)).trans ((ultralimit_mono₂ fun q => (l q).le).trans (by rw [ultralimit_add₂, ultralimit_const₂]))
  have good : Good ℓ := by
    refine ⟨by simp [ℓ, Λ], fun J b => ?_⟩
    have e (x : Λ) (K : Ideal Λ) : step ℓ x (K ⊔ J) = ⨅ Y : {Y : ∀ q, Ideal (C q)ᵐᵒᵖ // fam Y ≤ J}, step ℓ x (K ⊔ fam Y.1) :=
      le_antisymm (le_iInf fun Y => step_anti (sup_le_sup_left Y.2 _)) <| le_iInf₂ fun a m => let ⟨y, i, z, k, e⟩ := Submodule.mem_sup.1 m
        iInf_le_of_le ⟨_, (fam_span z).trans_le ((span_singleton_le_iff_mem _ _).2 k)⟩ (step_le (Submodule.mem_sup.2 ⟨y, i, z, fun _ => mem_span_singleton_self _, e⟩))
    have e' := (e · ⊥)
    simp only [bot_sup_eq] at e'
    rw [e, e', e', ENNReal.iInf_add_iInf fun Y Z => ?_]
    · refine iInf_congr fun Y => ?_
      have : Λ ∙ b ⊔ fam Y.1 = fam fun q => (C q)ᵐᵒᵖ ∙ b q ⊔ Y.1 q := by rw [fam_sup, fam_span]
      rw [this]
      refine (one _ _).trans (.trans ?_ (congrArg₂ (· + ·) (one _ _) (one _ _)).symm)
      simp only [← ultralimit_add₂, add_comm _ (Rk _ (Y.1 _)), ← Rk.sup_left]; simp [Λ]
    exact ⟨⟨_, fam_sup.trans_le (sup_le Y.2 Z.2)⟩, add_le_add (step_anti (sup_le_sup_left (fam_mono fun _ => le_sup_left) _)) (step_anti (fam_mono fun _ => le_sup_right))⟩
  refine ⟨good.gauge, fun {V _ _} X Y => ?_⟩
  have fin {s : Set (∀ q, V q)} (h : s.Finite) (Y) : good.gauge (span Λ s) (fam Y) = ulim 𝒰 fun q => Rk (span (C q)ᵐᵒᵖ ((· q) '' s)) (Y q) := by
    induction s, h using Set.Finite.induction_on generalizing Y with
    | empty => simp
    | insert _ _ h =>
      simp only [Set.image_insert_eq, span_insert, Gauge.sup_left, ultralimit_add₂, ← h, ← one, fam_sup, fam_span, good.gauge_span]; rfl
  refine le_antisymm (Gauge.le_of_fg _ ?_) (le_of_forall_lt_imp_le_of_dense fun r l => ?_)
  · rintro _ l ⟨s, rfl⟩
    exact (fin s.finite_toSet Y).trans_le (ultralimit_mono₂ fun q => Rk.mono_left (span_le.2 (Set.image_subset_iff.2 fun _ m => l (subset_span m) q)))
  obtain ⟨n, big⟩ := ENNReal.exists_nat_mul_gt (a := 2⁻¹) (by simp) l.ne_top
  have this (q) : ∃ x : Fin n → V q, (∀ i, x i ∈ X q) ∧ (r < Rk (X q) (Y q) → r ≤ Rk (span (C q)ᵐᵒᵖ (.range x)) (Y q)) := by
    by_cases h : r < Rk (X q) (Y q); swap; · exact ⟨0, by simp [h]⟩
    obtain ⟨Z, le, g, h⟩ := Rk.exists_fg_of_lt h
    exact (exists_spanning g n (Y q)).imp fun _ k => ⟨(le <| k.1 ·), fun _ => (le_min big.le h.le).trans k.2⟩
  choose x m k using this
  refine le_trans ?_ (good.gauge.mono_left (X := span Λ (.range fun i q => x q i)) (span_le.2 (Set.range_subset_iff.2 fun i q => m q i)))
  rw [fin (Set.finite_range _)]
  exact le_ultralimit (((tendsto_ultralimit₂ ..).eventually_const_lt l).mono fun q l => by rw [← Set.range_comp]; exact k q l)

variable (S) in
structure Limit where
  𝒰 : Ultrafilter I
  ℓ (q : I) : Gauge (S q)
  G : Gauge (∀ q, S q)
  eq {V : I → Type} [∀ q, AddCommGroup (V q)] [∀ q, Module (S q) (V q)] (X Y : ∀ q, Submodule (S q) (V q)) : G (fam X) (fam Y) = ulim 𝒰 fun q => ℓ q (X q) (Y q)

namespace Limit
open Gauge.Build in
def of (𝒰 : Ultrafilter I) {C : I → Type} [∀ q, OpField (C q)] (φ : ∀ q, (C q)ᵐᵒᵖ →+* S q) : Limit S :=
  ⟨𝒰, fun q => Rk.comap (φ q), (exists_gauge 𝒰 C).choose.comap (RingHom.pi fun q => (φ q).comp (Pi.evalRingHom _ q)),
    fun {V _ _} X Y => (exists_gauge 𝒰 C).choose_spec (V := fun q => Down (φ q) (V q)) (fun q => (X q).comap (up _)) fun q => (Y q).comap (up _)⟩

variable (T : Limit S)

abbrev len (X Y : ∀ q, Submodule (S q) (V q)) : ℝ≥0∞ := ulim T.𝒰 fun q => T.ℓ q (X q) (Y q)

variable (V) in
def Space : Type := (∀ q, V q) ⧸ T.G.closure (⊥ : Submodule (∀ q, S q) (∀ q, V q))

instance : AddCommGroup (T.Space V) := inferInstanceAs (AddCommGroup (_ ⧸ _))
instance : Module (∀ q, S q) (T.Space V) := inferInstanceAs (Module _ (_ ⧸ _))

def cls : (∀ q, V q) →ₗ[∀ q, S q] T.Space V := mkQ _

def lim (X : ∀ q, Submodule (S q) (V q)) : Submodule (∀ q, S q) (T.Space V) := (fam X).map T.cls

def map (u : ∀ q, V q →ₗ[S q] V' q) : T.Space V →ₗ[∀ q, S q] T.Space V' := 
  mapQ (T.G.closure ⊥) (T.G.closure ⊥) (famMap u) ((T.G.closure_mono bot_le).trans (T.G.closure_comap (famMap u) ⊥).le)

theorem cls_surjective : Function.Surjective (T.cls (V := V)) := mkQ_surjective _
@[simp] theorem ker_cls : (T.cls (V := V)).ker = T.G.closure ⊥ := ker_mkQ _
@[simp] theorem map_cls (u : ∀ q, V q →ₗ[S q] V' q) (x) : T.map u (T.cls x) = T.cls fun q => u q (x q) := rfl

theorem lim_sup : T.lim (fun q => X q ⊔ Y q) = T.lim X ⊔ T.lim Y := by simp only [lim, fam_sup, Submodule.map_sup]
@[simp] theorem lim_bot : T.lim (fun q => (⊥ : Submodule (S q) (V q))) = ⊥ := by simp [lim]
@[gcongr] theorem lim_mono (h : ∀ q, X q ≤ Y q) : T.lim X ≤ T.lim Y := map_mono (fam_mono h)
theorem lim_map (u : ∀ q, V q →ₗ[S q] V' q) : T.lim (fun q => (X q).map (u q)) = (T.lim X).map (T.map u) := by simp only [lim, fam_map, ← map_comp]; rfl
theorem lim_span (x : ∀ q, V q) : T.lim (fun q => S q ∙ x q) = (∀ q, S q) ∙ T.cls x := by rw [lim, fam_span, map_span, Set.image_singleton]

theorem lim_biSup {ι : Type*} {s : Set ι} (h : s.Finite) (X : ι → ∀ q, Submodule (S q) (V q)) : T.lim (fun q => ⨆ i ∈ s, X i q) = ⨆ i ∈ s, T.lim (X i) := by
  induction s, h using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ h => simp only [iSup_insert, lim_sup, h]

@[simp] theorem len_lim (X Y : ∀ q, Submodule (S q) (V q)) : T.G (T.lim X) (T.lim Y) = T.len X Y := by
  rw [lim, lim, T.G.map_map, ker_cls, len, ← T.eq]
  exact (T.G.anti_right le_sup_left).antisymm ((T.G.closure_right ..).ge.trans (T.G.anti_right (sup_le (T.G.le_closure _) (T.G.closure_mono bot_le))))

theorem closed_bot : T.G.Closed (⊥ : Submodule _ (T.Space V)) := fun Z z => by
  obtain ⟨Z, rfl⟩ := map_surjective_of_surjective T.cls_surjective Z
  exact Submodule.map_le_iff_le_comap.2 (by simpa [T.G.map_left, T.G.le_closure_iff] using z)

theorem exists_lim {Z : Submodule _ (T.Space V)} (h : Z.FG) : ∃ X, T.lim X = Z := by
  induction Z, h using fg_induction with
  | singleton x => obtain ⟨x, rfl⟩ := T.cls_surjective x; exact ⟨_, T.lim_span x⟩
  | sup _ _ _ _ a b => obtain ⟨⟨X, rfl⟩, Y, rfl⟩ := And.intro a b; exact ⟨_, T.lim_sup⟩
end Limit
end FormsAsCovers.Summit.Robustness.Bridge
