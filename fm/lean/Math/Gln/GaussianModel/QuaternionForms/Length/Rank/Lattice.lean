import Gln.GaussianModel.QuaternionForms.Length.Rank.Basic
import Gln.GaussianModel.QuaternionForms.Length.Rank.Columns

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function MulOpposite Submodule
open scoped ENNReal

variable {A M N ι : Type} [NRing A] [HasRank A] [Bezout A] [AddCommGroup M] [AddCommGroup N] [Module Aᵐᵒᵖ M] [Module Aᵐᵒᵖ N]

namespace Mx
variable [Fintype ι] {α : Type*} [Countable α] {X : Submodule Aᵐᵒᵖ (ι → A)}

theorem exists_img_eq_spread [DecidableEq ι] (a : α → Matrix ι ι A) : ∃ (S : _) (b : α → A), S * S = 1 ∧ ∀ n, Mx.img (a n) = spread S (img (b n)) := by
  obtain ⟨S, b, s, h⟩ := Mx.exists_scalar Bezout.const a
  replace s := involution_map s Bezout.const
  exact ⟨_, b, s, fun n => by
    rw [spread_img, ← h, ← mul_assoc, ← mul_assoc, s, one_mul]; exact (img_mul_le ..).antisymm' (img_le_img.2 ⟨_, by rw [mul_assoc, s, mul_one]⟩)⟩

theorem exists_eq_img (g : X.FG) : ∃ a : Matrix ι ι A, X = Mx.img a := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨0, Subsingleton.elim ..⟩
  induction X, g using fg_induction with
  | singleton x => exact ⟨.of fun i _ => x i, by simp [img_eq_span]⟩
  | sup _ _ _ _ p q =>
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro p q
    obtain ⟨S, c, -, h⟩ := exists_img_eq_spread (cond · a b)
    obtain ⟨d, k⟩ := Bezout.exists_row (c true) (c false)
    exact ⟨S * .diagonal fun _ => d, by rw [← spread_img, ← k, spread_sup, ← h, ← h]; rfl⟩

theorem exists_spread [DecidableEq ι] (X : α → Submodule Aᵐᵒᵖ (ι → A)) (g : ∀ n, (X n).FG) :
    ∃ (S : _) (b : α → A), S * S = 1 ∧ ∀ n, X n = spread S (img (b n)) := by
  choose a h using fun n => exists_eq_img (g n)
  simpa only [h] using exists_img_eq_spread a

theorem exists_spread₂ [DecidableEq ι] {Y : Submodule Aᵐᵒᵖ (ι → A)} (g : X.FG) (h : Y.FG) :
    ∃ S a b, S * S = 1 ∧ X = spread S (img a) ∧ Y = spread S (img b) :=
  let ⟨S, _, s, h⟩ := exists_spread ![X, Y] (by simp [g, h]); ⟨S, _, _, s, h 0, h 1⟩

theorem exists_spread₁ [DecidableEq ι] (g : X.FG) : ∃ S a, S * S = 1 ∧ X = spread S (img a) := let ⟨S, a, _, s, h, _⟩ := exists_spread₂ g g; ⟨S, a, s, h⟩

theorem exists_spread_idem [DecidableEq ι] (c : Saturated X) : ∃ S e, S * S = 1 ∧ e * e = e ∧ X = spread S (img e) := by
  choose Z l g near using fun n : ℕ => Rk.exists_fg_near (Rk.ne_top X ⊥) (ε := (n : ℝ≥0∞)⁻¹) (by simp)
  obtain ⟨S, b, s, h⟩ := exists_spread Z g
  obtain ⟨e, i, k⟩ := saturated_iff_img.1 (Rk.closed_closure (⨆ n, img (b n)))
  have t : Saturated (spread S (img e)) := by
    convert Gauge.Closed.iInf fun j => (saturated_img i).comap (.proj j ∘ₗ lin S); ext; simp [mem_spread s]
  refine ⟨S, e, s, i, le_antisymm (t (by_contra fun z => ?_)) (c (Rk.zero_trans (Y := ⨆ n, Z n) ?_ (Rk.eq_zero (iSup_le l))))⟩
  · obtain ⟨n, p⟩ := ENNReal.exists_inv_nat_lt z
    refine ((near n).trans p).not_ge (Rk.anti_right ?_)
    rw [sup_bot_eq, h, ← k]; exact spread_mono ((le_iSup (fun n => img (b n)) n).trans (Rk.le_closure _))
  · simp only [h, ← spread_iSup, gauge_spread s, ← k, Rk.closure_self, mul_zero]

end Mx

variable {X Y Z : Submodule Aᵐᵒᵖ M}

omit [HasRank A] [Bezout A] in
variable (A M) in
theorem Bezout.eventually_surjective [Module.Finite Aᵐᵒᵖ M] : ∀ᶠ n in Filter.atTop, ∃ f : (Fin n → A) →ₗ[Aᵐᵒᵖ] M, Surjective f := by
  obtain ⟨m, f, s⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ M
  exact (Filter.eventually_ge_atTop m).mono fun n l => ⟨f ∘ₗ (opLinearEquiv Aᵐᵒᵖ).toLinearMap.compLeft _ ∘ₗ .funLeft _ A (Fin.castLE l),
    s.comp (op_surjective.comp_left.comp (Fin.castLE_injective l).surjective_comp_right)⟩

omit [HasRank A] [Bezout A] in
theorem Bezout.exists_directed (X : Submodule Aᵐᵒᵖ M) : ∃ Z : Finset M → Submodule Aᵐᵒᵖ M, Monotone Z ∧ (∀ s, (Z s).FG) ∧ X = ⨆ s, Z s :=
  ⟨fun s => span Aᵐᵒᵖ ((s : Set M) ∩ X), fun _ _ h => by dsimp only; gcongr, fun s => fg_span (s.finite_toSet.inter_of_left _),
    le_antisymm (by intro x m; exact mem_iSup_of_mem {x} (subset_span (by simpa))) (iSup_le fun _ => span_le.2 Set.inter_subset_right)⟩

open Bezout

theorem Bezout.eventually_equiv [Module.Finite Aᵐᵒᵖ M] (c : Saturated (⊥ : Submodule Aᵐᵒᵖ M)) :
    ∀ᶠ n in Filter.atTop, ∃ e : A, e * e = e ∧ Nonempty (M ≃ₗ[Aᵐᵒᵖ] (Fin n → A ⧸ img e)) := (eventually_surjective A M).mono fun _ ⟨f, o⟩ =>
  let ⟨_, e, s, i, h⟩ := Mx.exists_spread_idem (c.comap f)
  ⟨e, i, ⟨(f.quotKerEquivOfSurjective o).symm ≪≫ₗ quotEquivOfEq _ _ h ≪≫ₗ (Mx.equiv_spread s _).some⟩⟩

variable (A M) in
theorem eventually_equiv_coker [Module.FinitePresentation Aᵐᵒᵖ M] : ∀ᶠ n in Filter.atTop, ∃ a : A, Nonempty (M ≃ₗ[Aᵐᵒᵖ] (Fin n → A ⧸ img a)) :=
  (eventually_surjective A M).mono fun _ ⟨f, o⟩ =>
    let ⟨_, e, s, h⟩ := Mx.exists_spread₁ (Module.FinitePresentation.fg_ker f o)
    ⟨e, ⟨(f.quotKerEquivOfSurjective o).symm ≪≫ₗ quotEquivOfEq _ _ h ≪≫ₗ (Mx.equiv_spread s _).some⟩⟩

theorem IsLat.of_saturated [Module.Finite Aᵐᵒᵖ M] (c : Saturated (⊥ : Submodule Aᵐᵒᵖ M)) : IsLat A M := by
  obtain ⟨n, e, i, ⟨f⟩⟩ := (eventually_equiv c).exists
  have : IsLat A (A ⧸ img e) := .of_split ((img e).liftQ _ (img_eq_ker i).le) (img e).mkQ <| (mkQ_surjective _).forall.2 fun x =>
    (Submodule.Quotient.eq _).2 (by simp [sub_mul])
  exact .of_equiv f

namespace Saturated

theorem quotient (s : Saturated Y) : Saturated (⊥ : Submodule Aᵐᵒᵖ (M ⧸ Y)) := fun X h =>
  (comap_le_comap_iff_of_surjective Y.mkQ_surjective).1 (by rw [← Rk.comap_eq Y.mkQ_surjective] at h; simp only [comap_bot, ker_mkQ] at h ⊢; exact s h)

theorem isLat (s : Saturated Y) [Module.Finite Aᵐᵒᵖ (M ⧸ Y)] : IsLat A (M ⧸ Y) := .of_saturated s.quotient

theorem exists_isCompl (s : Saturated Y) [Module.Finite Aᵐᵒᵖ (M ⧸ Y)] : ∃ X, IsCompl X Y ∧ IsLat A X := by
  have := s.isLat
  obtain ⟨g, h⟩ := Y.mkQ.exists_rightInverse_of_surjective Y.range_mkQ
  have c := LinearMap.IsIdempotentElem.isCompl (f := g ∘ₗ Y.mkQ) (congrArg (g ∘ₗ · ∘ₗ Y.mkQ) h)
  rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot_of_inverse h), ker_mkQ] at c
  exact ⟨_, c, .of_equiv (quotientEquivOfIsCompl _ _ c.symm).symm⟩

theorem fg (s : Saturated Y) [Module.Finite Aᵐᵒᵖ M] : Y.FG := by
  have := s.isLat
  simpa using Module.FinitePresentation.fg_ker _ Y.mkQ_surjective

theorem fg_inf (s : Saturated Y) (g : X.FG) : (X ⊓ Y).FG := by
  have := Module.Finite.iff_fg.2 g
  simpa using (fg (s.comap X.subtype)).map X.subtype

theorem isLat_of_fg (s : Saturated (⊥ : Submodule Aᵐᵒᵖ M)) (g : X.FG) : IsLat A X :=
  have := Module.Finite.iff_fg.2 g
  .of_saturated (s.of_injective _ X.subtype_injective)

end Saturated

namespace IsLat

theorem of_fg [IsLat A M] (g : X.FG) : IsLat A X := saturated_bot.isLat_of_fg g

theorem of_injective [IsLat A M] [Module.Finite Aᵐᵒᵖ N] (f : N →ₗ[Aᵐᵒᵖ] M) (i : Injective f) : IsLat A N := of_saturated (saturated_bot.of_injective f i)

theorem _root_.QuaternionForms.Saturated.map {f : M →ₗ[Aᵐᵒᵖ] N} (s : Saturated Y) (i : Injective f) (t : Saturated f.range) : Saturated (Y.map f) := fun X h => by
  have e := map_comap_eq_self (t (Rk.zero_trans h (Rk.eq_zero LinearMap.map_le_range)))
  rw [← e] at h ⊢
  exact map_mono (s (by rwa [Rk.map_eq i] at h))

theorem of_quotient (Y : Submodule Aᵐᵒᵖ M) [IsLat A Y] [IsLat A (M ⧸ Y)] : IsLat A M :=
  have := Module.Finite.of_submodule_quotient Y
  of_saturated (by simpa using saturated_bot.map Y.subtype_injective (by simpa using saturated_of_isLat))

theorem quotient_map {f : M →ₗ[Aᵐᵒᵖ] N} (i : Injective f) (Y : Submodule Aᵐᵒᵖ M) [IsLat A (M ⧸ Y)] [IsLat A (N ⧸ f.range)] : IsLat A (N ⧸ Y.map f) := by
  have : Module.Finite Aᵐᵒᵖ (f.range.map (Y.map f).mkQ) := by rw [← range_mapQ Y _ f (le_comap_map ..)]; infer_instance
  have := of_equiv (quotientQuotientEquivQuotient (Y.map f) f.range LinearMap.map_le_range)
  have := Module.Finite.of_submodule_quotient (f.range.map (Y.map f).mkQ)
  exact (saturated_of_isLat.map i saturated_of_isLat).isLat

variable [IsLat A M] [IsLat A N]

theorem injective_of_surjective {f : M →ₗ[Aᵐᵒᵖ] N} (s : Surjective f) (h : Rk (⊤ : Submodule Aᵐᵒᵖ M) ⊥ ≤ Rk (⊤ : Submodule Aᵐᵒᵖ N) ⊥) : Injective f :=
  LinearMap.ker_eq_bot.1 (saturated_bot.eq_of_le' bot_le le_top (by rwa [Rk.top_ker s]) (by simp)).symm

theorem _root_.QuaternionForms.Bezout.Rk_power (n : ℕ) (a : A) : Rk (⊤ : Submodule Aᵐᵒᵖ (Fin n → A ⧸ img a)) ⊥ = n * .ofReal (1 - rkOf a) := by
  simpa using Rk.pi (fun _ : Fin n => (⊤ : Submodule Aᵐᵒᵖ (A ⧸ img a))) fun _ => ⊥

theorem exists_surjective (h : Rk (⊤ : Submodule Aᵐᵒᵖ M) ⊥ ≤ Rk (⊤ : Submodule Aᵐᵒᵖ N) ⊥) : ∃ p : N →ₗ[Aᵐᵒᵖ] M, Surjective p := by
  obtain ⟨n, z, ⟨e, i, ⟨p⟩⟩, f, j, ⟨q⟩⟩ := ((Filter.eventually_ne_atTop 0).and <|
    (eventually_equiv (A := A) (M := M) saturated_bot).and (eventually_equiv (A := A) (M := N) saturated_bot)).exists
  rw [Rk.congr p, Rk.congr q, Rk_power, Rk_power, ENNReal.mul_le_mul_iff_right (by simpa) (by simp), ENNReal.ofReal_le_ofReal_iff (by simp)] at h
  obtain ⟨u, w, k⟩ := exists_unit_of_le (x := incl (1 - e)) j (by rw [← rkOf_eq, rkOf_one_sub i]; linarith)
  let g := (img f).mapQ (img e) (DistribSMul.toLinearMap Aᵐᵒᵖ A u) (by rw [img_le, img_eq_ker i]; exact incl_injective (by simpa using k))
  have : Surjective g := .of_comp (g := (img f).mkQ) ((img e).mkQ_surjective.comp w.unit.mulLeft.surjective)
  exact ⟨p.symm.toLinearMap ∘ₗ g.compLeft _ ∘ₗ q.toLinearMap, p.symm.surjective.comp (this.comp_left.comp q.surjective)⟩

theorem nonempty_equiv (h : Rk (⊤ : Submodule Aᵐᵒᵖ M) ⊥ = Rk (⊤ : Submodule Aᵐᵒᵖ N) ⊥) : Nonempty (M ≃ₗ[Aᵐᵒᵖ] N) :=
  let ⟨p, s⟩ := exists_surjective h.ge; ⟨.ofBijective p ⟨injective_of_surjective s h.le, s⟩⟩

theorem exists_split (h : Rk (⊤ : Submodule Aᵐᵒᵖ M) ⊥ ≤ Rk (⊤ : Submodule Aᵐᵒᵖ N) ⊥) :
    ∃ (i : M →ₗ[Aᵐᵒᵖ] N) (p : N →ₗ[Aᵐᵒᵖ] M), ∀ x, p (i x) = x :=
  let ⟨p, s⟩ := exists_surjective h; let ⟨i, e⟩ := Module.projective_lifting_property p .id s; ⟨i, p, LinearMap.congr_fun e⟩

theorem exists_split_chain [Finite ι] [LinearOrder ι] {X : ι → Submodule Aᵐᵒᵖ M} (m : Monotone X) (s : ∀ i, Saturated (X i)) :
    ∃ p : ι → Module.End Aᵐᵒᵖ M, (∀ i, (p i).range = X i) ∧ ∀ i j, p i * p j = p (min i j) := by
  have := Fintype.ofFinite ι
  have e i : ∃ q : Module.End Aᵐᵒᵖ M, LinearMap.IsProj (X i) q :=
    let ⟨Y, c, _⟩ := (s i).exists_isCompl; ⟨(X i).projection Y c.symm, by simp, by simp⟩
  suffices ∀ T : Finset ι, ∃ p : ι → Module.End Aᵐᵒᵖ M, (∀ i, LinearMap.IsProj (X i) (p i)) ∧ ∀ j ∈ T, ∀ i ≤ j, ∀ x, p i (p j x) = p i x by
    obtain ⟨p, h, k⟩ := this .univ
    refine ⟨p, fun i => (h i).range, fun i j => LinearMap.ext fun x => ?_⟩
    obtain l | l := le_total i j
    · simp [l, k]
    · simpa [l] using (h i).2 _ (m l ((h j).1 x))
  intro T
  induction T using Finset.induction_on_max with
  | empty => simpa [Classical.skolem] using e
  | insert a T l r =>
    obtain ⟨p, h, k⟩ := r
    have f {i j} (l : j ≤ i) x : p i (p j x) = p j x := (h i).2 _ (m l ((h j).1 x))
    refine ⟨fun i => if i ≤ a then p i * p a else p i, fun i => ?_, Finset.forall_mem_insert .. |>.2 ⟨by simp +contextual [f], fun j t i c => ?_⟩⟩
    · dsimp only; split_ifs with c
      exacts [⟨fun _ => (h i).1 _, fun x t => by simp [(h a).2 x (m c t), (h i).2 x t]⟩, h i]
    · simp [(l j t).le, c.trans (l j t).le, f, k j t i c]

end IsLat

theorem Saturated.exists_between [IsLat A M] (s : Saturated Y) (t : Saturated X) (l : Y ≤ X) {r} (h : r ≤ Rk X Y) :
    ∃ Z, Saturated Z ∧ Y ≤ Z ∧ Z ≤ X ∧ Rk Z Y = r := by
  have := IsLat.of_fg t.fg
  have := Saturated.isLat (s.comap X.subtype)
  obtain ⟨d, e⟩ := le_iff_exists_add'.1 h
  lift d to NNReal using (ENNReal.add_ne_top.1 (e ▸ Rk.ne_top X Y)).1
  obtain ⟨n, p⟩ := exists_nat_gt (d : ℝ)
  obtain ⟨c, i, q⟩ := exists_idempotent (Small A) (r := 1 - d / n) (sub_nonneg.2 (div_le_one_of_le₀ p.le (by simp))) (sub_le_self _ (by positivity))
  have := (saturated_img (IsIdempotentElem.map i const.toRingHom)).isLat
  have k := Rk_power n (const.toRingHom c)
  rw [rkOf_hom, q, sub_sub_cancel, ← nsmul_eq_mul, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (d.2.trans_lt p).ne', ENNReal.ofReal_coe_nnreal] at k
  obtain ⟨f, o⟩ := IsLat.exists_surjective (N := X ⧸ Y.comap X.subtype) (k.trans_le (by simp [Rk.top_comap_subtype, e]))
  let g := f ∘ₗ mkQ _
  have m : Y ≤ g.ker.map X.subtype := fun y m => ⟨⟨y, l m⟩, LinearMap.ker_le_ker_comp _ f (by simpa), rfl⟩
  refine ⟨g.ker.map X.subtype, Saturated.map (saturated_bot.comap g) X.subtype_injective (by simpa), m, map_subtype_le .., ?_⟩
  rwa [← Rk.add_of_le (map_subtype_le ..) m, ← Rk.top_comap_subtype X, comap_map_eq_of_injective X.subtype_injective,
    Rk.top_ker (f := g) (o.comp (mkQ_surjective _)), k, ENNReal.add_right_inj (by simp)] at e

theorem finitePresentation_of_injective [Module.FinitePresentation Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ N] (f : N →ₗ[Aᵐᵒᵖ] M) (i : Injective f) :
    Module.FinitePresentation Aᵐᵒᵖ N := by
  obtain ⟨n, p, s⟩ := (eventually_surjective A M).exists
  have k := Module.FinitePresentation.fg_ker p s
  rw [← inf_eq_right.2 (p.ker_le_comap (p := f.range))] at k
  have := IsLat.of_fg (fg_of_fg_map_of_fg_inf_ker p (by rw [map_comap_eq_of_surjective s]; exact fg_range f) k)
  have := Module.finitePresentation_of_surjective (p.submoduleComap f.range) (p.submoduleComap_surjective_of_surjective _ s)
    (fg_of_fg_map_injective _ (subtype_injective _) (by rwa [LinearMap.submoduleComap, LinearMap.ker_restrict, map_comap_subtype]))
  exact .of_equiv (LinearEquiv.ofInjective f i).symm

theorem Bezout.fg_ker [Module.FinitePresentation Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ N] (f : N →ₗ[Aᵐᵒᵖ] M) : f.ker.FG := by
  have := finitePresentation_of_injective _ f.range.subtype_injective
  simpa using Module.FinitePresentation.fg_ker _ f.surjective_rangeRestrict

theorem fg_comap [Module.FinitePresentation Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ N] (f : N →ₗ[Aᵐᵒᵖ] M) (h : Y.FG) : (Y.comap f).FG := by
  have := Module.finitePresentation_of_surjective _ Y.mkQ_surjective (by simpa)
  simpa [LinearMap.ker_comp] using fg_ker (Y.mkQ ∘ₗ f)

theorem fg_inf_of_quotient [Module.FinitePresentation Aᵐᵒᵖ (M ⧸ Y)] (g : X.FG) : (X ⊓ Y).FG := by
  have := Module.Finite.iff_fg.2 g
  simpa [LinearMap.ker_comp] using (fg_ker (Y.mkQ ∘ₗ X.subtype)).map X.subtype

theorem fg_inf [Module.FinitePresentation Aᵐᵒᵖ M] (g : X.FG) (h : Y.FG) : (X ⊓ Y).FG :=
  have := Module.finitePresentation_of_surjective _ Y.mkQ_surjective (by simpa)
  fg_inf_of_quotient g

theorem finitePresentation_sup [Module.FinitePresentation Aᵐᵒᵖ (M ⧸ Y)] (g : X.FG) : Module.FinitePresentation Aᵐᵒᵖ (M ⧸ X ⊔ Y) :=
  Module.finitePresentation_of_surjective _ (factor_surjective (le_sup_right : Y ≤ X ⊔ Y)) (by simpa [factor, ker_mapQ] using g.map Y.mkQ)

theorem finitePresentation_inf [Module.FinitePresentation Aᵐᵒᵖ (M ⧸ X)] [Module.FinitePresentation Aᵐᵒᵖ (M ⧸ Y)] [Module.Finite Aᵐᵒᵖ (M ⧸ X ⊓ Y)] :
    Module.FinitePresentation Aᵐᵒᵖ (M ⧸ X ⊓ Y) :=
  finitePresentation_of_injective ((X ⊓ Y).liftQ (X.mkQ.prod Y.mkQ) (by simp)) (LinearMap.ker_eq_bot.1 (ker_liftQ_eq_bot _ _ _ (by simp)))

end QuaternionForms
