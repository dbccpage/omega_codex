import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankUniqueness.RankCancellation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Rounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.SubmoduleRounding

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

theorem factor (f : U ⟶ V) : Unique.IsExt (cls (kernel f)) (cls U) (cls (Abelian.coimage f)) ∧ (∃ c, Unique.IsExt (cls (Abelian.coimage f)) (cls V) c) ∧
    ∀ a, rowLen a (cls (Abelian.coimage f)) = rank (f.app a) := ⟨isExt_mono (kernel.ι f), ⟨_, isExt_mono (Abelian.factorThruCoimage f)⟩, fun a =>
  ((rank_comp_mono _ ((GrMod.eval _ _ a).map (Abelian.factorThruCoimage f))).trans (rank_of_epi ((GrMod.eval _ _ a).map (Abelian.coimage.π f)))).symm.trans
    (congrArg (rank <| ·.app a) (Abelian.coimage.fac f))⟩

theorem rowLen_cls (a) : rowLen a (cls U) = len (U.obj a) := rfl

theorem isZero_of (l : ∀ a, rowLen a (cls U) = 0) : IsZero U := (IsZero.iff_id_eq_zero _).2 (GrMod.Hom.ext (funext fun a => (len_eq_zero_iff.1 (l a)).eq_of_src ..))

theorem mono_of (f : U ⟶ V) (l : ∀ a, rank (f.app a) = len (U.obj a)) : Mono f :=
  Preadditive.mono_of_isZero_kernel _ (isZero_of fun a => by linarith only [(factor f).1.len a, (factor f).2.2 a, l a, rowLen_cls (U := U) a])

theorem rank_desc (i : U ⟶ V) (p : V ⟶ W) (z) (a) : rank ((cokernel.desc i p z).app a) = rank (p.app a) :=
  (rank_epi_comp ((GrMod.eval _ _ a).map (cokernel.π i)) _).symm.trans (congrArg (rank <| ·.app a) (cokernel.π_desc i p z))

theorem cls_of_mono (f : U ⟶ V) [Mono f] (l : ∀ a, len (V.obj a) = len (U.obj a)) : cls U = cls V :=
  have := Preadditive.epi_of_isZero_cokernel f (isZero_of fun a => left_eq_add.1 ((l a).symm.trans ((isExt_mono f).len a)))
  have := isIso_of_mono_of_epi f; cls_eq.2 ⟨asIso f⟩

instance [HasLengths M] {c} : HasLengths (M.twist c) := fun a => ‹HasLengths M› (a + c)

variable [HasLengths M] [HasLengths M']

variable (M) in
abbrev own := cls (spaces M)

theorem mono_onSpaces (f : M ⟶ M') (i : ∀ a, Function.Injective (f.app a)) : Mono (onSpaces f) := mono_of _ fun a => by
  rw [rank_onSpaces, len_spaces, LinearMap.range_eq_map]; exact congrArg ENNReal.toReal (Submodule.map_bot (f.app a).hom ▸ Rk.map_eq (i a) ⊤ ⊥ :)

theorem moduleClass_eq_of_bijective (f : M ⟶ M') (i : ∀ a, Function.Bijective (f.app a)) : own M = own M' :=
  have := mono_onSpaces f (i · |>.1)
  cls_of_mono (onSpaces f) fun a => .trans (by erw [rank_onSpaces, len_spaces, LinearMap.range_eq_top.2 (i a).2]) (rank_of_mono ((GrMod.eval _ _ a).map (onSpaces f)))

theorem moduleClass_twist_twist {o c g : Deg H} (e : o + c = g) : own ((M.twist c).twist o) = own (M.twist g) :=
  have k {a b a' b'} (p : a = a') (q : b = b') (s) : M.act a b s ≫ eqToHom (congrArg M.obj q) = eqToHom (congrArg M.obj p) ≫ M.act a' b' s := by subst p q; simp
  have e (a) : a + o + c = a + g := by rw [add_assoc, e]
  moduleClass_eq_of_bijective ⟨fun a => eqToHom (congrArg M.obj (e a)), fun _ _ _ => k (e _) (e _) _⟩ fun a => (eqToIso (congrArg M.obj (e a))).toLinearEquiv.bijective

theorem moduleClass_twist_zero {g : Deg H} (e : g = 0) : own (M.twist g) = own M :=
  have k {a b a' b'} (p : a = a') (q : b = b') (s) : M.act a b s ≫ eqToHom (congrArg M.obj q) = eqToHom (congrArg M.obj p) ≫ M.act a' b' s := by subst p q; simp
  have e (a) : a + g = a := by rw [e, add_zero]
  moduleClass_eq_of_bijective ⟨fun a => eqToHom (congrArg M.obj (e a)), fun _ _ _ => k (e _) (e _) _⟩ fun a => (eqToIso (congrArg M.obj (e a))).toLinearEquiv.bijective

def spacesHom : (M ⟶ M') →+ (spaces M ⟶ spaces M') := .mk' onSpaces fun f g => by unfold onSpaces; rw [← Functor.map_add]; exact congrArg _ rfl

theorem spacesHom_comp {Q : Y.Mod H} [HasLengths Q] (f : M ⟶ M') (g : M' ⟶ Q) : spacesHom f ≫ spacesHom g = spacesHom (f ≫ g) := (Rate.Fast.toSpaces.map_comp ..).symm

theorem spacesHom_square {Q Q' : Y.Mod H} [HasLengths Q] [HasLengths Q'] {f : M ⟶ Q} {g : Q ⟶ M'} {f' : M ⟶ Q'} {g' : Q' ⟶ M'} (e : f ≫ g = f' ≫ g') :
    spacesHom f ≫ spacesHom g = spacesHom f' ≫ spacesHom g' := (spacesHom_comp f g).trans ((congrArg spacesHom e).trans (spacesHom_comp f' g').symm)

theorem spacesHom_zero {Q : Y.Mod H} [HasLengths Q] {f : M ⟶ Q} {g : Q ⟶ M'} (e : f ≫ g = 0) : spacesHom f ≫ spacesHom g = 0 :=
  (spacesHom_comp f g).trans ((congrArg spacesHom e).trans spacesHom.map_zero)

theorem moduleClass_power (κ : Type) [Fintype κ] : own (power M κ) = Fintype.card κ • own M := by
  have e := Fintype.equivFin κ
  generalize Fintype.card κ = n at e
  rw [← moduleClass_eq_of_bijective (M := power M (Fin n)) (M' := power M κ) (tuple fun k => entry (e k)) fun _ => e.bijective.comp_right]
  have one {M : Y.Mod H} [HasLengths M] : spacesHom (𝟙 M) = 𝟙 _ := Rate.Fast.toSpaces.map_id _
  let i (a : Fin n) : M ⟶ power M (Fin n) := tuple fun b => if a = b then 𝟙 M else 0
  have k (a b) : i a ≫ entry b = if a = b then 𝟙 M else 0 := rfl
  refine (cls_of_total (spacesHom <| i ·) (spacesHom <| entry ·) (fun a b => by rw [spacesHom_comp, k, apply_ite spacesHom, one, map_zero]) ?_).symm
  simp only [spacesHom_comp, ← map_sum, ← one]
  have l (b) : (∑ a, entry a ≫ i a) ≫ entry b = entry b := by simp [Preadditive.sum_comp, k, comp_ite]
  exact congrArg _ (GrMod.Hom.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun v => funext fun b => congrArg (·.app a v) (l b))))

instance (Z : Products.GradedSubmodules M) : Mono (onSpaces (GradedSubmodules.incl Z)) := mono_onSpaces _ fun _ => Subtype.val_injective

variable (F) in
def Under (k : ℕ) (a : Cls (GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ))) : Prop := ∃ q, Unique.IsExt a (k • cls F) q

theorem Under.sub {k} (f : U ⟶ V) [Mono f] : Under F k (cls V) → Under F k (cls U)
  | ⟨_, T, t, e, i, _⟩ => have := t.mono_f; ⟨_, i ▸ isExt_mono (f ≫ (cls_eq.1 e).some.inv ≫ T.f)⟩

theorem Under.pow {a} (u : Under F 1 a) : ∀ n, Under F n (n • a)
  | 0 => ⟨0, .refl 0⟩
  | n + 1 => ⟨_, by simpa only [succ_nsmul, zero_nsmul, zero_add] using (u.pow n).choose_spec.add u.choose_spec⟩

theorem sum_window {f : ℕ → ℝ} {y} (l : ∀ n ≤ N, f n ≤ y) : ∑ n ∈ Icc 1 N, f n ≤ N * y := by simpa using sum_le_card_nsmul (Icc 1 N) f y fun n m => l n (mem_Icc.1 m).2

theorem Under.fit_of_koszulHomologyLength_le {k y} (u : Under F k (cls U)) (l : k ≤ x) (f : ∀ n ≤ N, Ranks.koszulHomologyLength₃ 𝔸 U (n • 𝔸.h) ≤ y) (s : N * y ≤ x * η) : (setting 𝔸 N F).Fit η x (cls U) :=
  ⟨⟨k, l, u⟩, defect_cls_eq_sum.trans_le ((sum_window f).trans s)⟩

theorem Under.fit_own_mod {k y} {Z : Products.GradedSubmodules M} (u : Under F k (own M)) (l : k ≤ x) (f : ∀ n ≤ N, submoduleKoszulLength 𝔸.cen 𝔸.h Z (n • 𝔸.h) ≤ y) (s : N * y ≤ x * η) :
    (setting 𝔸 N F).Fit η x (own (GradedSubmodules.mod Z)) :=
  (u.sub (onSpaces (GradedSubmodules.incl Z))).fit_of_koszulHomologyLength_le l (fun n m => (Values.flaw_spaces_le_flaw_top ..).trans (by rw [submoduleKoszulLength_top_mod 𝔸.mem]; exact f n m)) s

theorem len_mod (Z : Products.GradedSubmodules M) (a) : rowLen a (own (GradedSubmodules.mod Z)) = dm (Z.1 a) := len_spaces.trans (length_top_subtype _)

def inclusion {A : Products.GradedSubmodules M} {Z : Products.GradedSubmodules M'} (f : M ⟶ M') (l : A ≤ pre f Z) : GradedSubmodules.mod A ⟶ GradedSubmodules.mod Z :=
  ⟨fun a => ModuleCat.ofHom ((f.app a).hom.restrict (l a)), fun a b s => ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (congrArg (· v.1) (f.comm a b s)))⟩

theorem exists_square {U' V'} (i : U ⟶ V) (i' : U' ⟶ V') [Mono i] [Mono i'] {u f} (w : i ≫ f = u ≫ i') {p : V' ⟶ W} (z : i' ≫ p = 0) : ∃ q q' k m c,
    Unique.IsExt (cls U) (cls V) q ∧ Unique.IsExt (cls U') (cls V') q' ∧ Unique.IsExt k q m ∧ Unique.IsExt m q' c ∧ ∀ a, rank ((f ≫ p).app a) ≤ rowLen a m := by
  obtain ⟨x, ⟨c, y⟩, r⟩ := factor (cokernel.map i i' u f w)
  refine ⟨_, _, _, _, _, isExt_mono i, isExt_mono i', x, y, fun a => ?_⟩
  rw [r, show f ≫ p = cokernel.π i ≫ cokernel.map i i' u f w ≫ cokernel.desc i' p z by simp]
  exact (rank_comp_le_right ..).trans (rank_comp_le_left ..)

omit [HasLengths M] [HasLengths M'] in
theorem inclusion_square {A Z : Products.GradedSubmodules M} {A' Z' : Products.GradedSubmodules M'} (f : M ⟶ M') (l : A ≤ Z) (l' : A' ≤ Z') (u : A ≤ pre f A') (v : Z ≤ pre f Z') :
    inclusion (𝟙 M) (Z := Z) l ≫ inclusion f v = inclusion f u ≫ inclusion (𝟙 M') (Z := Z') l' ∧ inclusion (𝟙 M') (Z := Z') l' ≫ GradedSubmodules.incl Z' ≫ GradedSubmodules.proj A' = 0 :=
  ⟨GrMod.hom_ext fun _ => rfl, GrMod.hom_ext fun a => ModuleCat.hom_ext (LinearMap.ext fun v : A'.1 a => (Submodule.Quotient.mk_eq_zero (A'.1 a)).2 v.2)⟩

theorem dm_range_mkQ_comp_eq_ex {K A B : Type} [GaussianFoundations.Laurent.OpField K] [AddCommGroup A] [Module Kᵐᵒᵖ A] [AddCommGroup B] [Module Kᵐᵒᵖ B] (f : A →ₗ[Kᵐᵒᵖ] B) (Z : Submodule Kᵐᵒᵖ A)
    (W : Submodule Kᵐᵒᵖ B) : dm (W.mkQ ∘ₗ f ∘ₗ Z.subtype).range = ex (W ⊔ Z.map f) W := by
  rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
  exact .trans (congrArg ENNReal.toReal (by simpa [Rk.eq_zero (inf_le_right (a := Z.map f) (b := W))] using Rk.map_add_comap (f := W.mkQ) (Y' := ⊥) W.ker_mkQ.ge (Z.map f))) (Rk.real_self_sup ..).symm

theorem exists_link {A Z : Products.GradedSubmodules M} {A' Z' : Products.GradedSubmodules M'} (f : M ⟶ M') (l : A ≤ Z) (l' : A' ≤ Z') (u : A ≤ pre f A') (v : Z ≤ pre f Z')
    (small : ∀ n ≤ N, letI a := n • 𝔸.h; ex (Z'.1 a) (A'.1 a ⊔ (Z.1 a).map (f.app a).hom) ≤ δ ∧ ex (Z.1 a) (A.1 a) - ex (Z'.1 a) (A'.1 a) ≤ δ) (le : N * (3 * δ) ≤ x) :
    ∃ q q', Unique.IsExt (own (GradedSubmodules.mod A)) (own (GradedSubmodules.mod Z)) q ∧ Unique.IsExt (own (GradedSubmodules.mod A')) (own (GradedSubmodules.mod Z')) q' ∧ (setting 𝔸 N F).Near x q q' := by
  have _ : Mono (spacesHom (inclusion (𝟙 M) (Z := Z) l)) := mono_onSpaces _ fun a => Submodule.inclusion_injective (l a)
  have _ : Mono (spacesHom (inclusion (𝟙 M') (Z := Z') l')) := mono_onSpaces _ fun a => Submodule.inclusion_injective (l' a)
  have square := inclusion_square f l l' u v
  obtain ⟨q, q', k, m, c, e, e', p, p', r⟩ := exists_square (spacesHom (inclusion (𝟙 M) (Z := Z) l)) (spacesHom (inclusion (𝟙 M') (Z := Z') l'))
    (u := spacesHom (inclusion f u)) (f := spacesHom (inclusion f v)) (p := spacesHom (GradedSubmodules.incl Z' ≫ GradedSubmodules.proj A'))
    (spacesHom_square square.1) (spacesHom_zero square.2)
  refine ⟨q, q', e, e', k, m, c, p, p', le_trans ?_ le⟩
  simp only [setting, AddMonoidHom.finsetSum_apply, ← sum_add_distrib]
  refine sum_window fun n i => ?_
  replace small := small n i
  generalize n • 𝔸.h = a at small
  rw [spacesHom_comp] at r
  have arith {a z a' z' q q' k m c w x y s t : ℝ} (_ : z = a + q) (_ : z' = a' + q') (_ : q = k + m) (_ : q' = m + c) (_ : x = z - a) (_ : y = z' - a') (_ : s = z' - w)
      (_ : t = w - a') (_ : t ≤ m) (_ : s ≤ δ ∧ x - y ≤ δ) : k + c ≤ 3 * δ := by clear small le; linarith
  exact arith (by rw [← len_mod, ← len_mod]; exact e.len a) (by rw [← len_mod, ← len_mod]; exact e'.len a) (p.len a) (p'.len a) (ex_of_le (l a)) (ex_of_le (l' a))
    (ex_of_le (sup_le (l' a) (Submodule.map_le_iff_le_comap.2 (v a)))) (ex_of_le le_sup_left)
    (((rank_onSpaces (inclusion f v ≫ GradedSubmodules.incl Z' ≫ GradedSubmodules.proj A')).trans (dm_range_mkQ_comp_eq_ex (f.app a).hom (Z.1 a) (A'.1 a))).ge.trans (r a)) small

theorem has_pow {a} (f : (setting 𝔸 N F).Fit δ x a) (δ0 : 0 < δ) (η0 : 0 ≤ η) (n : ℕ) : (setting 𝔸 N F).Has δ η (n * x) (Pi.single (n • a) 1 - (n : ℝ) • Pi.single a 1) := by
  have k : (setting 𝔸 N F).Fit δ (n * x) (n • a) := by
    induction n with
    | zero => exact .zero (by simp) δ0.le
    | succ n ih => rw [Nat.cast_succ, add_one_mul]; exact ih.add f
  have z := Setting.Fit.zero (S := setting 𝔸 N F) k.nonneg δ0.le
  have e : Unique.IsExt (n • a) (n • a) 0 := cls_surjective.forall (p := fun a => Unique.IsExt a a 0) |>.2 (fun U => cls_zero (isZero_cokernel_of_epi (𝟙 U)) ▸ isExt_mono (𝟙 U)) _
  refine (congrArg _ (funext fun c => ?_)).mp (Setting.Pair.has (P := {n • a}) (Q := .replicate n a) δ0 η0
    ⟨0, _, _, 0, _, _, 0, 0, ⟨.refl _, .refl _, 0, _, 0, .refl _, e, by simpa using z.2⟩, ⟨z, k, z, k⟩, by simpa using z.2, .zero k.nonneg η0, by simp⟩)
  simp [Multiset.count_singleton, Multiset.count_replicate, Pi.single_apply, eq_comm]

end FormsAsCovers.Summit.Robustness.Unique
