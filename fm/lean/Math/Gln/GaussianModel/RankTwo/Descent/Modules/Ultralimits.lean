import Gln.GaussianModel.RankTwo.Descent.Modules.LimitsFromTests
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Basic

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] (S : GenericSurface Ω) (f : SitedFieldEmbedding S.const.lin k) {I J : Type} {𝒰 : Ultrafilter I} {K : I → Lin}
  [∀ i, Tensor (K i)] {l : Filter J} {L : J → Lin} [∀ j, Sited (L j)] [Unbounded l] [∀ j, Summands (L j)] {T R : Set Site}
set_option linter.unusedSectionVars false

theorem exists_limit_rep_ultralimit [Complete k] [IsRich k] (e : J → I) (ρ : ∀ j, Galois.Point (K (e j)) (L j)) (x : Galois.Point (FieldUltraproduct 𝒰 K) k)
    (surj : ∀ {ι : Type} [Finite ι] (Y : k.Sub ι), ∃ X, x X = Y)
    (test : ∀ {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) (X : ∀ i, (K i).Sub ι) [HasLim X],
      Tendsto (fun j => rk ((ρ j (X (e j))).map m)) l (𝓝 (rk ((x (ulim 𝒰 X)).map m)))) :
    ∃ V : Limit l L k, ∀ {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X], V.Rep (x (ulim 𝒰 X)) fun j => ρ j (X (e j)) := by
  let R {ι : Type} [Finite ι] (Y : k.Sub ι) (y : ∀ j, (L j).Sub ι) := ∃ (α : Type) (_ : Finite α) (m : Mat ι α) (X : ∀ i, (K i).Sub α) (_ : HasLim X),
    Y = (x (ulim 𝒰 X)).comap m ∧ y = fun j => (ρ j (X (e j))).comap m
  have r {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X] : R (x (ulim 𝒰 X)) fun j => ρ j (X (e j)) := ⟨ι, ‹_›, 1, X, ‹_›, by simp⟩
  let W : Meets l L k := by
    refine ⟨R, fun {ι} _ => by simpa using r (ι := ι) fun _ => ⊥, ?_, ?_, ?_, ?_⟩
    · rintro ι _ _ _ _ _ ⟨α, _, m, X, _, rfl, rfl⟩ ⟨β, _, n, Y, _, rfl, rfl⟩
      exact ⟨_, inferInstance, m.pair n, fun i => (X i).prod (Y i), inferInstance, by ext; simp, by ext; simp⟩
    · rintro ι κ _ _ n _ _ ⟨α, _, m, X, _, rfl, rfl⟩
      exact ⟨α, ‹_›, m.comp n, X, ‹_›, by simp [Lin.Sub.comap_comap]⟩
    · rintro ι _ g _ _ ⟨α, _, m, X, _, rfl, rfl⟩
      exact ⟨α, inferInstance, m, fun i => perm g (X i), inferInstance, by simp⟩
    · rintro ι _ _ _ ⟨α, _, m, X, _, rfl, rfl⟩
      have e {L : Lin} (Y : L.Sub α) : (Lin.Sub.prod ⊤ Y).map (m.comp .fst + .snd : Mat (ι ⊕ α) α) = Lin.Sub.map m ⊤ ⊔ Y := by ext; simp [Sum.exists_sum, Lin.Sub.mem_sup]
      have h := ((test (m.comp .fst + .snd : Mat (ι ⊕ α) α) fun i => .prod (⊤ : (K i).Sub ι) (X i)).sub (test (1 : Mat α α) X)).const_sub (Nat.card ι : ℝ)
      simp only [ultralimit_prod₂, ultralimit_top₂, Lax.map_prod, Lax.map_top, @e k, @e (L _)] at h
      simpa [rk_comap, exc] using h
  obtain ⟨V, h⟩ := W.images.exists_limit (fun _ => ((rich_top (Ω := k)).exists_isCompl auxiliaryOperator_top).imp fun _ => And.right) fun Y ε p => by
    obtain ⟨Y, rfl⟩ := surj Y
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq Y
    have := HasLim.comp X e
    exact ⟨_, _, HasLim.point ρ, W.rep_images (r X), by simp [p.le]⟩
  exact ⟨V, fun X _ => h.2 (W.images.near (W.rep_images (r X)))⟩

theorem exists_generic_stages_of_tendsto {P : J → Type} {w : ∀ j, Weight (P j)} (V : Limit l L k) (v : ∀ x : Σ j, P j, Member → (L x.1).Sub Unit) [∀ m, HasLim (v · m)]
    (h : ∀ ⦃α : Type⦄ [Finite α] (p : α → Perm Site) (g C), ∃ c, V.Rep C c ∧ Tendsto (fun j => w j fun z => |exc (c j) (blockOf (v ⟨j, z⟩) p g) -
      exc (Fun.const k C) (blockOf (fun m => Fun.map f (S.toFun (S.member m))) p g)|) l (𝓝 0)) :
    ∃ 𝒮 : Stages S f l L w, 𝒮.const = V ∧ 𝒮.Generic ∧ ∀ m, 𝒮.value.Rep (S.member m) (v · m) := exists_stages S f V v fun α _ p g C => by
  obtain ⟨c, r, t⟩ := h p g C
  refine ⟨c, r, ?_⟩
  simpa only [excess_eq_rank_sub_rank_inf₂, Function.comp, Emb.rk_eq, sub_sub_cancel, inf_comm] using
    ((V.rk r).comp tendsto_fst_inMean).sub (tendsto_inMean (f := fun x => exc (c x.1) (blockOf (v x) p g)) t (bdd_excess_family ..))

theorem exists_normal {ι : Type} [Finite ι] {A : Ω.Sub ι} {ε : ℝ} (c : T.Countable) (o : On Tᶜ A) (e : 0 < ε) :
    ∃ (α : Type) (_ : Finite α) (p : α → Perm Site) (m : α → Member) (E : S.const.lin.Sub _), (∀ a, Disjoint T (p a '' S.sites)) ∧ On Tᶜ E ∧
      dist A ((S.const.incl E).relImage (blockOf S.member p m)) ≤ ε := by
  obtain ⟨_, y, d⟩ := S.exists_formula A e
  obtain ⟨⟨α, g, _, x⟩, rfl⟩ := Class.adjoin_iff_expr.1 y
  obtain ⟨E, rfl⟩ := S.const.exists_incl x
  obtain ⟨⟨U, sub, cU, o⟩, V, cV, oE⟩ := And.intro (On.exists_countable o) (exists_on E)
  obtain ⟨h, fix, new⟩ := exists_perm_disjoint cU (cV.union (Set.countable_iUnion fun a => S.countable.image (g a).1)) c (by sites)
  rw [Set.image_union, Set.disjoint_union_right, Set.image_iUnion, Set.disjoint_iUnion_right] at new
  rw [← (perm h).dist_eq, On.fixed o fix] at d
  exact ⟨α, ‹_›, fun a => h * (g a).1, (g · |>.2), perm h E, fun a => by simpa [Set.image_image] using new.2 a, On.compl (On.image oE h) new.1,
    by simpa [Expr.eval, allCopies, blockOf, perm_mul] using d.le⟩

variable {P : I → Type}

instance (τ : Target K P T) : HasLim τ.N := .of_on τ.countable τ.on
instance (τ : Target K P T) (i) : HasLim (τ.ker i) := .of_on τ.countable (τ.on_ker i)

abbrev Target.targetSample (τ : Target K P T) (i) : Samp (K i) (P i) := RankTwoForms.sampledSystem₂ (τ.N i) (τ.ker i)

def plain {K : Lin} [Tensor K] {P : Type} (v : P → Member → K.Sub Unit) (s : Multiset Member) : Samp K P := (s.map fun m => sampledSystem₂ ⊤ (v · m)).prod

variable (v : ∀ i, P i → Member → (K i).Sub Unit)

inductive IsCopy : Multiset Member → Set Site → Ω.Sub Unit → (∀ i, P i → (K i).Sub Unit) → Prop
  | zero : IsCopy 0 ∅ ⊥ fun _ _ => ⊥
  | member (g : Perm Site) (m) : IsCopy {m} (g '' S.sites) (perm g (S.member m)) fun i z => perm g (v i z m)
  | add {s t R T A B a b} : IsCopy s R A a → IsCopy t T B b → Disjoint R T → IsCopy (s + t) (R ∪ T) (A ⊔ B) fun i z => a i z ⊔ b i z

namespace IsCopy
variable {S v} {s : Multiset Member} {A : Ω.Sub Unit} {a : ∀ i, P i → (K i).Sub Unit} (h : IsCopy S v s R A a) (o : ∀ i z m, On S.sites (v i z m))
include h

theorem countable : R.Countable := by induction h <;> simp [*, S.countable.image]

theorem on : On R A := by
  induction h with
  | zero => exact Class.bot _
  | member g m => exact On.image (S.on_member m) g
  | add _ _ _ a b => exact Class.sup _ (On.inl a) (On.inr b)

theorem sys : Maass.sys ⊤ A = S.prod s := by
  induction h with
  | zero => rfl
  | member g m => simpa [Members.sys] using sys_perm g ⊤ (S.member m)
  | add h h' d a b => rw [S.prod_add, ← a, ← b, sys_mul_of_disjoint d (Class.top _) h.on (Class.top _) h'.on, inf_idem]

theorem rank : (S.prod s).rank = 1 - rk A := by simp [← h.sys, excess_of_ge₂]

include o

theorem on_value (i z) : On R (a i z) := by
  induction h with
  | zero => exact Class.bot _
  | member g m => exact On.image (o i z m) g
  | add _ _ _ a b => exact Class.sup _ (On.inl a) (On.inr b)

theorem sample_top_eq_plain (i) : RankTwoForms.sampledSystem₂ ⊤ (a i) = plain (v i) s := by
  induction h with
  | zero => rfl
  | member g m =>
    have := HasLim.of_on S.countable (o i · m)
    simpa [plain] using (sample_eq_iff.2 ⟨g, by simp⟩ : RankTwoForms.sampledSystem₂ ⊤ (v i · m) = RankTwoForms.sampledSystem₂ ⊤ fun z => perm g (v i z m)).symm
  | add h h' d a b =>
    have := HasLim.of_on h.countable (h.on_value o i); have := HasLim.of_on h'.countable (h'.on_value o i)
    simpa [a, b, plain] using (sampled_mul_of_disjoint d (Class.top _) (h.on_value o i) (Class.top _) (h'.on_value o i)).symm

theorem rk_value (r : ∀ i z m, rk (v i z m) = 1 / 2) (i z) : rk (a i z) = rk A := by
  induction h with
  | zero => simp [rk_bot]
  | member g m => simp [r, Members.member, S.rk_coord]
  | add h h' d a b => rw [(On.indep h.on h'.on d).rk_sup, (On.indep (h.on_value o i z) (h'.on_value o i z) d).rk_sup, a, b]

end IsCopy

theorem exists_isCopy (s) (c : T.Countable) : ∃ R A a, IsCopy S v s R A a ∧ Disjoint T R := by
  induction s using Multiset.induction with
  | empty => exact ⟨_, _, _, .zero, by simp⟩
  | cons m s ih =>
    obtain ⟨R, A, a, h, d⟩ := ih
    obtain ⟨g, e⟩ := Site.exists_disjoint S.countable (c.union h.countable)
    exact ⟨_, _, _, .add (.member g m) h (by sites), by sites⟩

theorem exists_perm_of_sys {A B : Ω.Sub Unit} (c : T.Countable) (a : On Tᶜ A) (b : On Tᶜ B) (e : sys ⊤ A = sys ⊤ B) :
    ∃ g : Perm Site, (∀ s ∈ T, g s = s) ∧ perm g A = B := by
  obtain ⟨g, -, rfl⟩ := sys_eq_iff.1 e
  obtain ⟨R, s, r, o⟩ := On.exists_countable (On.inter a (on_perm.1 b))
  obtain ⟨h, x, y⟩ := Site.exists_glue₂ c r 1 g (by grind) (by simp; grind)
  exact ⟨h, x, On.congr o y⟩

end RankTwoForms.Descent
