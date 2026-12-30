import Gln.GaussianModel.RankTwo.Heights.Basic
import Gln.GaussianModel.RankTwo.Heights.MarkovInequality
import Gln.GaussianModel.RankTwo.Heights.Sizes.Formula
import Gln.GaussianModel.RankTwo.Points.Values.Symmetry

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Lin.Sub Points ValuedField

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]
  {A A' : (Fun E).Sub ι} {T U : Set Site} {N : E.Sub ι}

namespace Huge
variable (ℋ : Huge S j) (u : MainLog)

theorem emb_comp : (ℋ.emb u).comp j = ((ℋ.emb 0).comp j).comp (Symmetry.act S (ratio u)).const := by
  refine SitedFieldEmbedding.ext fun ι _ X => ?_
  have e : S.const.toLin (S.act (ratio u) (S.const.incl X)) = (Symmetry.act S (ratio u)).const X :=
    (congrArg _ ((Symmetry.act S (ratio u)).incl_const X).symm).trans (SubField.toLin_incl ..)
  simpa [e] using ℋ.emb_act u (S.const.incl_mem X)

theorem generic_sample {w} (h : ℋ.Q.IsGeneric w) : (ℋ.sample u).IsGeneric w := by
  have k f (e : f = ((ℋ.emb 0).comp j).comp (Symmetry.act S (ratio u)).const) :
      Sample.IsGeneric (f := f) ⟨ℋ.Q.P, (ℋ.sample u).value, (ℋ.sample u).on_value, (ℋ.sample u).rk_value⟩ w := by
    subst e; exact h.twist (.act S (ratio u))
  exact k _ (ℋ.emb_comp u)

theorem generic_points : (ℋ.sample u).IsGeneric ℋ.Q.w := ℋ.generic_sample u ℋ.Q.generic
theorem generic_gauss : (ℋ.sample u).IsGeneric ℋ.γ := ℋ.generic_sample u ℋ.generic

theorem tendsToType : TendsToType (ℋ.Q.w.ae ⊔ ℋ.γ.ae) (fun _ => (Fun.const ℋ.K).invOn) (ℋ.sample u).value fun m => fnOver S ((ℋ.emb u).comp j) (S.member m) :=
  fun _ _ p m C c => ((ℋ.generic_points u).type p m C c).sup ((ℋ.generic_gauss u).type p m C c)

variable {ℋ u} {B B' : ℋ.Q.P → ℋ.K.Sub ι}

theorem values_fn_iff {X : Ω.Sub ι} : ℋ.Values u (fn S j X) B ↔ HasLim B ∧
    ℋ.Q.Values ℋ.Q.w (fnOver S ((ℋ.emb 0).comp j) (S.act (ratio u) X)) B ∧ ℋ.Q.Values ℋ.γ (fnOver S ((ℋ.emb 0).comp j) (S.act (ratio u) X)) B := by
  have k {w} (h : ℋ.Q.IsGeneric w) f (e : f = ((ℋ.emb 0).comp j).comp (Symmetry.act S (ratio u)).const) :
      Sample.Values (f := f) ⟨ℋ.Q.P, (ℋ.sample u).value, (ℋ.sample u).on_value, (ℋ.sample u).rk_value⟩ w (fnOver S f X) B ↔
        ℋ.Q.Values w (fnOver S ((ℋ.emb 0).comp j) (S.act (ratio u) X)) B := by
    subst e; exact h.values_twist (.act S (ratio u))
  rw [← k ℋ.Q.generic _ (ℋ.emb_comp u), ← k ℋ.generic _ (ℋ.emb_comp u), ← map_fn]
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem values_act_iff {X : Ω.Sub ι} : ℋ.Values u (fn S j X) B ↔ ℋ.Values 0 (fn S j (S.act (ratio u) X)) B := by
  have : ratio 0 = 1 := by ext : 1 <;> simp [ratio, funext_iff, Prod.mk_zero_zero]
  rw [values_fn_iff, values_fn_iff, this]; simp

namespace Values

theorem of_tracks [HasLim B] (h : Tracks (ℋ.Q.w.ae ⊔ ℋ.γ.ae) (fun _ => (Fun.const ℋ.K).invOn) (ℋ.sample u).value
    (fun m => fnOver S ((ℋ.emb u).comp j) (S.member m)) B (Fun.map (ℋ.emb u) A)) : ℋ.Values u A B := ⟨‹_›, h.of_le le_sup_left, h.of_le le_sup_right⟩

protected theorem const (X : E.Sub ι) : ℋ.Values u (Fun.const E X) fun _ => ℋ.emb u X :=
  by refine ⟨inferInstance, ?_, ?_⟩ <;> rw [map_const] <;> exact Sample.values_const _ _ _

protected theorem member (m) : ℋ.Values u (fn S j (S.member m)) (ℋ.Q.value · (m * ratio u)) :=
  of_tracks (by rw [map_fn]; exact .gen m)

theorem formula (e : Formula E ι Member) : ℋ.Values u (e.generic S j) fun z => e.eval (ℋ.emb u) ((ℋ.sample u).value z) :=
  have : HasLim fun z : (ℋ.sample u).P => e.eval (ℋ.emb u) ((ℋ.sample u).value z) := e.hasLim _
  of_tracks (e.tracks (ℋ.sample u) _)

protected theorem top : ℋ.Values u (⊤ : (Fun E).Sub ι) fun _ => ⊤ := by simpa using Values.const (ℋ := ℋ) (u := u) (⊤ : E.Sub ι)
protected theorem bot : ℋ.Values u (⊥ : (Fun E).Sub ι) fun _ => ⊥ := by simpa using Values.const (ℋ := ℋ) (u := u) (⊥ : E.Sub ι)

section
variable (h : ℋ.Values u A B)
include h

protected theorem inf (k : ℋ.Values u A' B') : ℋ.Values u (A ⊓ A') fun z => B z ⊓ B' z :=
  have := h.1; have := k.1; ⟨inferInstance, by simpa using h.2.inf k.2, by simpa using h.3.inf k.3⟩

protected theorem sup (k : ℋ.Values u A' B') : ℋ.Values u (A ⊔ A') fun z => B z ⊔ B' z :=
  have := h.1; have := k.1; ⟨inferInstance, by simpa using h.2.sup k.2, by simpa using h.3.sup k.3⟩

protected theorem map (f : Mat ι κ) : ℋ.Values u (A.map f) fun z => (B z).map f :=
  have := h.1; ⟨inferInstance, by simpa using h.2.map f, by simpa using h.3.map f⟩

protected theorem comap (f : Mat κ ι) : ℋ.Values u (A.comap f) fun z => (B z).comap f :=
  have := h.1; ⟨inferInstance, by simpa using h.2.comap f, by simpa using h.3.comap f⟩

protected theorem perm (g) : ℋ.Values u (perm g A) fun z => perm g (B z) :=
  have := h.1; ⟨inferInstance, by simpa using h.2.copy g, by simpa using h.3.copy g⟩

protected theorem prod {A' : (Fun E).Sub κ} {B'} (k : ℋ.Values u A' B') : ℋ.Values u (A.prod A') fun z => (B z).prod (B' z) := (h.comap _).inf (k.comap _)

protected theorem reindex (e : ι ≃ κ) : ℋ.Values u (A.reindex e) fun z => (B z).reindex e := h.comap _

protected theorem relImage {R : (Fun E).Sub (ι ⊕ κ)} {C} (k : ℋ.Values u R C) : ℋ.Values u (R.relImage A) fun z => (C z).relImage (B z) := ((h.comap _).inf k).map _

protected theorem relPreimage {R : (Fun E).Sub (κ ⊕ ι)} {C} (k : ℋ.Values u R C) : ℋ.Values u (R.relPreimage A) fun z => (C z).relPreimage (B z) :=
  ((h.comap _).inf k).map _

end

protected theorem finsetInf {β : Type*} {A : β → (Fun E).Sub ι} {B : ℋ.Q.P → β → ℋ.K.Sub ι} (h : ∀ a, ℋ.Values u (A a) (B · a)) (s : Finset β) :
    ℋ.Values u (s.inf A) fun z => s.inf (B z) := by
  induction s using Finset.cons_induction with
  | empty => exact .top
  | cons a s _ k => simpa only [Finset.inf_cons] using (h a).inf k

protected theorem finsetSup {β : Type*} {A : β → (Fun E).Sub ι} {B : ℋ.Q.P → β → ℋ.K.Sub ι} (h : ∀ a, ℋ.Values u (A a) (B · a)) (s : Finset β) :
    ℋ.Values u (s.sup A) fun z => s.sup (B z) := by
  induction s using Finset.cons_induction with
  | empty => exact .bot
  | cons a s _ k => simpa only [Finset.sup_cons] using (h a).sup k

protected theorem pi {A : α → (Fun E).Sub ι} {B : ℋ.Q.P → α → ℋ.K.Sub ι} (h : ∀ a, ℋ.Values u (A a) (B · a)) : ℋ.Values u (.pi A) fun z => .pi (B z) :=
  .finsetInf (fun a => (h a).comap _) _

protected theorem left (h : ℋ.Values u A B) (κ) [Finite κ] : ℋ.Values u (A.left κ) fun z => (B z).left κ := .finsetInf (fun _ => h.comap _) _
protected theorem right (h : ℋ.Values u A B) (κ) [Finite κ] : ℋ.Values u (A.right κ) fun z => (B z).right κ := .pi fun _ => h
protected theorem pow {A : (Fun E).Sub Unit} {B} (h : ℋ.Values u A B) (κ) [Finite κ] : ℋ.Values u (A.pow κ) fun z => (B z).pow κ := .finsetInf (fun _ => h.comap _) _

end Values

variable [Complete E] [IsRich E] (ℋ u) (a : (surface S j).field A)
include a

theorem exists_values_on (o : On T A) : ∃ B, ℋ.Values u A B ∧ ∀ z, On T (B z) := by
  obtain ⟨B, b⟩ := (ℋ.tendsToType u).exists_values (map_mem a _)
  obtain ⟨U, l, c, o⟩ := On.exists_countable o
  obtain ⟨B, b, o⟩ := (ℋ.tendsToType u).exists_values_on b c ((Fun.map _).on o)
  have := HasLim.of_on c o
  exact ⟨B, .of_tracks b, fun z => On.mono (o z) l⟩

theorem exists_values_between {M} (lo : Fun.const E M ≤ A) (hi : A ≤ Fun.const E N) (c : T.Countable) (i : (U \ T).Infinite) (o : On T A) (m : On T M) (n : On T N) :
    ∃ B, ℋ.Values u A B ∧ ∀ z, On (T ∪ U) (B z) ∧ ℋ.emb u M ≤ B z ∧ B z ≤ ℋ.emb u N ∧ rk (B z) = rk A := by
  obtain ⟨B, b⟩ := (ℋ.tendsToType u).exists_values (map_mem a _)
  obtain ⟨V, l, v, i⟩ := i.exists_subset_countable_infinite
  obtain ⟨B, b, k⟩ := (ℋ.tendsToType u).exists_values_rk (U := V) b ((Fun.const _).range_self (ℋ.emb u M)) ((Fun.const _).range_self (ℋ.emb u N))
    ((map_const _ M).ge.trans ((Fun.map _).mono lo)) (((Fun.map _).mono hi).trans (map_const _ N).le)
    c (i.mono fun s h => ⟨h, (l h).2⟩) ((Fun.map _).on o) (by simpa) (by simpa)
  have := HasLim.of_on (c.union v) (k · |>.1)
  exact ⟨B, .of_tracks b, fun z => ⟨On.mono (k z).1 (Set.union_subset_union_right _ fun _ h => (l h).1), by simpa using (k z).2⟩⟩

theorem exists_values_le (hi : A ≤ Fun.const E N) : ∃ B, ℋ.Values u A B ∧ ∀ z, B z ≤ ℋ.emb u N ∧ rk (B z) = rk A := by
  obtain ⟨T, c, o, n⟩ := Site.exists_large ((eventually_on A).and (eventually_on N))
  obtain ⟨v, i, d⟩ := Site.exists_new ℕ c
  obtain ⟨B, b, k⟩ := ℋ.exists_values_between u (U := .range v) a (M := ⊥) (by simp) hi c
    (Set.infinite_of_injective_forall_mem i fun n => ⟨⟨n, rfl⟩, d n⟩) o (Class.bot _) n
  exact ⟨B, b, (k · |>.2.2)⟩

theorem exists_values : ∃ B, ℋ.Values u A B ∧ ∀ z, rk (B z) = rk A := (ℋ.exists_values_le u a (N := ⊤) (by simp)).imp fun _ h => ⟨h.1, (h.2 · |>.2)⟩

end Huge

variable [Complete E] [IsRich E] {ℋ : Huge S j} {w : Weight ℋ.Q.P}

theorem Huge.tendsto_dist (g : ℋ.Q.IsGeneric w) (c : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), Continuous fun u => ℋ.emb u X) (a : (surface S j).field A)
    {B : MainLog → ℋ.Q.P → ℋ.K.Sub ι} (b : ∀ u, (ℋ.sample u).Values w (Fun.map (ℋ.emb u) A) (B u)) (u) :
    Tendsto (fun v => w fun z => dist (B v z) (B u z)) (𝓝 u) (𝓝 0) := by
  have := g.isMean
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (w.nonneg fun _ => dist_nonneg), fun ε p => ?_⟩
  obtain ⟨e, d⟩ := exists_formula a (ε := ε / 3) (by positivity)
  have := Fintype.ofFinite e.α
  have k : Continuous fun v => dist (ℋ.emb v e.R) (ℋ.emb u e.R) + ∑ a, dist (S.member (e.m a * ratio v)) (S.member (e.m a * ratio u)) := by
    exact ((c e.R).dist continuous_const).add (continuous_finsetSum _ fun _ _ => (S.continuous_member.comp (continuous_mul_ratio _)).dist continuous_const)
  filter_upwards [(k.tendsto u).eventually_lt_const (u := ε / 3) (by simpa)] with v k
  have n v := (ℋ.generic_sample v g).mean_dist (b v) (e.tracks (ℋ.sample v) _)
  refine (w.mono (g := fun z => dist (B v z) (e.eval (ℋ.emb v) ((ℋ.sample v).value z)) + dist (B u z) (e.eval (ℋ.emb u) ((ℋ.sample u).value z)) +
    (dist (ℋ.emb v e.R) (ℋ.emb u e.R) + ∑ a, dist (ℋ.Q.value z (e.m a * ratio v)) (ℋ.Q.value z (e.m a * ratio u))))
    fun z => (dist_triangle4_right ..).trans (add_le_add le_rfl (e.dist_le ..))).trans_lt ?_
  simp only [Weight.map_add, Weight.map_sum, g.mean_dist (Sample.values_member _ _ _) (Sample.values_member _ _ _), ← fnEmb_apply]
  erw [n v, n u]
  simp only [Weight.const, Weight.IsMean.mass_eq, Emb.dist_eq]; linarith

theorem Legs.tendsto_dist (𝓛 : Legs S j) (a : (surface S j).field A) {B : MainLog → 𝓛.Q.P → 𝓛.K.Sub ι} (b : ∀ u, 𝓛.Values u A (B u)) (u) :
    Tendsto (fun v => 𝓛.Q.w fun z => dist (B v z) (B u z)) (𝓝 u) (𝓝 0) := Huge.tendsto_dist 𝓛.Q.generic 𝓛.continuous_emb a (b · |>.points) u

end RankTwoForms.Heights
