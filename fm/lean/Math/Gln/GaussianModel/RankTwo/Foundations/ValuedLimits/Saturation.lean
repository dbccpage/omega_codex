import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.TestConditions
import Gln.GaussianModel.MaassForms.RichFields.CountableSaturation

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

class SaturatedField (K : Lin) [Tensor K] [ValuedField K] : Prop where
  out {α C : Type} [Countable α] [Countable C] {ι : α → Type} [∀ a, Finite (ι a)] (S : α → Set Site) {f : C → (∀ a, K.Sub (ι a)) → ℝ} :
    (∀ c, IsTest (f c)) → (∀ s : Finset C, ∀ ε > 0, ∃ B, (∀ a, On (S a) (B a)) ∧ ∀ c ∈ s, f c B < ε) →
    ∃ B, (∀ a, On (S a) (B a)) ∧ ∀ c, f c B ≤ 0

variable {I α κ C : Type} [Finite κ] {ι : α → Type} [∀ a, Finite (ι a)]

namespace ValuedLimit
variable {𝒰 : Ultrafilter I} {F : I → Lin} [∀ i, Tensor (F i)] {t : ∀ i, Tests (F i)} (V : ValuedLimit 𝒰 F t)

theorem internal_of_isBlock {E : (∀ a, V.K.Sub (ι a)) → V.K.Sub κ} (h : IsBlock E) :
    ∃ G, Internal ι 𝒰 F F G ∧ ∀ B, E (fun a => V.point (B a)) = V.point (G B) := by
  induction h with
  | var a => exact ⟨_, Internal.var a, fun _ => rfl⟩
  | const Y => obtain ⟨X, rfl⟩ := V.surjective Y; exact ⟨_, Internal.const X, fun _ => rfl⟩
  | perm g _ h => obtain ⟨G, i, e⟩ := h; exact ⟨_, Internal.perm g i, by simp [e]⟩
  | prod _ _ h k => obtain ⟨G, i, e⟩ := h; obtain ⟨H, j, k⟩ := k; exact ⟨_, Families.prod _ i j, by simp [e, k]⟩
  | reindex r _ h => obtain ⟨G, i, e⟩ := h; exact ⟨fun B => (G B).reindex r, by internal, by simp [e]⟩
  | pi _ h => choose G i e using h; exact ⟨fun B => .pi (G · B), Families.pi _ i, by simp [← e]⟩
  | sigma _ h => choose G i e using h; exact ⟨fun B => .sigma (G · B), Families.sigma _ i, by simp [← e]⟩
  | left _ h => obtain ⟨G, i, e⟩ := h; exact ⟨_, Families.left _ i, by simp [e]⟩
  | right _ h => obtain ⟨G, i, e⟩ := h; exact ⟨_, Families.right _ i, by simp [e]⟩
  | pow _ h => obtain ⟨G, i, e⟩ := h; exact ⟨_, Families.pow _ i, by simp [e]⟩
  | comap_fst _ h => obtain ⟨G, i, e⟩ := h; exact ⟨fun B => (G B).comap .fst, by internal, by simp [e, V.point.map_comap_fst]⟩
  | comap_snd _ h => obtain ⟨G, i, e⟩ := h; exact ⟨fun B => (G B).comap .snd, by internal, by simp [e, V.point.map_comap_snd]⟩

theorem internal_of_isTest {f : (∀ a, V.K.Sub (ι a)) → ℝ} (h : IsTest f) : InternalReal fun B => f fun a => V.point (B a) := by
  induction h with
  | const c => exact .const c
  | rk h => obtain ⟨G, i, e⟩ := V.internal_of_isBlock h; simpa only [e, V.point.rk_eq] using InternalReal.rk i
  | test m p h =>
    obtain ⟨G, ⟨g, i⟩, e⟩ := V.internal_of_isBlock h
    exact ⟨fun i B => t i _ m (g i B), fun X s => by have ⟨_, r⟩ := i X s; simpa only [e, r] using V.tendsto_test m _ p⟩
  | comp₂ c _ _ a b => exact .comp₂ c a b

variable [Unbounded (𝒰 : Filter I)] [Countable α] [Countable C]

theorem saturated_in (P : ∀ i, (∀ a, (F i).Sub (ι a)) → Prop) (S : α → Set Site) {f : C → (∀ a, V.K.Sub (ι a)) → ℝ}
    (h : ∀ c, InternalReal fun B => f c fun a => V.point (B a))
    (near : ∀ s : Finset C, ∀ ε > 0, ∃ X : ∀ a i, (F i).Sub (ι a), (∀ a, HasLim (X a)) ∧ (∀ i, P i (X · i)) ∧ (∀ a, On (S a) (V.lim (X a))) ∧
      ∀ c ∈ s, f c (fun a => V.lim (X a)) < ε) :
    ∃ X : ∀ a i, (F i).Sub (ι a), (∀ a, HasLim (X a)) ∧ (∀ i, P i (X · i)) ∧ (∀ a, On (S a) (V.lim (X a))) ∧ ∀ c, f c (fun a => V.lim (X a)) ≤ 0 := by
  choose X _ p o l using fun n : Finset C × ℕ => near n.1 _ (Nat.one_div_pos_of_nat (n := n.2))
  choose T u c o using fun a => On.exists_countable_family (o · a)
  choose W w x using fun a n => HasLim.exists_on (X n a)
  have w (a) := (Set.countable_iUnion (w a)).mono (Set.sdiff_subset (t := T a))
  choose g fix d using fun a => exists_copy (c a) (w a) ((c a).union (w a)) Set.disjoint_sdiff_right
  obtain ⟨D, _, f', k, e⟩ : IsClosedTest fun B : ∀ a, V.K.Sub (ι a) => ∀ a, perm (g a) (B a) = B a := by is_test
  obtain ⟨q, z⟩ := exists_splice_le (f := fun c B => Sum.elim f f' c fun a => V.point (B a)) (Sum.rec h fun c => V.internal_of_isTest (k c)) X
    fun s ε pos => let ⟨n, d⟩ := exists_nat_one_div_lt pos; ⟨(s.toLeft, n), Sum.rec (fun c m => (l (_, n) c (by simpa using m)).trans d)
      fun c _ => ((e _).1 (fun a => On.fixed (o a _) (fix a)) c).trans_lt pos⟩
  have lim (a) := HasLim.splice (X · a) q
  refine ⟨fun a i => X (q i) a i, lim, fun i => p _ i, fun a => ?_, fun c => z (.inl c)⟩
  have y : On (T a ∪ (⋃ n, W a n) \ T a) (V.lim fun i => X (q i) a i) :=
    V.on_lim (.of_forall fun i => On.mono (x a (q i) i) ((Set.subset_iUnion _ _).trans (by simp)))
  have y' := On.copy y (fix a)
  rw [show perm _ (V.lim _) = V.lim _ from (e _).2 (fun c => z (.inr c)) a] at y'
  exact On.mono (On.inter y y') fun s m => u a (m.2.resolve_right (Set.disjoint_left.1 (d a) m.1))

instance saturated : SaturatedField V.K where
  out S f h near := by
    obtain ⟨X, -, -, r⟩ := V.saturated_in (fun _ _ => True) S (fun c => V.internal_of_isTest (h c)) fun s ε p => by
      obtain ⟨B, r⟩ := near s ε p
      choose X l e using fun a => V.exists_lim (B a)
      exact ⟨X, l, by simpa [e] using r⟩
    exact ⟨_, r⟩

end ValuedLimit

namespace SaturatedField
variable {K : Lin} [Tensor K] [ValuedField K] [SaturatedField K] [Countable α] [Countable C]

theorem exists_of_near (S : α → Set Site) (p : (∀ a, K.Sub (ι a)) → Prop) (f : C → (∀ a, K.Sub (ι a)) → ℝ)
    (near : ∀ s : Finset C, ∀ ε > 0, ∃ B, (∀ a, On (S a) (B a)) ∧ p B ∧ ∀ c ∈ s, f c B ≤ ε) (k : IsClosedTest p := by is_test)
    (h : ∀ c, IsTest (f c) := by intro; is_test) : ∃ B, (∀ a, On (S a) (B a)) ∧ p B ∧ ∀ c, f c B ≤ 0 := by
  obtain ⟨D, _, g, k, e⟩ := k
  simpa [e] using out S (f := Sum.elim g f) (Sum.rec k h) fun s ε q => let ⟨B, o, a, b⟩ := near s.toRight _ (half_pos q)
    ⟨B, o, Sum.rec (fun c _ => ((e B).1 a c).trans_lt q) fun c m => (b c (by simpa using m)).trans_lt (half_lt_self q)⟩

theorem exists_forall (S : α → Set Site) (p : C → (∀ a, K.Sub (ι a)) → Prop) (fin : ∀ s : Finset C, ∃ B, (∀ a, On (S a) (B a)) ∧ ∀ c ∈ s, p c B)
    (h : ∀ c, IsClosedTest (p c) := by intro; is_test) : ∃ B, (∀ a, On (S a) (B a)) ∧ ∀ c, p c B := by
  classical
  choose D _ f k e using h
  simpa [e, Sigma.forall] using out S (f := fun c : Σ c, D c => f c.1 c.2) (fun _ => k ..) fun s ε q =>
    let ⟨B, o, a⟩ := fin (s.image Sigma.fst); ⟨B, o, fun c m => ((e _ B).1 (a _ (s.mem_image_of_mem _ m)) _).trans_lt q⟩

theorem exists_tendsto {T : Type*} (l : Ultrafilter T) (X : T → ∀ a, K.Sub (ι a)) (S : α → Set Site) (p : (∀ a, K.Sub (ι a)) → Prop)
    (f : C → (∀ a, K.Sub (ι a)) → ℝ) (x : ∀ᶠ n in l, (∀ a, On (S a) (X n a)) ∧ p (X n)) (k : IsClosedTest p := by is_test)
    (h : ∀ c, IsTest (f c) := by intro; is_test) : ∃ B, (∀ a, On (S a) (B a)) ∧ p B ∧ ∀ c, Tendsto (fun n => f c (X n)) l (𝓝 (f c B)) := by
  have lim (c : C) : ∃ r, Tendsto (fun n => f c (X n)) l (𝓝 r) := let ⟨_, s, m⟩ := (h c).bounded
    let ⟨r, _, t⟩ := s.ultrafilter_le_nhds' (l.map fun n => f c (X n)) (Ultrafilter.mem_map.2 (univ_mem' fun n => m (X n))); ⟨r, t⟩
  choose r t using lim
  obtain ⟨B, o, a, b⟩ := exists_of_near S p (fun c B => |f c B - r c|) (fun s ε q =>
    let ⟨n, x, e⟩ := (x.and (s.eventually_all.2 fun c _ => (t c).eventually (eventually_abs_sub_lt _ q))).exists
    ⟨X n, x.1, x.2, fun c m => (e c m).le⟩) k fun c => ((h c).sub (.const _)).abs
  exact ⟨B, o, a, fun c => sub_eq_zero.1 (abs_nonpos_iff.1 (b c)) ▸ t c⟩

theorem exists_sub (S : Set Site) (p : C → K.Sub κ → Prop) (fin : ∀ s : Finset C, ∃ X, On S X ∧ ∀ c ∈ s, p c X)
    (h : ∀ c, IsClosedTest fun B : Unit → K.Sub κ => p c (B ()) := by intro; beta_reduce; is_test) : ∃ X, On S X ∧ ∀ c, p c X :=
  let ⟨B, o, r⟩ := exists_forall (fun _ => S) _ (fun s => let ⟨X, o, r⟩ := fin s; ⟨fun _ => X, fun _ => o, r⟩) h; ⟨B (), o (), r⟩

theorem exists_distMod_le {S : Set Site} {X : ℕ → K.Sub κ} {θ ε : ℕ → ℝ} (p : ∀ n, 0 < θ n) (o : ∀ n, On S (X n))
    (h : ∀ n, ∀ᶠ m in atTop, distMod (θ n) (X n) (X m) ≤ ε n) : ∃ Y, On S Y ∧ ∀ n, distMod (θ n) (X n) Y ≤ ε n :=
  exists_sub S (fun n Y => distMod (θ n) (X n) Y ≤ ε n) (fun s => let ⟨m, r⟩ := (s.eventually_all.2 fun n _ => h n).exists; ⟨X m, o m, r⟩)
    fun n => by have := p n; is_test

end SaturatedField
end RankTwoForms
