import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.TaylorOneVariable
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Topology
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter MeasureTheory Function Finset
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal

variable [SteinbergRankThree.Datum] {σ : Scale} {P ι κ α : Type} [Leaf P] {θ : ι → P → ℝ≥0} {S T : Finset ι} {f : P → α}

def monomial (θ : ι → P → ℝ≥0) (S : Finset ι) (a : ι → ℝ) (i : σ) (z : P) : ℝ≥0 := ∏ n ∈ S, θ n z ^ expo (a n) i

def IsAxes (θ : ι → P → ℝ≥0) (S : Finset ι) (f : P → α) : Prop := ∃ d : ι → ℕ, ∀ n ∈ S, ∃ (Q : Type) (_ : Leaf Q) (A : Slot P Q) (φ : P → Q),
  (A.IsAxis φ (θ n) ∧ ∀ z y, f (A.set z y) = f z) ∧ ∀ k ∈ S, k ≠ n → d k ≤ d n → ∀ z y, θ k (A.set z y) = θ k z

namespace IsAxes

theorem le_one (h : IsAxes θ S f) {n} (m : n ∈ S) (z) : θ n z ≤ 1 := let ⟨_, h⟩ := h; let ⟨_, _, _, _, h, _⟩ := h n m; h.1.le_one z

theorem mono (h : IsAxes θ S f) (l : T ⊆ S) : IsAxes θ T f :=
  h.imp fun _ h n m => let ⟨Q, _, A, φ, a, b⟩ := h n (l m); ⟨Q, ‹_›, A, φ, a, fun k m => b k (l m)⟩

@[elab_as_elim] theorem induction [DecidableEq ι] {p : Finset ι → Prop} (h : IsAxes θ S f) (empty : p ∅)
    (insert : ∀ n S (Q : Type) [Leaf Q] (A : Slot P Q) φ, n ∉ S → A.IsAxis φ (θ n) → (∀ z y, f (A.set z y) = f z) → (∀ k ∈ S, ∀ z, θ k z ≤ 1) →
      (∀ k ∈ S, ∀ z y, θ k (A.set z y) = θ k z) → p S → p (insert n S)) : p S := by
  suffices ∀ T ⊆ S, p T from this S subset_rfl
  obtain ⟨d, k⟩ := id h
  intro T
  induction T using induction_on_max_value d with
  | empty => exact fun _ => empty
  | insert n T new max ih =>
    intro l
    obtain ⟨m, l⟩ := insert_subset_iff.1 l
    obtain ⟨Q, _, A, φ, a, b⟩ := k n m
    exact insert n T Q A φ new a.1 a.2 (fun _ m => h.le_one (l m)) (fun k m => b k (l m) (ne_of_mem_of_not_mem m new) (max k m)) (ih l)

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {H : Type} [TopologicalSpace H] [MeasureSpace H] [OpensMeasurableSpace H]
  {L : Cuts K P H} {s : L.Fun}

omit [OpensMeasurableSpace H] in
theorem _root_.SteinbergForms.Lam.map_mem_biSup {α : Type*} {p : α → Prop} {A : α → L.Sub} {M : L.Sub} (Φ : L.End) (m : s ∈ ⨆ (a) (_ : p a), A a)
    (h : ∀ a, p a → ∀ s ∈ A a, Φ s ∈ M) : Φ s ∈ M := (iSup₂_le h : _ ≤ M.comap Φ) m

omit [OpensMeasurableSpace H] in
theorem _root_.SteinbergForms.Lam.mem_biSup {α : Type*} {p : α → Prop} {A : α → L.Sub} (a) (h : p a) (m : s ∈ A a) : s ∈ ⨆ (a) (_ : p a), A a :=
  Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem h m)

variable (L) in
theorem exists_ker (h : IsAxes θ S f) (t : ι → ℝ) : ∃ A, IsOper A ∧ ∀ s, s ∈ ⨆ n ∈ S, L.vanishTo (θ n) (t n) ↔ L.only .univ s = s ∧ L.app A s = 0 := by
  classical
  suffices ∃ A, IsOper A ∧ ∀ s, L.only .univ s = s → (s ∈ ⨆ n ∈ S, L.vanishTo (θ n) (t n) ↔ L.app A s = 0) from this.imp fun A k => ⟨k.1, fun s =>
    ⟨fun m => have e := (iSup₂_le fun _ _ _ => only_univ_of_vanish : _ ≤ LinearMap.eqLocus (L.only .univ) 1) m; ⟨e, (k.2 s e).1 m⟩, fun m => (k.2 s m.1).2 m.2⟩⟩
  refine h.induction ⟨_, .id, by simp⟩ fun n S Q _ A φ _ a _ o e ⟨B, b, k⟩ => ⟨_, b.comp (a.isOper (t n)), fun s u => ?_⟩
  rw [Finset.iSup_insert, a.mem_sup_iff (fun s m => map_mem_biSup _ m fun k m s l => mem_biSup k m (a.along_mem_vanishTo l (o k m) (e k m) _)) u,
    k _ (by rw [a.only_along, u]), Jets.app_comp b (a.isOper _)]; rfl

theorem isClosed (h : IsAxes θ S f) (t : ι → ℝ) : IsClosed ((⨆ n ∈ S, L.vanishTo (θ n) (t n) : L.Sub) : Set L.Fun) := by
  obtain ⟨A, a, e⟩ := h.exists_ker L t
  convert (isClosed_eq (continuous_only (L := L) .univ) continuous_id).and (isClosed_eq (Jets.continuous_app a) (continuous_const (y := 0))) using 1
  exact Set.ext e

theorem mem_iSup {ρ : σ → H → P → ℝ≥0} (h : IsAxes θ S fun z i g => ρ i g z) (w : IsWeight ρ) (F : Finset κ) (T : κ → Set ι) (β : κ → ι → ℝ) (e : s ∈ L.vanish ρ)
    (m : ∀ k ∈ F, s ∈ ⨆ (n) (_ : n ∈ S ∧ n ∈ T k), L.vanishTo (θ n) (β k n)) :
    s ∈ ⨆ (a : ι → ℝ) (_ : 0 ≤ a ∧ ∀ k ∈ F, ∃ n ∈ S, n ∈ T k ∧ β k n ≤ a n), L.vanish (fun i g z => monomial θ S a i z * ρ i g z) := by
  classical
  refine h.induction (p := fun S => ∀ s (F : Finset κ), s ∈ L.vanish ρ → (∀ k ∈ F, s ∈ ⨆ (n) (_ : n ∈ S ∧ n ∈ T k), L.vanishTo (θ n) (β k n)) →
    s ∈ ⨆ (a : ι → ℝ) (_ : 0 ≤ a ∧ ∀ k ∈ F, ∃ n ∈ S, n ∈ T k ∧ β k n ≤ a n), L.vanish fun i g z => monomial θ S a i z * ρ i g z) ?_ ?_ s F e m
  on_goal 1 => intro s F e m
  on_goal 2 => intro n S Q _ A φ new ax keep one ind ih s F e m
  · obtain rfl | ⟨k, l⟩ := F.eq_empty_or_nonempty
    · exact mem_biSup 0 (by simp) (by simpa [monomial])
    · simp [show s = 0 by simpa using m k l]
  suffices ∀ t ≥ 0, s ∈ L.vanishTo (θ n) t → s ∈ ⨆ (a : ι → ℝ) (_ : (0 ≤ a ∧ ∀ k ∈ F, ∃ j ∈ insert n S, j ∈ T k ∧ β k j ≤ a j) ∧ t ≤ a n),
      L.vanish (fun i g z => monomial θ (insert n S) a i z * ρ i g z) from map_mem_biSup 1 (this 0 le_rfl (mem_vanishTo_of_nonpos le_rfl (only_univ_of_vanish e))) fun a p _ h => by exact mem_biSup a p.1 h
  have flat {s : L.Fun} (hs : s ∈ L.vanish ρ) {F : Finset κ} {t} (p : 0 ≤ t) (v : s ∈ L.vanishTo (θ n) t) (m : ∀ k ∈ F, s ∈ ⨆ (n) (_ : n ∈ S ∧ n ∈ T k), L.vanishTo (θ n) (β k n)) :
      s ∈ ⨆ (a : ι → ℝ) (_ : (0 ≤ a ∧ ∀ k ∈ F, ∃ j ∈ insert n S, j ∈ T k ∧ β k j ≤ a j) ∧ t ≤ a n), L.vanish (fun i g z => monomial θ (insert n S) a i z * ρ i g z) := by
    rw [show s = (1 - A.along L φ t) s by simp [ax.along_eq_zero v le_rfl]]
    refine map_mem_biSup _ (ih _ F hs m) fun a q x l => mem_biSup (update a n t) ⟨⟨le_update_iff.2 ⟨p, fun j _ => q.1 j⟩, fun k m =>
      (q.2 k m).imp fun j h => ⟨mem_insert_of_mem h.1, h.2.1, by rw [update_of_ne (ne_of_mem_of_not_mem h.1 new)]; exact h.2.2⟩⟩, by simp⟩ ?_
    refine vanish_mono (.of_forall fun i g z => le_of_eq ?_) (ax.sub_along l
      ((isWeight_of_le_one fun _ z => prod_le_one fun k m => pow_le_one' (one k m z) _).mul w)
      (fun i g z y => congrArg₂ _ (prod_congr rfl fun k m => by rw [ind k m]) (congrFun₂ (keep z y) i g)) t)
    rw [monomial, monomial, prod_insert new, update_self, mul_assoc]; congr 2
    exact prod_congr rfl fun j m => by rw [update_of_ne (ne_of_mem_of_not_mem m new)]
  induction F using Finset.strongInduction generalizing s with | H F ih' => ?_
  intro t p v
  have hs := e
  have ha := ax.along_mem e w fun i g z y => congrFun₂ (keep z y) i g
  clear e
  obtain e | e := {k ∈ F | n ∈ T k}.eq_empty_or_nonempty
  · exact flat hs p v fun k o => map_mem_biSup 1 (m k o) fun j q _ h => by
      exact mem_biSup j (And.intro (mem_of_mem_insert_of_ne q.1 (ne_of_mem_of_not_mem q.2 (filter_eq_empty_iff.1 e o))) q.2) h
  obtain ⟨b, o, min⟩ := exists_min_image _ (β · n) e
  simp only [mem_filter] at o min
  have drop {s : L.Fun} (hs : s ∈ L.vanish ρ) {u} (x : t ≤ u) (y : β b n ≤ u) (v : s ∈ L.vanishTo (θ n) u)
      (m : ∀ k ∈ F, s ∈ ⨆ (j) (_ : j ∈ insert n S ∧ j ∈ T k), L.vanishTo (θ j) (β k j)) :
      s ∈ ⨆ (a : ι → ℝ) (_ : (0 ≤ a ∧ ∀ k ∈ F, ∃ j ∈ insert n S, j ∈ T k ∧ β k j ≤ a j) ∧ t ≤ a n), L.vanish (fun i g z => monomial θ (insert n S) a i z * ρ i g z) :=
    map_mem_biSup 1 (ih' _ (erase_ssubset o.1) _ hs (fun k q => m k (mem_of_mem_erase q)) u (p.trans x) v) fun a q _ h => by
      exact mem_biSup a ⟨⟨q.1.1, fun k m => if e : k = b then ⟨n, by simp, e ▸ o.2, e ▸ y.trans q.2⟩ else q.1.2 k (mem_erase.2 ⟨e, m⟩)⟩, x.trans q.2⟩ h
  obtain l | l := le_total (β b n) t
  · exact drop hs le_rfl l v m
  have r := ax.sub_along_mem (only_univ_of_vanish v) (β b n)
  have low (k) (q : k ∈ F) : A.along L φ (β b n) s ∈ ⨆ (j) (_ : j ∈ S ∧ j ∈ T k), L.vanishTo (θ j) (β k j) := map_mem_biSup _ (m k q) fun j x s y => by
    obtain rfl | z := mem_insert.1 x.1
    · simp [ax.along_eq_zero y (min k ⟨q, x.2⟩)]
    · exact mem_biSup j ⟨z, x.2⟩ (ax.along_mem_vanishTo y (one j z) (ind j z) _)
  rw [← sub_add_cancel s (A.along L φ (β b n) s)]
  exact add_mem (drop (sub_mem hs (ha _)) l le_rfl r fun k q => sub_mem (m k q) (map_mem_biSup 1 (low k q) fun j x _ h => by exact mem_biSup j ⟨mem_insert_of_mem x.1, x.2⟩ h))
    (flat (ha _) p (by simpa using sub_mem v (vanishTo_anti ax.le_one l r)) low)

end IsAxes
end SteinbergForms.Lam
