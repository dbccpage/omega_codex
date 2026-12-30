import Gln.GaussianModel.QuaternionForms.Threefold.Curve.Pushforward

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Quaternion RightActions
set_option linter.unusedSectionVars false
open Grad

variable {X κ : Type} [Fintype κ] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X]
  {H : Set (X → ℝ≥0∞)} [Boxed H] {U K : Set X} {Y : Cut H U} {φ ψ f g w : X → ℝ} {r : ℝ}

variable {J : Type} [Fintype J] [DecidableEq J]

namespace Grad
variable {A : J → Type} [∀ j, MeasurableSpace (A j)] (μ : ∀ j, Measure (A j)) {S T : Finset J} {p q : ((∀ j, A j) → ℍ) × ℍ}

def splits (S : Finset J) : AddSubmonoid (((∀ j, A j) → ℍ) × ℍ) := .closure {p | ∃ (u : ∀ j, A j → ℝ) (c : ℍ), (∀ j ∈ S, Integrable (u j) (μ j)) ∧
  p = (fun x => (∏ j ∈ S, u j (x j)) • c, (∏ j ∈ S, ∫ x, u j x ∂μ j) • c)}

variable {μ}

theorem splits_one {j} {u : A j → ℍ} {c} (h : Integrable u (μ j) ∧ c = ∫ x, u x ∂μ j) : (fun x => u (x j), c) ∈ splits μ {j} := by
  let b := stdOrthonormalBasis ℝ ℍ
  have := (splits μ {j}).sum_mem (t := .univ) fun i _ => AddSubmonoid.subset_closure
    ⟨Pi.single j fun x => inner ℝ (b i) (u x), b i, by simpa using h.1.const_inner (b i), rfl⟩
  convert this using 1
  refine Prod.ext (funext fun x : ∀ j, A j => ?_) ?_ <;> simp [Prod.fst_sum, Prod.snd_sum, integral_inner h.1, b.sum_repr', h.2]

theorem splits_re {u : ∀ j, A j → ℍ} {c : J → ℍ} (h : ∀ j ∈ S, Integrable (u j) (μ j) ∧ c j = ∫ x, u j x ∂μ j) :
    (fun x => (∏ j ∈ S, (u j (x j)).re) • 1, (∏ j ∈ S, (c j).re) • 1) ∈ splits μ S := by
  rw [Finset.prod_congr (f := fun j => (c j).re) rfl fun j m => (congrArg reL (h j m).2).trans (reL.integral_comp_comm (h j m).1).symm]
  exact AddSubmonoid.subset_closure ⟨fun j x => reL (u j x), 1, fun j m => reL.integrable_comp (h j m).1, rfl⟩

theorem splits_mul (a : p ∈ splits μ S) (b : q ∈ splits μ T) (d : Disjoint S T) : p * q ∈ splits μ (S ∪ T) := by
  refine AddSubmonoid.closure_mono ?_ ((AddSubmonoid.closure_mul_closure _ _).le (AddSubmonoid.mul_mem_mul a b))
  rintro _ ⟨_, ⟨u, a, i, rfl⟩, _, ⟨v, b, j, rfl⟩, rfl⟩
  have P (F : ∀ j, (A j → ℝ) → ℝ) : ∏ j ∈ S ∪ T, F j (if j ∈ S then u j else v j) = (∏ j ∈ S, F j (u j)) * ∏ j ∈ T, F j (v j) := by
    rw [Finset.prod_union d]
    congr 1 <;> refine Finset.prod_congr rfl fun j m => ?_
    exacts [by simp [m], by simp [Finset.disjoint_right.1 d m]]
  refine ⟨fun j => if j ∈ S then u j else v j, a * b, by grind, Prod.ext (funext fun x => ?_) ?_⟩
  exacts [(smul_mul_smul_comm ..).trans (congrArg (· • _) (P fun j u => u (x j)).symm),
    (smul_mul_smul_comm ..).trans (congrArg (· • _) (P fun j u => ∫ x, u x ∂μ j).symm)]

variable [∀ j, SigmaFinite (μ j)]

theorem splits_integral (a : p ∈ splits μ .univ) : Integrable p.1 (.pi μ) ∧ p.2 = ∫ x, p.1 x ∂.pi μ := by
  induction a using AddSubmonoid.closure_induction with
  | mem p m =>
    obtain ⟨u, c, i, rfl⟩ := m
    exact ⟨(Integrable.fintype_prod_dep fun j => i j (by simp)).smul_const c, by simp only [integral_smul_const, integral_fintype_prod_eq_prod]⟩
  | zero => simp
  | add p q _ _ a b => exact ⟨a.1.add b.1, congr($(a.2) + $(b.2)).trans (integral_add a.1 b.1).symm⟩

theorem integral_starForm {L : J → Type} {Ω : ∀ j, L j → L j → ℍ} {ρ : ∀ j, L j → L j → A j → ℍ} (P : ∀ j, L j → Prop) {o j k : J} {η : J → L o}
    {η' f g : ∀ j, L j} (h : ∀ j a b, P j a → P j b → Integrable (ρ j a b) (μ j) ∧ Ω j a b = ∫ x, ρ j a b x ∂μ j) (a : P j (f j)) (b : P k (g k))
    (e : ∀ s ≠ o, P o (η s) ∧ P s (η' s)) : Integrable (fun x => starForm (fun j a b => ρ j a b (x j)) o η η' f g j k) (.pi μ) ∧
      starForm Ω o η η' f g j k = ∫ x, starForm (fun j a b => ρ j a b (x j)) o η η' f g j k ∂.pi μ := by
  have O {j a b} (p q) := splits_one (h j a b p q)
  have Q := splits_re (S := {o, j, k}ᶜ) fun t m => have n := (e t (by rintro rfl; simp at m)).2; h t _ _ n n
  have R {S p} (a : p ∈ splits μ S) (s : S = {o, j, k}) := splits_integral (Finset.union_compl {o, j, k} ▸ splits_mul (s ▸ a) Q disjoint_compl_right)
  simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_def, mul_smul_one] at R
  unfold starForm
  split_ifs with hj hk hk jk
  · subst hj hk
    exact R (O a b) (by simp)
  · subst hj
    exact R (splits_mul (O a (e k hk).1) (O (e k hk).2 b) (by simp; grind)) (by grind)
  · subst hk
    exact R (splits_mul (O a (e j hj).2) (O (e j hj).1 b) (by simp; grind)) (by grind)
  · subst jk
    have i := h o _ _ (e j hj).1 (e j hj).1
    have := splits_one (c := (Ω o (η j) (η j)).re • 1) ⟨(reL.integrable_comp i.1).smul_const (1 : ℍ), by
      rw [integral_smul_const, reL.integral_comp_comm i.1, i.2, reL_apply]⟩
    simpa using R (splits_mul this (O a b) (by simp; grind)) (by grind)
  · exact R (splits_mul (splits_mul (O a (e j hj).2) (O (e j hj).1 (e k hk).1) (by simp; grind)) (O (e k hk).2 b) (by simp; grind)) (by grind)

theorem indicator_pi (π : ∀ j, X → A j) (K : ∀ j, Set (A j)) :
    ((fun y j => π j y) ⁻¹' univ.pi K).indicator (1 : X → ℝ) = ∏ j, (K j).indicator 1 ∘ π j := funext fun y => by
  classical simp [indicator_apply, Finset.prod_boole]

theorem starForm_sum (o j k : J) (η η' : J → Vec) (v : J → κ → Vec) (c : J → κ → ℍ) :
    starForm (fun _ => herm) o η η' (fun j => ∑ a, v j a <• c j a) (fun j => ∑ a, v j a <• c j a) j k =
      ∑ a, ∑ b, star (c j a) * starForm (fun _ => herm) o η η' (v · a) (v · b) j k * c k b := by
  unfold starForm
  split_ifs <;> subst_vars <;> simp only [sum_herm, Finset.sum_mul, Finset.smul_sum] <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;>
    simp [herm_sum, Finset.mul_sum, Finset.smul_sum, mul_assoc]

end Grad

variable {A : J → Type} [∀ j, TopologicalSpace (A j)] [∀ j, MeasurableSpace (A j)] [∀ j, BorelSpace (A j)]
  [∀ j, T2Space (A j)] [∀ j, SigmaCompactSpace (A j)] {B : ∀ j, Set (A j → ℝ≥0∞)} [∀ j, Boxed (B j)] {V : ∀ j, Set (A j)}
  {Z : ∀ j, Cut (B j) (V j)} {π : ∀ j, X → A j} {o : J} {η : J → A o → ℝ} {η' : ∀ j, A j → ℝ} (e : Y.IsStar Z π o η η') (G : Y.Gradient)
  (F : ∀ j, (Z j).Gradient)
include e

namespace Grad
variable {K : ∀ j, Set (A j)} (f g : ∀ j, A j → ℝ) (j k : J) (s : ∀ j, IsCompact (K j) ∧ K j ⊆ V j) (a : SmoothOn (B j) (f j) (K j))
  (b : SmoothOn (B k) (g k) (K k))
include s a b

theorem pushes_star {μ M} (D : Dens μ ((fun y j => π j y) ⁻¹' univ.pi K) (Y.Ω · (f j ∘ π j) (g k ∘ π k)) M) :
    Pushes (fun y j => π j y) μ (.pi fun j => (F j).μ) (univ.pi K) M
      fun p => starForm (fun j f g => herm ((F j).d f (p j)) ((F j).d g (p j))) o η η' f g j k := by
  have q := measurable_pi_iff.2 fun j => (e.pulls j).1.measurable
  have I (T : ∀ j, Set (A j)) (m : ∀ j, MeasurableSet (T j)) (l : ∀ j, T j ⊆ K j) := integral_starForm (μ := fun j => (F j).μ.restrict (T j))
    (Ω := fun j => (Z j).Ω ((T j).indicator 1)) (ρ := fun j f g x => herm ((F j).d f x) ((F j).d g x)) (η := η) (η' := η') (f := f) (g := g)
    (fun j f => SmoothOn (B j) f (K j))
    (fun j _ _ a b => have d := dens_Ω (F j) (s j).1 (s j).2 a b; ⟨d.integrable.mono_set (l j), d.indicator (m j) (l j)⟩) a b
    fun j n => ⟨fun x m => (e.smooth n).1 x ((s o).2 m), fun x m => (e.smooth n).2 x ((s j).2 m)⟩
  have M (j) := (s j).1.measurableSet
  refine .of_generate generateFrom_pi isPiSystem_pi ⟨fun _ => univ, by simp⟩ q (.univ_pi M) D.integrable ?_ ?_
  · rw [IntegrableOn, Measure.restrict_pi_pi]
    exact (I K M fun _ => subset_rfl).1
  rintro _ ⟨T, m, rfl⟩
  replace m (j) := MeasurableSet.inter (m j trivial) (M j)
  have u (j) := tsupport_indicator (φ := 1) (s j).1.isClosed (inter_subset_right (s := T j))
  rw [← pi_inter_distrib, Measure.restrict_pi_pi, ← (I _ m fun _ => inter_subset_right).2,
    ← D.indicator (q (.univ_pi m)) (preimage_mono (Set.pi_mono fun _ _ => inter_subset_right)),
    ← e.Ω_eq j k (fun j => test_indicator (s j).1 (m j) inter_subset_right (s j).2) (fun x m => a x (u j m)) fun x m => b x (u k m)]
  rw [indicator_pi]

end Grad

namespace Cut

theorem IsStar.energy {f : ∀ j, κ → A j → ℝ} {c : J → κ → (∀ j, A j) → ℍ} {u : (∀ j, A j) → ℝ≥0∞} (m : ∀ j a, StronglyMeasurable (c j a))
    (n : Measurable u) (s : ∀ p, u p ≠ 0 → ∀ j, p j ∈ V j ∧ ∀ a, SmoothAt (B j) (f j a) (p j)) :
    ∫⁻ y, u (π · y) * ‖∑ j, ∑ a, G.d (f j a ∘ π j) y <• c j a (π · y)‖ₑ ^ 2 ∂G.μ = ∫⁻ p, u p * .ofReal (
      let θ (j) := ∑ a, (F j).d (f j a) (p j) <• c j a p
      (∑ j, ∑ k, starForm (fun _ => herm) o (fun s => (F o).d (η s) (p o)) (fun s => (F s).d (η' s) (p s)) θ θ j k).re) ∂.pi fun j => (F j).μ := by
  choose K k l a b using fun j => exists_compacts₂ (F j) G (e.pulls j).1 (isRegion_family (Z j) (f j))
  have cover (p : ∀ j, A j) (a : ∀ j, p j ∈ V j ∧ (∀ a, SmoothAt (B j) (f j a) (p j)) → ∃ n, p j ∈ K j n) (z : u p ≠ 0) :
      ∃ n : J → ℕ, p ∈ univ.pi fun j => K j (n j) := ⟨_, fun j _ => (a j (s p z j)).choose_spec⟩
  have P (n : J → ℕ) (i j : J × κ) := pushes_star (K := fun j => K j (n j)) e F (f · i.2) (f · j.2) i.1 j.1
    (fun j => ⟨k j (n j), fun _ m => (l _ _ m).1⟩) (fun _ m => (l _ _ m).2 _) (fun _ m => (l _ _ m).2 _) <|
    dens_Ω G (e.proper.isCompact_preimage (isCompact_univ_pi fun j => k j (n j))) (fun _ m => e.subset fun j => (l _ _ (m j trivial)).1)
      (fun _ m => (e.pulls i.1).smoothAt ((l _ _ (m i.1 trivial)).2 i.2)) fun _ m => (e.pulls j.1).smoothAt ((l _ _ (m j.1 trivial)).2 j.2)
  have := Grad.energy (S := fun n : J → ℕ => univ.pi fun j => K j (n j))
    (c := fun i : J × κ => c i.1 i.2) (v := fun i => G.d (f i.1 i.2 ∘ π i.1)) (P := fun y j => π j y) (measurable_pi_iff.2 fun j => (e.pulls j).1.measurable)
    (fun _ => .univ_pi fun _ => (k _ _).measurableSet) (fun _ => m _ _) n ((ae_all_iff.2 b).mono fun y => cover (π · y))
    ((ae_all_iff.2 fun j => (Measure.tendsto_eval_ae_ae (μ := fun j => (F j).μ)).eventually (a j)).mono cover) P
  simp only [Fintype.sum_prod_type] at this
  refine this.trans (lintegral_congr fun p => ?_)
  simp only [starForm_sum, Finset.sum_comm (γ := κ) (α := J)]
  rfl

theorem IsStar.d_eq {j} (n : j ≠ o) : ∀ᵐ y ∂G.μ, (∀ j, π j y ∈ V j) → G.d (η j ∘ π o) y = G.d (η' j ∘ π j) y := by
  refine ae_of_compact (IsRegion.isOpen (H := H) fun y m => eventually_all.2 fun j => (e.pulls j).isRegion (Z j).isRegion y (m j)) fun L s l => ?_
  replace s (j) : π j '' L ⊆ V j := image_subset_iff.2 fun _ m => s m j
  have k (j) := l.image (e.pulls j).1
  refine ae_restrict_of_ae_restrict_of_subset (by exact fun y m j _ => ⟨y, m, rfl⟩) <| d_eq_of_Ω (K := (fun y j => π j y) ⁻¹' univ.pi (π · '' L)) G
    (e.proper.isCompact_preimage (isCompact_univ_pi k)) (fun _ m => e.subset fun j => s j (m j trivial))
    (fun _ m => (e.pulls o).smoothAt ((e.smooth n).1 _ (s o (m o trivial)))) (fun _ m => (e.pulls j).smoothAt ((e.smooth n).2 _ (s j (m j trivial)))) ?_
  have t (j) := test_indicator (k j) (k j).measurableSet subset_rfl (s j)
  let f := Function.update η' o (η j)
  have a : SmoothOn (B o) (f o) (tsupport ((π o '' L).indicator (1 : A o → ℝ))) := fun x m => by simpa [f] using (e.smooth n).1 x ((t o).2 m)
  have b : SmoothOn (B j) (f j) (tsupport ((π j '' L).indicator (1 : A j → ℝ))) := fun x m => by simpa [f, n] using (e.smooth n).2 x ((t j).2 m)
  rw [show η j = f o by simp [f], show η' j = f j by simp [f, n], indicator_pi, e.Ω_eq o o t a a, e.Ω_eq j j t b b, e.Ω_eq o j t a b]
  simp only [starForm, n, ite_true, ite_false, show η j = f o by simp [f], show f j = η' j by simp [f, n]]
  rw [Quaternion.star_eq_self.1 ((Z o).star_Ω (t o) a a), ← Finset.prod_erase_mul {o, o, o}ᶜ _ (a := j) (by simpa), ← Finset.compl_insert]
  simp [Finset.pair_comm j o]
  ring

theorem IsStar.integral {u : (∀ j, A j) → ℝ} {K : ∀ j, Set (A j)} {f g : ∀ j, A j → ℝ} (j k) (s : ∀ j, IsCompact (K j) ∧ K j ⊆ V j)
    (n : Measurable u) (b : ∀ p, |u p| ≤ r) (z : Function.support u ⊆ univ.pi K) (a : SmoothOn (B j) (f j) (K j)) (a' : SmoothOn (B k) (g k) (K k)) :
    Y.Ω (fun y => u (π · y)) (f j ∘ π j) (g k ∘ π k) = ∫ p, u p • starForm (fun j f g => herm ((F j).d f (p j)) ((F j).d g (p j))) o η η' f g j k
      ∂.pi fun j => (F j).μ :=
  let ⟨_, _, d⟩ := exists_dens (Y.measure_Ω (f j ∘ π j) (g k ∘ π k)) (e.proper.isCompact_preimage (isCompact_univ_pi fun j => (s j).1)) fun _ m =>
    ⟨e.subset fun j => (s j).2 (m j trivial), (e.pulls j).smoothAt (a _ (m j trivial)), (e.pulls k).smoothAt (a' _ (m k trivial))⟩
  (pushes_star e F f g j k s a a' d).test d n b z

end Cut
end QuaternionForms.Walls
