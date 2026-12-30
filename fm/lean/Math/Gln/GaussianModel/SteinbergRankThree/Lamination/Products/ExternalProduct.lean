import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Slices
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Sites

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Function Set Jets MulOpposite
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} {P Γ H : ι → Type}
  [∀ a, Leaf (P a)] [∀ a, TopologicalSpace (H a)] [∀ a, MeasureSpace (H a)] [∀ a, Group (Γ a)] [∀ a, MulAction (Γ a) (P a)] [∀ a, MulAction (Γ a) (H a)]
  {L : ∀ a, Label K (P a) (Γ a) (H a)} {j : ∀ a, Cocycle σ (P a) (Γ a)} {Z : ∀ a, Set (H a)} {A : ∀ a, σ → (P a → Cl) → P a → Cl} {s s' : ∀ a, (L a).Fun}

theorem Cuts.in_of_partition {P H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] (L : Cuts K P H) [Fintype ι] {B : ι → Set H} {Z Λ} {s : L.Fun}
    (m : MeasurableSet Z) (n : ∀ k, MeasurableSet (B k)) (d : Pairwise (Disjoint on B)) (u : ⋃ k, B k = L.window)
    (h : ∀ k, ∀ g ∈ Z ∩ B k, L.In Λ (L.only (B k) s)) : L.In Λ fun z => L.cut Z * s z := by
  have e : L.only univ = ∑ k, L.only (B k) := by
    rw [← Cuts.only_biUnion (fun k _ => n k) (d.set_pairwise _)]; simp [Cuts.only, u, L.cut_window]
  have e (z) : L.cut Z * s z = ∑ k, L.cut Z * L.only (B k) s z := by
    rw [← Finset.mul_sum, ← Finset.sum_apply, ← coe_sum, ← LinearMap.sum_apply, ← e, only_apply, ← mul_assoc, ← L.cut_inter m .univ, inter_univ]
  rw [funext e]
  refine Spanned.sum fun k _ => ?_
  obtain e | ⟨g, p⟩ := (Z ∩ B k).eq_empty_or_nonempty
  · simp only [← only_apply, only_only m (n k), e, only_empty]; exact Spanned.zero
  · exact Spanned.mul_left (h k g p) (L.norm_cut Z) ((L.on_cut Z).mono L.disjoint.subset_compl_right)

variable (L) in
def Separate (s : ∀ a, (L a).Fun) : Prop :=
  ∃ S : ι → Set Site, (Pairwise fun a b => Disjoint (S a) (S b)) ∧ ∀ a, (L a).allSites ⊆ S a ∧ ∀ z, (s a z).On (S a)

namespace Separate

theorem apart : Separate L s → Apart L := fun ⟨_, d, h⟩ a b n => (d n).mono (h a).1 (h b).1

theorem mono (h : Separate L s) (l : ∀ a S, (L a).allSites ⊆ S → (∀ z, (s a z).On S) → ∀ z, (s' a z).On S) : Separate L s' :=
  h.imp fun _ => .imp_right fun h a => ⟨(h a).1, l a _ (h a).1 (h a).2⟩

theorem only (h : Separate L s) (Z : ∀ a, Set (H a)) : Separate L fun a => (L a).only (Z a) (s a) :=
  h.mono fun a S l o z => by rw [Cuts.only_apply]; exact (((L a).cut_on_allSites _).mono l).mul (o z)

theorem app (h : Separate L s) (o : ∀ a, IsOper (A a)) : Separate L fun a => (L a).app (A a) (s a) :=
  h.mono fun a _ l => on_app (o a) (subset_union_right.trans l)

theorem update_app [DecidableEq ι] (h : Separate L s) (a) {A} (o : IsOper A) : Separate L (update s a ((L a).app A (s a))) := h.mono fun b S l k => by
  obtain rfl | n := eq_or_ne b a
  exacts [by simpa using on_app o (subset_union_right.trans l) k, by simpa [n]]

variable [∀ a, IsLamination (P a) (Γ a) (H a)]

theorem push (h : Separate L s) (γ : ∀ a, Γ a) : Separate L fun a => (L a).push (γ a) (s a) :=
  h.mono fun a S l o z => by rw [Label.push_apply]; exact (((L a).on_move ..).mono l).mul (o _)

theorem act (h : Separate L s) (j : ∀ a, Cocycle σ (P a) (Γ a)) (γ : ∀ a, Γ a) : Separate L fun a => (L a).act (j a) (γ a) (s a) :=
  (h.push γ).app fun a => ((j a).isMult _).isOper

end Separate

namespace Apart

variable [Fintype ι] [DecidableEq ι] [∀ a, IsLamination (P a) (Γ a) (H a)] (d : Apart L)

@[irreducible] def tensor (s : ∀ a, (L a).Fun) : (Label.pi L d).Fun :=
  Classical.epsilon fun t : (Label.pi L d).Fun => ∀ z, t z = .prod .univ fun a => s a (z a)

theorem in_prod (h : Separate L s) {𝕜 R} {ρ : ∀ a, σ → P a → ℝ≥0} {τ : σ → (∀ a, P a) → ℝ≥0} (k : ∀ a, (L a).In (fun i => Sec 𝕜 (region _ R) (ρ a i)) (s a))
    (l : ∀ᶠ i in σ.𝒰, ∀ z ∈ region (∀ a, P a) R, ∏ a, ρ a i (z a) ≤ τ i z) :
    (Label.pi L d).In (fun i => Sec 𝕜 (region _ R) (τ i)) fun z => .prod .univ fun a => s a (z a) := by
  obtain ⟨S, e, o⟩ := h
  refine (Spanned.pi (α := ∀ a, P a) (s := fun a z => s a (z a)) d.charts e (fun a => subset_union_right.trans (o a).1) (fun a z => (o a).2 _) (fun a z => ?_)
    fun a => Spanned.comp (k a) (eval a) (.of_forall fun _ _ => mem_image_of_mem (· ∘ eval a))).mono (l.mono ?_)
  · obtain ⟨𝕜', m, l⟩ := ((Coef.eventually_has (z a)).and (eventually_ge_atTop 𝕜)).exists
    use 𝕜'; rintro i _ ⟨_, ⟨f, h, rfl⟩, rfl⟩ u; exact (h.1.mono l).coeff_mem m _
  · rintro i l _ ⟨v, m, rfl⟩
    simp only [image_image] at m
    choose f m e using m
    obtain rfl := funext e
    exact ⟨outer f, ⟨isFn_outer (m · |>.1), fun z n => (nnnorm_prod ..).trans_le ((Finset.prod_le_prod fun a _ => (m a).2 _ (mem_region_pi.1 n a)).trans (l z n))⟩,
      funext (jet_outer (fun a => (L a).toJets) d.charts (m · |>.1) i)⟩

theorem tensor_apply (h : Separate L s) (z) : d.tensor s z = .prod .univ fun a => s a (z a) := by
  rw [tensor]
  refine Classical.epsilon_spec (p := fun t : (Label.pi L d).Fun => ∀ z, t z = .prod .univ fun a => s a (z a))
    ⟨.mk (fun z => .prod .univ fun a => s a (z a)) fun R => ?_, fun _ => rfl⟩ z
  choose t k using fun a => (s a).exists_bdd R
  refine ⟨∑ a, t a, d.in_prod h k (.of_forall fun i _ _ => le_of_eq ?_)⟩
  induction (Finset.univ : Finset ι) using Finset.induction <;> simp [size_add, *]

theorem slice_tensor (h : Separate L s) (a z) : d.slice a z (d.tensor s) = op (Bop.prod .univ fun b : {b // b ≠ a} => s b (z b)) • s a := Fun.ext fun y => by
  have ⟨S, e, o⟩ := h
  rw [slice_apply, d.tensor_apply h, Bop.prod_split e (fun a => (o a).2 _) a]
  simp only [update_self, update_of_ne (Subtype.prop (p := (· ≠ a)) _)]; rfl

theorem prod_mul_tensor (h : Separate L s) {x : ι → Bop K} (k : ∀ a, (x a).On (L a).allSites) (z) :
    .prod .univ x * d.tensor s z = .prod .univ fun a => x a * s a (z a) := by
  have ⟨S, e, o⟩ := h
  rw [d.tensor_apply h, Bop.prod_mul e (fun a => (k a).mono (o a).1) fun a => (o a).2 _]

theorem only_tensor (h : Separate L s) (m : ∀ a, MeasurableSet (Z a)) :
    (Label.pi L d).only (.pi .univ Z) (d.tensor s) = d.tensor fun a => (L a).only (Z a) (s a) := Fun.ext fun z => by
  simp only [d.tensor_apply (h.only Z), Cuts.only_apply, d.cut_pi m, d.prod_mul_tensor h fun a => (L a).cut_on_allSites (Z a)]

theorem app_onFactor_tensor (h : Separate L s) (a) {A} (o : IsOper A) :
    (Label.pi L d).app (fun i => onFactor a (A i)) (d.tensor s) = d.tensor (update s a ((L a).app A (s a))) := Fun.ext fun z => by
  rw [← update_eq_self a z, ← slice_apply, ← slice_apply, d.slice_app a z o, d.slice_tensor h, d.slice_tensor (h.update_app a o), map_smul]
  simp only [update_self, update_of_ne (Subtype.prop (p := (· ≠ a)) _)]

theorem app_tensor (h : Separate L s) (o : ∀ a, IsOper (A a)) :
    (Label.pi L d).app (fun i => onFactors (A · i)) (d.tensor s) = d.tensor fun a => (L a).app (A a) (s a) := by
  let B (F : List ι) (i f) := F.foldr (fun a => onFactor (P := P) a (A a i)) f
  let t (F : List ι) (a) : (L a).Fun := if a ∈ F then (L a).app (A a) (s a) else s a
  have k (F : List ι) (n : F.Nodup) : IsOper (B F) ∧ Separate L (t F) ∧ (Label.pi L d).app (B F) (d.tensor s) = d.tensor (t F) := by
    induction F with
    | nil => exact ⟨.id, by simpa [t, B]⟩
    | cons a F ih =>
      rw [List.nodup_cons] at n
      obtain ⟨b, h, e⟩ := ih n.2
      rw [show t (a :: F) = update (t F) a ((L a).app (A a) (t F a)) by simp +contextual [t, eq_update_iff, n.1],
        ← d.app_onFactor_tensor h a (o a), ← e]
      exact ⟨(o a).onFactor.comp b, h.update_app a (o a), congr($(app_comp (o a).onFactor b) _)⟩
  exact (k _ (Finset.nodup_toList _)).2.2.trans (by simp [t])

theorem mul_tensor (h : Separate L s) {f : ∀ a, σ → P a → Cl} (o : ∀ a, IsMult (f a)) :
    (Label.pi L d).mul (fun i => outer (f · i)) (d.tensor s) = d.tensor fun a => (L a).mul (f a) (s a) := by
  refine .trans ?_ (d.app_tensor h fun a => (o a).isOper)
  exact congr((Label.pi L d).app $(funext₂ fun i g => (onFactors_subst (f · i) (fun _ z => z) g).symm) _)

theorem push_tensor (h : Separate L s) (γ) : (Label.pi L d).push γ (d.tensor s) = d.tensor fun a => (L a).push (γ a) (s a) := Fun.ext fun z => by
  simp only [d.tensor_apply (h.push γ), Label.push_apply]; exact d.prod_mul_tensor h (fun a => (L a).on_move ..) _

theorem act_tensor (h : Separate L s) (γ) : (Label.pi L d).act (.pi j) γ (d.tensor s) = d.tensor fun a => (L a).act (j a) (γ a) (s a) := by
  rw [Label.act_eq, d.push_tensor h]; exact d.mul_tensor (h.push γ) fun a => (j a).isMult (γ a)

theorem tensor_mem_sections (h : Separate L s) (m : ∀ a, s a ∈ (L a).sections (j a)) : d.tensor s ∈ (Label.pi L d).sections (.pi j) :=
  d.mem_sections.2 fun a z => d.slice_tensor h a z ▸ Submodule.smul_mem _ _ (m a)

theorem leOver_tensor (h : Separate L s) {𝕜} {ρ : ∀ a, σ → H a → P a → ℝ≥0} (w : ∀ a, IsWeight (ρ a)) (l : ∀ a, (L a).LeOver 𝕜 (s a) (ρ a)) :
    (Label.pi L d).LeOver 𝕜 (d.tensor s) (piWeight ρ) := fun R Z τ m b => by
  choose n Y x M D U _ E using fun a => (w a).exists_partition R (L a).bounded subset_closure (by simpa using measurable_window L 1 a)
  refine Cuts.in_of_partition _ (B := fun k : ∀ a, Fin (n a) => Set.pi univ fun a => Y a (k a)) m (fun k => .univ_pi fun a => M a _)
    (fun k k' n => disjoint_univ_pi.2 ((ne_iff.1 n).imp fun a n => D a n)) (by simp only [iUnion_univ_pi, U, window_pi]) fun k g ⟨p, q⟩ => ?_
  rw [d.only_tensor h fun a => M a (k a), funext (d.tensor_apply (h.only _))]
  refine d.in_prod (h.only _) (ρ := fun a i => ρ a i (g a)) (fun a => ?_) (b.mono fun i b => b g ⟨p, fun a o => (U a).le (mem_iUnion_of_mem _ (q a o))⟩)
  rw [funext (Cuts.only_apply _ _)]
  exact l a R _ _ (M a _) (.of_forall fun i g' m z n => ((E a _ _ m.1 i n).trans (E a _ _ (q a trivial) i n).symm).le)

theorem le_tensor (h : Separate L s) {ρ : ∀ a, σ → H a → P a → ℝ≥0} (w : ∀ a, IsWeight (ρ a)) (l : ∀ a, (L a).Le (s a) (ρ a)) :
    (Label.pi L d).Le (d.tensor s) (piWeight ρ) :=
  have _ (a) := (IsFoliation.transversal (P := P a) (Γ := Γ a) (H := H a)).borel
  ⟨by simpa [(l _).only_univ] using d.only_tensor h fun _ => .univ, (eventually_all.2 fun a => (l a).eventually).exists.imp fun _ => d.leOver_tensor h w⟩

end Apart

end SteinbergRankThree.Lam
