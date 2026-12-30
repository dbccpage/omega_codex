import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.ExternalProduct
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.ImagesKernels

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Function MulOpposite Jets

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι] {P Γ H : ι → Type}
  [∀ a, Leaf (P a)] [∀ a, TopologicalSpace (H a)] [∀ a, MeasureSpace (H a)] [∀ a, Group (Γ a)] [∀ a, MulAction (Γ a) (P a)] [∀ a, MulAction (Γ a) (H a)]
  [∀ a, IsLamination (P a) (Γ a) (H a)] {L : ∀ a, Label K (P a) (Γ a) (H a)} {j : ∀ a, Cocycle σ (P a) (Γ a)} {Z : ∀ a, Set (H a)}
  {A : ∀ a, σ → (P a → Cl) → P a → Cl} {s : ∀ a, (L a).Fun}

def Apart.factor (d : Apart L) (a : ι) (Z : Set (H a)) (A : σ → (P a → Cl) → P a → Cl) : (Label.pi L d).End :=
  (Label.pi L d).only (eval a ⁻¹' Z) * (Label.pi L d).app fun i => onFactor a (A i)

theorem Apart.factor_tensor (d : Apart L) (h : Separate L s) (e : ∀ a, (L a).only .univ (s a) = s a) (a) {Z A} (m : MeasurableSet Z) (o : IsOper A) :
    d.factor a Z A (d.tensor s) = d.tensor (update s a ((L a).only Z ((L a).app A (s a)))) := by
  rw [factor, Module.End.mul_apply, d.app_onFactor_tensor h a o, Set.eval_preimage,
    d.only_tensor (h.update_app a o) ((forall_update_iff _ fun a (Z : Set (H a)) => MeasurableSet Z).2 (by simpa))]
  exact congrArg _ (by simp +contextual [eq_update_iff, e])

namespace Label.Source

variable (T : ∀ a, (L a).Source (j a)) (d : Pairwise fun a b => Disjoint (T a).sites (T b).sites)

include d in
theorem separate : Separate L fun a => (T a).sec := ⟨_, d, fun a => ⟨Set.union_subset (T a).label_subset (T a).chart_subset, (T a).on_sec⟩⟩

include d in
theorem apart : Apart L := (separate T d).apart

theorem sum_inv_mul_tensor {S : ι → Set Site} (k : Pairwise fun a b => Disjoint (S a) (S b)) (l : ∀ a, (T a).sites ⊆ S a) (o : ∀ a z, (s a z).On (S a)) :
    ∑ z ∈ Fintype.piFinset fun a => (T a).points, (Bop.prod .univ fun a => (T a).inv (z a)) * (apart T d).tensor s z =
      .prod .univ fun a => (T a).code (s a) := by
  simp only [code_apply, (apart T d).tensor_apply ⟨S, k, fun a => ⟨(Set.union_subset (T a).label_subset (T a).chart_subset).trans (l a), o a⟩⟩]
  rw [Bop.prod_sum k fun a z => (((T a).on_inv z).mono (l a)).mul (o a z)]
  exact Finset.sum_congr rfl fun z _ => Bop.prod_mul k (fun a => ((T a).on_inv _).mono (l a)) fun a => o a _

theorem exists_smul_tensor {t} (m : t ∈ (Label.pi L (apart T d)).sections (.pi j)) : ∃ c : Bop K, op c • (apart T d).tensor (fun a => (T a).sec) = t := by
  have h (F : Finset ι) : ∃ c : (∀ a, P a) → Bop K, (∀ y z, (∀ a ∉ F, y a = z a) → c y = c z) ∧ ∀ z, t z = (Bop.prod F fun a => (T a).sec (z a)) * c z := by
    induction F using Finset.induction with
    | empty => exact ⟨t, fun y z e => congrArg t (funext (by simpa using e)), by simp⟩
    | insert a F n h =>
      obtain ⟨c, k, e⟩ := h
      refine ⟨fun z => ∑ y ∈ (T a).points, (T a).inv y * c (update z a y), fun y z h => Finset.sum_congr rfl fun x _ => congrArg _ (k _ _ fun b m => ?_),
        fun z => ?_⟩
      · obtain rfl | n := eq_or_ne b a; exacts [by simp, by simp [n, h, m]]
      have g := congr($((T a).generates ((apart T d).mem_sections.1 m a z)) (z a))
      simp only [Jets.smul_apply, unop_op, Apart.slice_apply, update_eq_self] at g
      rw [← g, Bop.prod_insert d (fun a => (T a).on_sec _) n, mul_assoc, Finset.mul_sum _ _ (Bop.prod ..)]
      refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
      rw [e, Bop.prod_congr fun b m => congrArg (T b).sec (update_of_ne (ne_of_mem_of_not_mem m n) y z)]
      exact (Bop.commute_prod fun b m => ((T a).on_inv y).commute ((T b).on_sec _) (d (ne_of_mem_of_not_mem m n).symm)).left_comm _
  obtain ⟨⟨c, k, e⟩, ⟨y⟩⟩ := And.intro (h .univ) (Leaf.nonempty (P := ∀ a, P a))
  exact ⟨c y, Fun.ext fun z => by rw [e, k z y (by simp), ← (apart T d).tensor_apply (separate T d)]; rfl⟩

@[simps] def pi : (Label.pi L (apart T d)).Source (.pi j) where
  sites := ⋃ a, (T a).sites
  countable := Set.countable_iUnion fun a => (T a).countable
  label_subset := Set.iUnion_mono fun a => (T a).label_subset
  chart_subset := (Set.subset_union_right.trans (apart T d).allSites_pi.le).trans
    (Set.iUnion_mono fun a => Set.union_subset (T a).label_subset (T a).chart_subset)
  sec := (apart T d).tensor fun a => (T a).sec
  sec_mem := (apart T d).tensor_mem_sections (separate T d) fun a => (T a).sec_mem
  on_sec z := (apart T d).tensor_apply (separate T d) z ▸ Bop.on_prod_iUnion fun a => (T a).on_sec _
  points := Fintype.piFinset fun a => (T a).points
  inv z := .prod .univ fun a => (T a).inv (z a)
  on_inv _ := Bop.on_prod_iUnion fun a => (T a).on_inv _
  generates m := by
    obtain ⟨c, rfl⟩ := exists_smul_tensor T d m
    refine Fun.ext fun z => ?_
    simp only [Jets.smul_apply, unop_op, ← mul_assoc, ← Finset.sum_mul]
    rw [sum_inv_mul_tensor T d d (fun _ => le_rfl) fun a => (T a).on_sec, (apart T d).tensor_apply (separate T d)]
    exact congrArg (· * c) ((Bop.prod_mul d (fun a => (T a).on_sec _) fun a => (T a).on_proj).trans
      (Bop.prod_congr fun a _ => DFunLike.congr_fun (T a).proj_smul_sec (z a)))

theorem code_tensor {S : ι → Set Site} (k : Pairwise fun a b => Disjoint (S a) (S b)) (l : ∀ a, (T a).sites ⊆ S a) (o : ∀ a z, (s a z).On (S a)) :
    (pi T d).code ((apart T d).tensor s) = .prod .univ fun a => (T a).code (s a) := (code_apply ..).trans (sum_inv_mul_tensor T d k l o)

theorem proj_pi : (pi T d).proj = .prod .univ fun a => (T a).proj := code_tensor T d d (fun _ => le_rfl) fun a => (T a).on_sec

theorem space_pi : (pi T d).space = ⨅ a, (T a).space := by simp [space, proj_pi, Bop.range_prod d fun a => (T a).on_proj]

theorem sub_ker_of_tensor {Φ : ∀ a, (L a).End} {Ψ : (Label.pi L (apart T d)).End} (o : ∀ a z, (Φ a (T a).sec z).On (T a).sites)
    (e : Ψ (pi T d).sec = (apart T d).tensor fun a => Φ a (T a).sec) :
    (pi T d).sub (LinearMap.ker Ψ) = (pi T d).space ⊓ ⨆ a, (T a).sub (LinearMap.ker (Φ a)) := by
  have _ (a) : Nonempty (P a) := Leaf.nonempty
  simp only [sub_ker, e, (apart T d).tensor_apply ⟨_, d, fun a => ⟨Set.union_subset (T a).label_subset (T a).chart_subset, o a⟩⟩, space_pi]
  rw [Bop.iInf_ker_prod d o]
  simpa using (iInf_inf_iSup d (fun a => (T a).on_space) (fun a => on_iInf fun z => (o a z).on_ker) .univ).symm

theorem sub_ker_pi (m : ∀ a, MeasurableSet (Z a)) (o : ∀ a, IsOper (A a)) :
    (pi T d).sub (LinearMap.ker ((Label.pi L (apart T d)).only (.pi .univ Z) * (Label.pi L (apart T d)).app fun i => onFactors (A · i))) =
      (pi T d).space ⊓ ⨆ a, (T a).sub (LinearMap.ker ((L a).only (Z a) * (L a).app (A a))) :=
  sub_ker_of_tensor T d (fun a => (T a).on_only_app _ (o a)) <| by
    rw [Module.End.mul_apply, pi_sec, Apart.app_tensor _ (separate T d) o, Apart.only_tensor _ ((separate T d).app o) m]; rfl

theorem sub_ker_only_univ_app_id_eq_bot (a) : (T a).sub (LinearMap.ker ((L a).only .univ * (L a).app fun _ f => f)) = ⊥ := by
  rw [← sub_sections_inf, ← (T a).sub_bot, app_id, mul_one]
  exact congrArg _ (bot_unique fun s h => (mem_sections.1 h.1).1.symm.trans h.2)

theorem sub_ker_prod {F : List ι} (n : F.Nodup) (m : ∀ a ∈ F, MeasurableSet (Z a)) (o : ∀ a ∈ F, IsOper (A a)) :
    (pi T d).sub (LinearMap.ker (F.map fun a => (apart T d).factor a (Z a) (A a)).prod) =
      (pi T d).space ⊓ ⨆ a ∈ F, (T a).sub (LinearMap.ker ((L a).only (Z a) * (L a).app (A a))) := by
  let Φ (F : List ι) (a) : (L a).End := if a ∈ F then (L a).only (Z a) * (L a).app (A a) else 1
  have k {F : List ι} (o : ∀ a ∈ F, IsOper (A a)) (a z) : (Φ F a (T a).sec z).On (T a).sites := by
    unfold Φ; split_ifs with h; exacts [(T a).on_only_app _ (o a h) z, (T a).on_sec z]
  refine (sub_ker_of_tensor T d (k o) ?_).trans (congrArg _ (iSup_congr fun a => by by_cases h : a ∈ F <;> simp [Φ, h, Module.End.one_eq_id]))
  induction F with
  | nil => simp [Φ]
  | cons a F ih =>
    rw [List.nodup_cons] at n; rw [List.forall_mem_cons] at m o
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih n.2 m.2 o.2,
      Apart.factor_tensor _ ⟨_, d, fun a => ⟨Set.union_subset (T a).label_subset (T a).chart_subset, k o.2 a⟩⟩ (fun b => ?_) a m.1 o.1]
    · exact congrArg _ (by simp +contextual [update_eq_iff, Φ, n.1])
    · by_cases h : b ∈ F
      exacts [by simp [Φ, h, Cuts.only_only .univ (m.2 b h)], by simpa [Φ, h] using (mem_sections.1 (T b).sec_mem).1]

theorem sub_ker_factor (a) {Z A} (m : MeasurableSet Z) (o : IsOper A) :
    (pi T d).sub (LinearMap.ker ((apart T d).factor a Z A)) = (pi T d).space ⊓ (T a).sub (LinearMap.ker ((L a).only Z * (L a).app A)) := by
  simpa [m, o] using sub_ker_prod T d (F := [a]) (Z := update (fun _ => ∅) a Z) (A := update 0 a A)

theorem sub_ker_pair {a b} (n : a ≠ b) {Z Z' A A'} (m : MeasurableSet Z) (m' : MeasurableSet Z') (o : IsOper A) (o' : IsOper A') :
    (pi T d).sub (LinearMap.ker ((apart T d).factor a Z A * (apart T d).factor b Z' A')) =
      (pi T d).space ⊓ ((T a).sub (LinearMap.ker ((L a).only Z * (L a).app A)) ⊔ (T b).sub (LinearMap.ker ((L b).only Z' * (L b).app A'))) := by
  simpa [m, o, m', o', n, iSup_or, iSup_sup_eq] using
    sub_ker_prod T d (F := [a, b]) (Z := update (update (fun _ => ∅) a Z) b Z') (A := update (update 0 a A) b A')

end Label.Source

end SteinbergRankThree.Lam
