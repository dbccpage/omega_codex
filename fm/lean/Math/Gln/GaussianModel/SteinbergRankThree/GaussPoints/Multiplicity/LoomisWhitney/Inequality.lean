import Gln.GaussianModel.MaassForms.RichFields.Hall
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers

noncomputable section
namespace SteinbergRankThree.Gauss.LoomisWhitneyProductFibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {L : Lin} [Tensor L] [Complete L] {S T U : Set Site} {K K' Z : L.Sub Unit} {c : ℝ}

def inner (U : Set Site) (K : L.Sub Unit) : L.Sub Unit := ⨆ Z : {Z // On U Z ∧ Z ≤ K}, Z.1

theorem on_inner : On U (inner U K) := (On.closed U).iSup_mem fun Z => Z.2.1

theorem inner_le : inner U K ≤ K := iSup_le fun Z => Z.2.2

theorem le_inner (o : On U Z) (l : Z ≤ K) : Z ≤ inner U K := le_iSup (fun Z : {Z // On U Z ∧ Z ≤ K} => Z.1) ⟨Z, o, l⟩

theorem inner_mono (s : T ⊆ U) (l : K ≤ K') : inner T K ≤ inner U K' := le_inner (On.mono on_inner s) (inner_le.trans l)

def Grows (U : Set Site) (c : ℝ) (K : L.Sub Unit) : Prop := ∀ Z, On U Z → c * exc Z (inner U K) ≤ exc Z K

theorem Grows.le (g : Grows U c K) (t : T ⊆ U) (d : Disjoint S U) (cS : S.Countable) (cT : T.Countable) :
    c * (1 - rk (inner T K)) ≤ 1 - rk (inner (S ∪ T) K) := by
  set C := inner T K
  set K' := inner (S ∪ T) K
  have l : C ≤ K' := inner_mono Set.subset_union_right le_rfl
  have h : Supermodular (fun Z => On Sᶜ Z ∧ C ≤ Z) fun Z => c * rk Z - rk (Z ⊔ K') :=
    { nonempty := ⟨⊤, by simp⟩
      sup x y := ⟨Class.sup _ x.1 y.1, le_sup_of_le_left x.2⟩
      inf x y := ⟨Class.inf _ x.1 y.1, le_inf x.2 y.2⟩
      add_le {X Y} _ _ := by
        have := rk_sup_add_inf (X ⊔ K') (Y ⊔ K')
        rw [← sup_sup_distrib_right] at this
        linear_combination this - c * rk_sup_add_inf X Y + rk_mono (show X ⊓ Y ⊔ K' ≤ (X ⊔ K') ⊓ (Y ⊔ K') by order)
      closed _ := .and (.and (On.closed Sᶜ Unit) isClosed_Ici) (isClosed_le continuous_const (by fun_prop))
      bounded := ⟨|c|, fun Z _ => by nlinarith [rk_nonneg Z, rk_le_one Z, rk_nonneg (Z ⊔ K'), le_abs_self c, abs_nonneg c]⟩ }
  have o := h.on_leastMax (cS.union cT) fun g f Z z => by
    have a : perm g C = C := On.fixed on_inner fun s m => f s (.inr m)
    have b : perm g K' = K' := On.fixed on_inner f
    refine ⟨⟨?_, a ▸ (perm g).mono z.2⟩, ?_⟩
    · simpa only [g.image_compl, Site.image_of_fix fun s m => f s (.inl m)] using On.image z.1 g
    · nth_rw 2 [← b]; rw [← Hom.map_sup, Emb.rk_eq, Emb.rk_eq]
  have m := h.least
  have least {X} (x : IsMaximiser (fun Z => On Sᶜ Z ∧ C ≤ Z) (fun Z => c * rk Z - rk (Z ⊔ K')) X) := x.leastMax_le
  generalize leastMax (L := L) (ι := Unit) _ _ = Z at o m least
  replace o : On T Z := On.mono (On.inter o m.mem.1) (by grind)
  have le : Z ≤ Z ⊓ inner U K := least <| m.of_le ⟨Class.inf _ m.mem.1 (On.compl on_inner d), le_inf m.mem.2 (inner_mono t le_rfl)⟩ <| by
    have h₁ : exc Z K ≤ exc Z (Z ⊓ inner U K ⊔ K') := excess_mono₃ le_rfl (sup_le (inf_le_right.trans inner_le) inner_le)
    have h₂ := (g Z (On.mono o t)).trans h₁
    rw [exc, exc, ← sup_assoc, sup_inf_self] at h₂; linear_combination h₂ - c * rk_sup_add_inf Z (inner U K)
  have := m.le (Y := ⊤) (by simp)
  rw [(le_inner o (le.trans (inf_le_right.trans inner_le))).antisymm m.mem.2, sup_of_le_right l] at this
  simp at this; linarith

variable {α : Type} [Fintype α] {c : α → ℝ}

theorem exists_grows {T : α → Set Site} (p : ∀ i, 0 ≤ c i) (h : ∑ i, c i * (1 - rk (inner (T i) K)) < 1 - rk K) :
    ∃ K' ≥ K, K' ≠ ⊤ ∧ ∀ i, Grows (T i) (c i) K' := by
  let f (X : L.Sub Unit) := ∑ i, c i * rk (inner (T i) X)
  have mono {X Y : L.Sub Unit} (l : X ≤ Y) (i) := mul_le_mul_of_nonneg_left (rk_mono (inner_mono (le_refl (T i)) l)) (p i)
  obtain ⟨X, l, m⟩ := zorn_le_nonempty₀ {X | rk X - f X ≤ rk K - f K} (fun s sub ch X m => by
    have : Nonempty s := ⟨⟨X, m⟩⟩
    refine ⟨⨆ X : s, X.1, sub_le_iff_le_add.2 (rk_iSup_le ch.directedOn.directed_val fun Y => ?_), fun Y m => le_iSup (fun X : s => X.1) ⟨Y, m⟩⟩
    exact (sub_le_iff_le_add.1 (sub Y.2)).trans (add_le_add le_rfl (sum_le_sum fun i _ => mono (le_iSup (fun X : s => X.1) Y) i))) K (by simp)
  have x : rk X - f X ≤ rk K - f K := m.1
  refine ⟨X, l, ?_, fun i Z o => not_lt.1 fun k => ?_⟩
  · rintro rfl
    have : f ⊤ ≤ ∑ i, c i := sum_le_sum fun i _ => mul_le_of_le_one_right (p i) (rk_le_one _)
    simp [mul_sub] at h x; linarith
  have h₁ : c i * exc Z (inner (T i) X) ≤ f (Z ⊔ X) - f X := by
    refine le_trans ?_ ((single_le_sum (fun i _ => sub_nonneg.2 (mono (le_sup_right : X ≤ Z ⊔ X) i)) (mem_univ i)).trans (sum_sub_distrib ..).le)
    rw [← mul_sub, exc]; have := p i; gcongr; exact sup_le (le_inner o le_sup_left) (inner_mono le_rfl le_sup_right)
  have z : Z ≤ X := le_sup_left.trans (m.2 (show rk (Z ⊔ X) - _ ≤ _ by rw [exc] at k; linarith) le_sup_right)
  simp [excess_eq_zero₂.2 z, excess_eq_zero₂.2 (le_inner o z)] at k

theorem prod_le {S : α → Set Site} {J : α → L.Sub Unit} (cS : ∀ i, (S i).Countable) (d : Pairwise fun i j => Disjoint (S i) (S j))
    (k : On (⋃ i, S i) K) (p : ∀ i, 0 ≤ c i) (o : ∀ i, On (S i)ᶜ (J i)) (l : ∀ i, J i ≤ K) (h : ∑ i, c i * (1 - rk (J i)) < 1 - rk K) :
    ∏ i, c i ≤ 1 - rk K := by
  classical
  obtain ⟨X, le, n, g⟩ := exists_grows (T := fun i => (S i)ᶜ) (K := K) p <| h.trans_le' <| sum_le_sum fun i _ => by
    have := p i; gcongr; exact le_inner (o i) (l i)
  suffices ∀ s : Finset α, ∏ i ∈ s, c i ≤ 1 - rk (inner (⋃ i ∈ s, S i) X) from
    (this univ).trans (sub_le_sub_left (rk_mono (le_inner (by simpa using k) le)) _)
  intro s
  induction s using Finset.induction with
  | empty =>
    have e := (On.indep on_inner on_inner (Set.disjoint_empty ∅) : Indep (inner ∅ X) (inner ∅ X)).rk_inf
    have l := rk_strictMono ((inner_le (U := ∅)).trans_lt n.lt_top)
    rw [inf_idem] at e; rw [prod_empty, show ⋃ i ∈ (∅ : Finset α), S i = ∅ by simp]; simp at l; nlinarith
  | insert i s _ ih =>
    rw [prod_insert ‹_›, set_biUnion_insert]
    exact (mul_le_mul_of_nonneg_left ih (p i)).trans <| (g i).le (Set.iUnion₂_subset fun j m => (d (by grind : j ≠ i)).subset_compl_right)
      disjoint_compl_right (cS i) (s.countable_toSet.biUnion fun j _ => cS j)

end SteinbergRankThree.Gauss.LoomisWhitneyProductFibre
