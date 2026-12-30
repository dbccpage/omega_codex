import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Boxes
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Weight

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open GaussianFoundations Maass RankTwoForms Half Lam Filter Function MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} {ψ : Gt → ℝ}

def cellOn (a : ι) (x : Point) (ψ : Gt → ℝ) (i : σ) (g : ι → G) (z : ι → Hs) : ℝ≥0 := cellWeight x ψ i (g a) (z a)

variable [Fintype ι]

theorem isWeight_cellOn (h : IsSimple ψ) (a : ι) (x) : IsWeight (cellOn (σ := σ) a x ψ) :=
  IsWeight.eval (H := fun _ : ι => G) (P := fun _ => Hs) a (h.isWeight x)

theorem keeps_cellOn (a : ι) (x ψ) : (1 : Cocycle σ (ι → Hs) (ι → Γ)).Keeps (cellOn a x ψ) := .of_invariant fun _ _ _ _ => cellWeight_smul ..

variable [DecidableEq ι] (T : DisjointFramings K ι)

theorem exists_taylorAlong_point (a : ι) (x : Hs) (R) : ∃ R', ∀ 𝕜 B n,
    ∀ f ∈ Sec 𝕜 (region (ι → Hs) R') fun z => B * gap x (z a) ^ n, ∀ z ∈ region _ R, taylorAlong n a (fun _ : ι → Hs => x) f z = 0 := by
  obtain ⟨R₁, h⟩ := exists_region x
  obtain ⟨C, k⟩ := exists_gap_le (R ⊔ R₁)
  refine ⟨R ⊔ R₁, fun 𝕜 B n f s z m => ?_⟩
  obtain ⟨_, e⟩ := (IsGraph.eventually_slice ⟨f, mem_Fn.2 s.1⟩ z a).exists
  obtain ⟨r, p, l⟩ := exists_pos_mul_lt one_pos (height x)
  refine congrFun (taylorPoly_eq_zero_of_le (B := B * C ^ n) e p fun y q => ?_) _
  have u : x ∈ region Hs (R ⊔ R₁) := region_mono le_sup_right h
  have v : y ∈ region Hs (R ⊔ R₁) := by rwa [mem_region_iff_height, height_eq_of_mem_disc (by rwa [mul_comm]) q, ← mem_region_iff_height]
  refine (s.2 (update z a y) (mem_region_pi.2 ((forall_update_iff z fun _ y => y ∈ region Hs _).2
    ⟨v, fun c _ => region_mono le_sup_left (mem_region_pi.1 m c)⟩))).trans ?_
  simp only [update_self]
  grw [gap_comm, (k _ v _ u).1, nnnorm_coord_sub_eq, mul_pow, mul_assoc]

theorem sub_ideal_cellOn_le (h : IsSimple ψ) (a x) : T.source.sub (T.ideal (cellOn a x ψ)) ≤ (T a).source.sub ((T a).label.cellKer x ψ) := by
  suffices l : T.ideal (cellOn a x ψ) ≤ T.label.boxKer [a] (fun _ => x) fun _ => ψ by
    grw [l, T.sub_boxKer (List.nodup_singleton a), inf_le_right]; simp
  have μ : IsWeight T.metric := .pi fun _ => (isMetric_metric _).1
  refine fun s p => Cuts.mem_boxKer.2 fun Z y t k => ?_
  obtain ⟨-, c, l⟩ := (Label.mem_T (μ.mul (isWeight_cellOn h a x))).1 p
  obtain ⟨m, u, e, k⟩ := k a (by simp)
  have w := (IsMetric.size c).1.mul μ
  have v : IsWeight fun (_ : σ) (_ : ι → G) (z : ι → Hs) => gap (y a) (z a) := .of_bounded fun _ => ⟨1, fun _ _ => gap_le_one ..⟩
  rw [List.map_singleton, List.prod_singleton]
  refine (Cuts.only_app _ (isOper_point ..) s).trans (Cuts.Le.eq_zero ?_)
  refine (l.only (measurable_pi_apply a m) fun R => ?_).app (w.mul (v.power (.expo (t a)))) (isOper_point ..) (.of_forall fun 𝕜 R ε _ => ?_)
  · filter_upwards [(h.finite.insert 0).eventually_all.2 fun r _ => eventually_imp_distrib_left.2 (scaledExponent_mono (σ := σ) (s := t a) (t := r))]
      with i d g p z _
    grw [cellOn, h.cellWeight_le x i (g a) (y a), mul_assoc,
      pow_le_pow_right_of_le_one' (gap_le_one ..) (d _ (h.thickness_mem ..) ((k _ p.1).trans (h.le_thickness (onLeaf_smul e _))))]
  obtain ⟨R', e⟩ := exists_taylorAlong_point a (y a) R
  obtain ⟨c, l⟩ := (w.eventually_le R' T.label.bounded).exists
  refine ⟨R', l.mono fun i l g p f q z r => ?_⟩
  simp [e 𝕜 (size c i) (expo (t a) i) f (Sec_mono le_rfl (fun z m => mul_le_mul' (l g (subset_closure p) z m) le_rfl) q) z r]

theorem on_sub_cellKer (F : Framing K) (x ψ) : On F.source.sites (F.source.sub (F.label.cellKer x ψ)) := by
  let Q (A : F.label.Sub) := Lam.Full A ∧ On F.source.sites (F.source.sub A)
  have k {S} (h : ∀ A ∈ S, Q A) : Q (sInf S) := sInf_eq_iInf' S ▸
    ⟨.iInf fun A => (h _ A.2).1, F.source.on_sub_iInf (fun A => (h _ A.2).1) fun A => (h _ A.2).2⟩
  suffices Q _ from this.2
  iterate 6 refine k (Set.forall_mem_range.2 fun _ => ?_)
  exact k (Set.forall_mem_range.2 fun _ => ⟨.ker _, F.source.on_sub_ker_app ‹_› (isOper_taylorPoly (.expo _) _)⟩)

theorem le_sub_ideal_cellOn (h : IsSimple ψ) (a x) :
    T.source.space ⊓ (T a).source.sub ((T a).label.cellKer x ψ) ≤ T.source.sub (T.ideal (cellOn a x ψ)) := by
  let R := ⋃ b : {b // b ≠ a}, (T b).source.sites
  let S := update (fun b => (T b).source.sites) a Rᶜ
  have r : (T a).source.sites ⊆ Rᶜ := (Set.disjoint_iUnion_left.2 fun b => T.disjoint b.2).subset_compl_left
  have l (b) : (T b).source.sites ⊆ S b := by obtain rfl | n := eq_or_ne b a <;> simp [S, *]
  have d : Pairwise fun a b => Disjoint (S a) (S b) := fun b c n => by
    have k (b) (n : b ≠ a) : Disjoint Rᶜ (T b).source.sites := Set.disjoint_compl_left_iff_subset.2 (Set.subset_iUnion_of_subset ⟨b, n⟩ le_rfl)
    simp only [S, update_apply]; split_ifs with p q q
    exacts [(n (p.trans q.symm)).elim, k c q, (k b p).symm, T.disjoint n]
  obtain ⟨c, o, -, -, e⟩ := Bop.exists_proj_off (S := R) (Set.countable_iUnion fun b => (T b).source.countable) (GaussianFoundations.On.mono (on_sub_cellKer (T a) x ψ) r)
  let s (b) : (T b).label.Fun := op (if b = a then c else 1) • (T b).source.sec
  have m (b) : s b ∈ (T b).label.sections (canonical (T b).w) := Submodule.smul_mem _ _ (T b).source.sec_mem
  have o (b z) : (s b z).On (S b) := (((T b).source.on_sec z).mono (l b)).mul (by obtain rfl | n := eq_or_ne b a <;> simp [S, *])
  have k : ((T a).source.code (s a)).val.range = (T a).source.sub ((T a).label.cellKer x ψ) := by
    have : (1 - (T a).source.proj) * c = 0 := Bop.rank_eq_zero.1 <| le_antisymm (by
      grw [Bop.rank, Bop.range_mul, e, Label.Source.sub_le, Label.Source.space, ← Bop.range_mul, ← Bop.rank]; simp [sub_mul]) (rk_nonneg _)
    rw [sub_mul, one_mul, sub_eq_zero] at this
    rw [← e, this]; simp [s, Label.Source.proj]
  let ρ (b) : σ → G → Hs → ℝ≥0 := if b = a then cellWeight x ψ else 1
  have w (b) : IsWeight (metric (T b).w * ρ b) := (isMetric_metric _).1.mul (by simp only [ρ]; split_ifs; exacts [h.isWeight x, .const 1])
  have v (b) : s b ∈ (T b).label.T (canonical (T b).w) (metric (T b).w * ρ b) := by
    simp only [ρ]; split_ifs with n
    · subst n; exact ((T b).label.T_cellWeight (T b).pos.le h x).ge ⟨m b, ((T b).source.mem_iff (Cuts.full_cellKer ..) (m b)).2 k.le⟩
    · rw [mul_one, Label.T_eq_sections (isMetric_metric _) (keeps_metric _)]; exact m b
  choose t v using fun b => ((Label.mem_T (w b)).1 (v b)).2
  have p : Separate (fun b => (T b).label) s :=
    ⟨S, d, fun b => ⟨(Set.union_subset (T b).source.label_subset (T b).source.chart_subset).trans (l b), o b⟩⟩
  have q : T.apart.tensor s ∈ T.ideal (cellOn a x ψ) := by
    refine (Label.mem_T ((IsWeight.pi fun _ => (isMetric_metric _).1).mul (isWeight_cellOn h a x))).2 ⟨T.apart.tensor_mem_sections p m, ∑ b, t b,
      (T.apart.le_tensor p (fun b => (IsMetric.size _).1.mul (w b)) v).mono fun _ => .of_forall fun i g _ z _ => ?_⟩
    simp only [piWeight, Pi.mul_apply, Finset.prod_mul_distrib]; simp [size_sum, ρ, ite_apply, cellOn]
  refine le_trans ?_ ((T.source.sub_span q.1).ge.trans (T.source.sub_mono ((Submodule.span_singleton_le_iff_mem ..).2 q)))
  rw [show T.source.code (T.apart.tensor s) = _ from Label.Source.code_tensor _ T.disjoint d l o,
    Bop.range_prod d fun b => (T b).source.on_code (l b) (o b)]
  refine le_iInf₂ fun b _ => ?_
  obtain rfl | n := eq_or_ne b a
  exacts [inf_le_right.trans k.ge, inf_le_left.trans ((T.space_le b).trans (by simp [s, n, Label.Source.space, Label.Source.proj]))]

end SteinbergRankThree.CoordinateGeneration
