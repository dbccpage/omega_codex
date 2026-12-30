import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.PassiveFactor.Module
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Division.OperatorLift

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Lam Filter Function MulOpposite

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Bop.exists_eq_prod_mul {P : Type} [Nonempty P] {S : ι → Set Site} (d : Pairwise fun a b => Disjoint (S a) (S b)) {g : ι → P → Bop K}
    (o : ∀ a z, (g a z).On (S a)) {v : (ι → P) → Bop K} (h : ∀ a, ∃ (A : Finset P) (c : P → Bop K), (∀ y, ∀ b ≠ a, (c y).On (S b)ᶜ) ∧
      ∀ z, g a (z a) * ∑ y ∈ A, c y * v (update z a y) = v z) : ∃ c, ∀ z, v z = prod .univ (fun a => g a (z a)) * c := by
  have h (F : Finset ι) : ∃ c : (ι → P) → Bop K, (∀ y z, (∀ a ∉ F, y a = z a) → c y = c z) ∧ ∀ z, v z = (prod F fun a => g a (z a)) * c z := by
    induction F using Finset.induction with
    | empty => exact ⟨v, fun y z e => congrArg v (funext (by simpa using e)), by simp⟩
    | insert a F n k =>
      obtain ⟨⟨c, k, e⟩, A, q, off, h⟩ := And.intro k (h a)
      refine ⟨fun z => ∑ y ∈ A, q y * c (update z a y), fun y z h => Finset.sum_congr rfl fun x _ => congrArg _ (k _ _ fun b m => ?_), fun z => ?_⟩
      · obtain rfl | n := eq_or_ne b a; exacts [by simp, by simp [n, h, m]]
      rw [← h, prod_insert d (fun a => o a _) n, mul_assoc, Finset.mul_sum _ _ (prod ..)]
      refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
      rw [e, prod_congr fun b m => congrArg (g b) (update_of_ne (ne_of_mem_of_not_mem m n) y z)]
      exact (commute_prod fun b m => (off y b (ne_of_mem_of_not_mem m n)).commute (o b _) disjoint_compl_left).left_comm _
  obtain ⟨c, k, e⟩ := h .univ
  exact ⟨c Classical.ofNonempty, fun z => by rw [e, k z _ (by simp)]⟩

variable [Datum] {σ : Scale} [AdicField σ K]

namespace Lam

open Dim in
theorem Jets.exists_reproducing {P : Type} [Leaf P] (J : Jets K P) {A : σ → _} {r} (h : IsProjection A r) : ∃ (S : Finset P) (e : S → J.Fun),
    (∀ y z, (e y z).On J.chart.sites) ∧ (∀ y, J.app A (e y) = e y) ∧ ∀ s z, J.app A s z = ∑ y, e y z * J.app A s y := by
  obtain ⟨𝕜, S, D, e, -, b, p⟩ := exists_dual J h
  have o (y) := ordinary_jetMat J fun R => (b R).imp fun _ h => h.mono fun _ h v => (h (y, v)).1
  choose g fix j using fun y => exists_fixed J h.isOper fun R => (b R).imp fun _ h => h.mono fun _ h v => h (y, v)
  refine ⟨S, g, fun y z => j y z ▸ on_ordOp .., fix, fun s z => ?_⟩
  obtain ⟨t, b⟩ := s.exists_bdd 1
  obtain ⟨𝕜, l, -⟩ := h.isOper.eventually.exists
  simp only [j]
  refine (IsTest.jet J z).eq (.sum (F := .univ) fun (y : S) _ => (IsTest.jet J y).mul (o y z)) ((b.lies_app fun _ : Unit => h.isOper).apply ()) ?_
  filter_upwards [p, l]
  rintro i h l _ ⟨_, ⟨f, m, rfl⟩, rfl⟩
  simp only [Dim.jet_eq J (l.isFn (m.1.mono bot_le)), jetMat_mulVec, ← map_sum]
  exact congrArg _ ((h.2.2 f m.1).symm.trans (Fintype.sum_prod_type _))

theorem _root_.SteinbergRankThree.Rotations.TakesJets.exists_coefficients {F : Framing K} {V p t} (h : Rotations.TakesJets F V p t) {R : Set Site} (r : R.Countable)
    (d : Disjoint F.source.sites R) : ∃ (A : Finset Hs) (c : Hs → Bop K), (∀ y, (c y).On Rᶜ) ∧
      ∀ u z, F.label.jetsOn V p t F.source.sec z * ∑ y ∈ A, c y * F.label.jetsOn V p t u y = F.label.jetsOn V p t u z := by
  classical
  obtain n | n := le_total t 0
  · exact ⟨∅, 0, by simp, by simp [Cuts.jetsOn_of_nonpos n]⟩
  obtain ⟨S, e, o, fix, k⟩ := F.label.exists_reproducing (isProjection_hs n p)
  choose c off _ q using fun y => F.source.exists_solution_off r d (κ := Unit) (Φ := fun _ => F.label.jetsOn V p t)
    (fun _ => F.on_jetsOn F.source.on_sec) (fun _ => F.on_jetsOn (Z := V) (z := p) (t := t) fun z => (o y z).mono F.source.chart_subset)
    ((h.out (e y)).imp fun _ => .imp_right fun h _ => h)
  refine ⟨S, fun y => if m : y ∈ S then c ⟨y, m⟩ else 0, fun y => by dsimp only; split_ifs <;> simp [off], fun u z => ?_⟩
  have q (y) : F.label.jetsOn V p t F.source.sec z * c y = F.label.cut V * e y z :=
    congr($((map_smul (F.label.jetsOn V p t) ..).symm.trans (q y ())) z).trans (by rw [Cuts.jetsOn_apply, fix, Cuts.only_apply])
  have k := k (F.label.only V u) z
  rw [← Cuts.only_app V (isProjection_hs n p).isOper, ← Cuts.jetsOn_apply] at k
  simp only [← S.sum_coe_sort, Finset.mul_sum, Finset.coe_mem, dite_true, ← mul_assoc, q]
  simp only [mul_assoc, ← Finset.mul_sum, ← k]
  rw [← Cuts.only_apply, Cuts.jetsOn_apply, Cuts.only_only h.measurable h.measurable, Set.inter_self]

namespace DisjointFramings
variable (T : DisjointFramings K ι) {V : ι → Set G} (p : ι → Hs) (t : ι → ℝ) {F : List ι}

def listJets (V : ι → Set G) (p : ι → Hs) (t : ι → ℝ) (F : List ι) : T.label.End := (F.map fun a => T.label.pointJets a (V a) (p a) (t a)).prod

theorem listJets_sec (n : F.Nodup) (m : ∀ a ∈ F, MeasurableSet (V a)) (z) : T.listJets V p t F T.source.sec z =
    .prod .univ fun a => (if a ∈ F then (T a).label.jetsOn (V a) (p a) (t a) (T a).source.sec else (T a).source.sec) (z a) := by
  let g (F : List ι) (a) := if a ∈ F then (T a).label.jetsOn (V a) (p a) (t a) (T a).source.sec else (T a).source.sec
  have k (F) : Separate (fun a => (T a).label) (g F) := ⟨_, T.disjoint, fun a => ⟨Set.union_subset (T a).source.label_subset (T a).source.chart_subset, by
    unfold g; split_ifs; exacts [(T a).on_jetsOn (T a).source.on_sec, (T a).source.on_sec]⟩⟩
  refine .trans (DFunLike.congr_fun ?_ z) (T.apart.tensor_apply (k F) z)
  induction F with
  | nil => rfl
  | cons a F ih =>
    rw [List.nodup_cons] at n
    refine (congrArg (T.label.pointJets ..) (ih n.2 fun b h => m b (.tail _ h))).trans
      ((T.apart.factor_tensor (k F) (fun b => ?_) a (m a (.head _)) (isOper_taylorPoly (.expo _) _)).trans (congrArg _ ?_))
    · unfold g; split_ifs with h
      · rw [Cuts.jetsOn_apply, Cuts.only_only .univ (m b (.tail _ h)), Set.univ_inter]
      · exact (Label.mem_sections.1 (T b).source.sec_mem).1
    · simp +contextual [update_eq_iff, g, n.1, Cuts.jetsOn_apply]

theorem exists_slice_listJets {a} (n : a ∈ F) (m : ∀ a ∈ F, MeasurableSet (V a)) (s z) :
    ∃ u, T.apart.slice a z (T.listJets V p t F s) = (T a).label.jetsOn (V a) (p a) (t a) u := by
  have o (a) := isOper_taylorPoly (.expo (σ := σ) (t a)) (p a)
  have x (a) := (o a).onFactor (P := fun _ => Hs) (a := a)
  obtain ⟨Φ, e⟩ : T.label.pointJets a (V a) (p a) (t a) ∣ T.listJets V p t F := by
    induction n with
    | head => exact ⟨_, rfl⟩
    | tail b l ih =>
      obtain rfl | n := eq_or_ne b a; · exact ⟨_, rfl⟩
      have c : Commute (T.label.along b (fun _ => p b) (t b)) (T.label.along a (fun _ => p a) (t a)) :=
        (Jets.app_comp (x b) (x a)).symm.trans ((Jets.app_congr ((x b).comp (x a)) ((x a).comp (x b))
          (((o b).onFactor_comm (P := fun _ => Hs) (o a) n).mono fun _ h => h ⊥)).trans (Jets.app_comp (x a) (x b)))
      obtain ⟨Φ, e⟩ := ih fun b h => m b (.tail _ h)
      have k {Y Y'} (m : MeasurableSet Y) (m' : MeasurableSet Y') : Commute (T.label.only Y) (T.label.only Y') := by
        rw [commute_iff_eq, ← Cuts.only_inter m m', Set.inter_comm, Cuts.only_inter m' m]
      replace k := k (measurable_pi_apply b (m b (.head _))) (measurable_pi_apply a (m a (.tail _ l)))
      refine ⟨T.label.pointJets b (V b) (p b) (t b) * Φ, (congrArg (_ * ·) e).trans (Commute.left_comm ?_ _)⟩
      exact .mul_left (.mul_right k (Cuts.commute_only_app _ (x a))) (.mul_right (Cuts.commute_only_app _ (x b)).symm c)
  refine ⟨_, .trans (congrArg _ ?_) (T.slice_factor (m a n) (o a) (s := T.label.only .univ (Φ s)) (by simp [Cuts.only_only]) z)⟩
  rw [e]
  change T.label.only _ (T.label.app (fun i => onFactor (P := fun _ => Hs) a (taylorPoly _ _)) _) = T.label.only _ (T.label.app _ _)
  rw [← Cuts.only_app _ (x a), Cuts.only_only (measurable_pi_apply a (m a n)) .univ, Set.inter_univ]

end Lam.DisjointFramings

namespace Rotations
variable {T : DisjointFramings K (Fin 4)} {Z : K.Sub Unit} {s : T.label.Fun}

theorem IsPassiveFactor.exists_decode (h : IsPassiveFactor T Z) {V : Fin 4 → Set G} {p : Fin 4 → Hs} {t : Fin 4 → ℝ}
    (k : ∀ a ≠ 3, TakesJets (T a) (V a) (p a) (t a)) (m : s ∈ T.passive Z) :
    ∃ c, (Bop.val c).range ≤ Z ∧ T.listJets V p t [0, 1, 2] (T.source.decode c) = T.listJets V p t [0, 1, 2] s := by
  have i : ∀ a : Fin 4, a ∈ [0, 1, 2] ↔ a ≠ 3 := by decide
  have v (a) (n : a ∈ [0, 1, 2]) := (k a ((i a).1 n)).measurable
  have _ : Nonempty Hs := Leaf.nonempty
  let g (a) : Hs → Bop K := ⇑(if a ∈ [0, 1, 2] then (T a).label.jetsOn (V a) (p a) (t a) (T a).source.sec else (T a).source.sec)
  have o (a) : ∀ z, (g a z).On (T a).source.sites := by unfold g; split_ifs; exacts [(T a).on_jetsOn (T a).source.on_sec, (T a).source.on_sec]
  have l {s} (a : Fin 4) (m : s ∈ T.passive Z) (n : a ≠ 3 := by decide) := h.pointJets_mem n (k a n).measurable (p a) (t a) m
  obtain ⟨π, off, r, e, own⟩ := h.exists_proj
  replace e := (e (T.listJets V p t [0, 1, 2] s)).1 (l 0 (l 1 (l 2 m)))
  replace off (y a) (n : a ≠ 3) := (off a n).mul (((T 3).source.on_inv y).mono (T.disjoint n).subset_compl_left)
  simp only [Finset.mul_sum _ _ π, ← mul_assoc π] at e
  obtain ⟨c, q⟩ := Bop.exists_eq_prod_mul T.disjoint o (v := T.listJets V p t [0, 1, 2] s) fun a => by
    obtain rfl | n := eq_or_ne a 3
    · exact ⟨_, _, off, e⟩
    obtain ⟨A, c, o, q⟩ := (k a n).exists_coefficients (R := ⋃ b : {b // b ≠ a}, (T b).source.sites)
      (Set.countable_iUnion fun b => (T b).source.countable) (Set.disjoint_iUnion_right.2 fun b => T.disjoint b.2.symm)
    refine ⟨A, c, fun y b n => (o y).mono (Set.compl_subset_compl.2 (Set.subset_iUnion_of_subset ⟨b, n⟩ le_rfl)), fun z => ?_⟩
    obtain ⟨u, e⟩ := T.exists_slice_listJets p t ((i a).2 n) v s z
    have := q u (z a)
    rw [← e] at this
    simp only [g, (i a).2 n, ite_true]
    exact this.trans (congrArg (T.listJets V p t _ s) (update_eq_self ..))
  refine ⟨π * ∑ y ∈ (T 3).source.points, (T 3).source.inv y * (g 3 y * c), (r _).2 ?_, Jets.Fun.ext fun z => ?_⟩
  · rw [← mul_assoc, own]
  have split (y) : Bop.prod .univ (fun a => g a (update z 3 y a)) = (Bop.prod .univ fun b : {b : Fin 4 // b ≠ 3} => g b (z b)) * g 3 y := by
    rw [Bop.prod_split T.disjoint (fun a => o a _) 3]
    simp only [update_self, update_of_ne (Subtype.prop (p := (· ≠ (3 : Fin 4))) _)]
    exact Bop.commute_prod fun b _ => (o 3 y).commute (o b _) (T.disjoint b.2.symm)
  have comm {x : Bop K} (k : ∀ a ≠ 3, x.On (T a).source.sitesᶜ) :=
    Bop.commute_prod (F := .univ) fun (b : {b : Fin 4 // b ≠ 3}) _ => (k b b.2).commute (o b (z b)) disjoint_compl_left
  have last := split (z 3)
  rw [update_eq_self] at last
  rw [← e, Label.Source.decode_apply, map_smul, Jets.smul_apply, T.listJets_sec p t (by decide) v, last]
  simp only [q, split, mul_assoc (Bop.prod ..), (comm (off _)).left_comm, ← Finset.mul_sum]
  rw [(comm fun a n => ((T 3).source.on_sec _).mono (T.disjoint n).subset_compl_left).left_comm]
  simp only [unop_op, Finset.mul_sum, mul_assoc]; rfl

theorem IsPassiveFactor.exists_section (h : IsPassiveFactor T Z) {V₀ V₁ V₂ p₀ p₁ p₂ t₀ t₁ t₂} (k₀ : TakesJets (T 0) V₀ p₀ t₀) (k₁ : TakesJets (T 1) V₁ p₁ t₁)
    (k₂ : TakesJets (T 2) V₂ p₂ t₂) (m : s ∈ T.passive Z) : ∃ s' ∈ T.label.sections T.cocycle ⊓ T.passive Z,
      (T.label.pointJets 0 V₀ p₀ t₀ * T.label.pointJets 1 V₁ p₁ t₁ * T.label.pointJets 2 V₂ p₂ t₂) (s - s') = 0 := by
  obtain ⟨c, l, e⟩ := h.exists_decode (V := ![V₀, V₁, V₂, ∅]) (p := ![p₀, p₁, p₂, p₀]) (t := ![t₀, t₁, t₂, 0])
    (fun | 0, _ => k₀ | 1, _ => k₁ | 2, _ => k₂ | 3, n => (n rfl).elim) m
  exact ⟨_, ⟨Submodule.smul_mem _ _ T.source.sec_mem, h.decode_mem l⟩, (map_sub ..).trans (sub_eq_zero.2 e.symm)⟩

theorem _root_.SteinbergRankThree.Lam.Framing.Onto.takesJets {F : Framing K} {V p t} (h : F.Onto V p t) : TakesJets F V p t := ⟨h.measurable, h.out⟩

variable (K) in
theorem exists_takesJets : ∃ (B : NNReal) (C : ℝ), ∀ (T : Framing K) V p t, MeasurableSet V → Sparse B (onLeaf 1 '' V) → C * t ≤ T.w → TakesJets T V p t := by
  obtain ⟨B, C, h⟩ := Framing.exists_onto K
  refine ⟨B, C, fun T V p t m s l => ⟨m, ?_⟩⟩
  have k := m.inter T.label.isOpen_window.measurableSet
  rw [Cuts.jetsOn, Cuts.only_congr m k fun _ h => by simp [h]]
  exact (h T p k Set.inter_subset_right (s.mono le_rfl (Set.image_mono Set.inter_subset_left)) l).out

end SteinbergRankThree.Rotations
