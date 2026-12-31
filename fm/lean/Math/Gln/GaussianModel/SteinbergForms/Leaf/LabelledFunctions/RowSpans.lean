import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.Functions

noncomputable section
namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms Filter MeasureTheory MulOpposite Labelled
open SteinbergRankThree (Bop AdicField ordOp Ordinary OrdScalar scalarOp)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open scoped NNReal Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] (L : Setting K n Γ G)

def ofRow (s : Stage) (f : ∀ i, L.Idx i → Pt n → Cl) : L.Fun := op (L.cut s.2 .univ) • L.raw 1 f

def span (s : Stage) (Λ : σ → Set (Pt n → Cl)) : AddSubgroup L.Fun :=
  .closure {φ | ∃ f, ∃ x : Bop K, IsRow s f ∧ (∀ᶠ i in σ.𝒰, ∀ u, f i u ∈ Λ i) ∧ ‖x‖ ≤ 1 ∧ φ = op x • L.ofRow s f}

variable {L} {φ ψ : L.Fun} {Z : Set G} {s t : Stage} {A B A' : σ → Set (Pt n → Cl)} {f g : ∀ i, L.Idx i → Pt n → Cl} {c x y : Bop K} {F : σ → Pt n → Cl}

theorem ofRow_add (h : IsRow s f) (k : IsRow s g) : L.ofRow s (f + g) = L.ofRow s f + L.ofRow s g := by simp [ofRow, labelledRow_add h k]
theorem ofRow_sub (h : IsRow s f) (k : IsRow s g) : L.ofRow s (f - g) = L.ofRow s f - L.ofRow s g := by simp [eq_sub_iff_add_eq, ← ofRow_add (h.sub k) k]
@[simp] theorem ofRow_zero : L.ofRow s 0 = 0 := by simp [ofRow]
theorem ofRow_congr (e : ∀ᶠ i in σ.𝒰, f i = g i) : L.ofRow s f = L.ofRow s g := by rw [ofRow, ofRow, auxiliaryMap_congr e]

theorem ofRow_sum {α : Type*} (T : Finset α) {f : α → L.Row} (h : ∀ j, IsRow s (f j)) : L.ofRow s (∑ j ∈ T, f j) = ∑ j ∈ T, L.ofRow s (f j) := by
  simp only [ofRow, ofRow_sum₂ T h, Finset.smul_sum]

theorem ofRow_mul (h : IsRow s f) {a : ∀ i, Matrix (L.Idx i) (L.Idx i) Cl} (o : Ordinary a) :
    L.ofRow s (fun i v => ∑ u, a i u v • f i u) = op (ordOp K L.chart a) • L.ofRow s f := by
  simp only [ofRow, raw_sum_smul h o, smul_smul, ← op_mul, (commute_cut _).eq]

theorem ofRow_smul (h : IsRow s f) {c : σ → Cl} (o : OrdScalar c) : L.ofRow s (fun i u => c i • f i u) = op (scalarOp K c) • L.ofRow s f := by
  simp only [ofRow, ofRow_smul₂ h o, smul_smul, ← op_mul, (SteinbergRankThree.commute_scalarOp ..).eq]

theorem ofRow_eq (e : s.2 = t.2) : L.ofRow s = L.ofRow t := by unfold ofRow; rw [e]

theorem only_ofRow (m : MeasurableSet Z) : L.only Z (L.ofRow s f) = op (L.cut s.2 Z) • L.ofRow s f := by
  simp only [ofRow, map_smul, restrict_labelledRow_eq_smul m, smul_smul, ← op_mul, ← cut_inter .univ m]; simp [part_cut m]

theorem cut_ofRow : op (L.cut s.2 .univ) • L.ofRow s f = L.ofRow s f := by simp [← only_ofRow]

theorem left_ofRow (a : c.On L.sitesᶜ) : L.left c (L.ofRow s f) = op c • L.ofRow s f := by
  simp only [ofRow, map_smul, left_labelledRow_eq_smul a, smul_smul, ← op_mul, (commute_label a on_cut).eq]

theorem mul_ofRow (h : IsRow t fun i (_ : Unit) => F i) (k : IsRow s f) : L.mul F (L.ofRow s f) = L.ofRow s fun i u => F i * f i u := by
  simp [ofRow, mul_labelledRow h k, Pi.mul_def]

theorem smul_ofRow_mem (h : IsRow s f) (k : ∀ᶠ i in σ.𝒰, ∀ u, f i u ∈ A i) (l : ‖x‖ ≤ 1) : op x • L.ofRow s f ∈ L.span s A := AddSubgroup.subset_closure ⟨f, x, h, k, l, rfl⟩

theorem ofRow_mem (h : IsRow s f) (k : ∀ᶠ i in σ.𝒰, ∀ u, f i u ∈ A i) : L.ofRow s f ∈ L.span s A := by simpa using smul_ofRow_mem h k (x := 1)

@[elab_as_elim] theorem span_induction {P : L.Fun → Prop} (h : φ ∈ L.span s A) (zero : P 0) (add : ∀ φ ψ, P φ → P ψ → P (φ + ψ))
    (row : ∀ f (x : Bop K), IsRow s f → (∀ᶠ i in σ.𝒰, ∀ u, f i u ∈ A i) → ‖x‖ ≤ 1 → P (op x • L.ofRow s f)) : P φ := by
  refine AddSubgroup.closure_induction'' (p := fun φ _ => P φ) ?_ ?_ zero (fun _ _ _ _ => add _ _) h <;> rintro _ ⟨f, x, a, b, c, rfl⟩
  exacts [row f x a b c, by simpa [c] using row f (-x) a b]

theorem smul_mem (h : φ ∈ L.span s A) (k : ‖x‖ ≤ 1) : op x • φ ∈ L.span s A :=
  span_induction h (by simp) (fun _ _ => by simpa using add_mem) fun _ y a b l => by
    rw [smul_smul]; exact smul_ofRow_mem (x := y * x) a b (by simpa using norm_mul_le_of_le l k)

theorem map_mem (T : L.End) (h : φ ∈ L.span s A) (k : ∀ f, IsRow s f → (∀ᶠ i in σ.𝒰, ∀ u, f i u ∈ A i) → T (L.ofRow s f) ∈ L.span t B) : T φ ∈ L.span t B :=
  span_induction h (by simp) (fun _ _ => by simpa using add_mem) fun f y a b l => by simpa using smul_mem (k f a b) l

theorem span_le (k : ∀ f, IsRow s f → (∀ᶠ i in σ.𝒰, ∀ u, f i u ∈ A i) → L.ofRow s f ∈ L.span t B) : L.span s A ≤ L.span t B := fun _ h => map_mem 1 h k

theorem only_mem (h : φ ∈ L.span s A) (m : MeasurableSet Z) : L.only Z φ ∈ L.span s A :=
  map_mem _ h fun _ a b => only_ofRow (L := L) m ▸ smul_mem (ofRow_mem a b) norm_cut

theorem left_mem (h : φ ∈ L.span s A) (o : c.On L.sitesᶜ) (k : ‖c‖ ≤ 1) : L.left c φ ∈ L.span s A := map_mem _ h fun _ a b => left_ofRow o ▸ smul_mem (ofRow_mem a b) k

theorem mul_mem_span (h : φ ∈ L.span s A) (r : IsRow s fun i (_ : Unit) => F i) : L.mul F φ ∈ L.span s fun i => (F i * ·) '' A i :=
  map_mem _ h fun _ a b => mul_ofRow r a ▸ ofRow_mem ((r.comp fun _ _ => ()).mul a) (b.mono fun _ h u => ⟨_, h u, rfl⟩)

theorem mem_span_iff : φ ∈ L.span s A ↔ ∃ (J : Type) (_ : Fintype J) (f : J → _) (x : J → Bop K),
    (∀ j, IsRow s (f j) ∧ (∀ᶠ i in σ.𝒰, ∀ u, f j i u ∈ A i) ∧ ‖x j‖ ≤ 1) ∧ φ = ∑ j, op (x j) • L.ofRow s (f j) := by
  refine ⟨fun h => ?_, ?_⟩
  · refine span_induction h ⟨Empty, inferInstance, by simp⟩ ?_ fun f x a b c => ⟨Unit, inferInstance, fun _ => f, fun _ => x, fun _ => ⟨a, b, c⟩, by simp⟩
    rintro _ _ ⟨J, _, f, x, h, rfl⟩ ⟨J', _, g, y, k, rfl⟩; exact ⟨J ⊕ J', inferInstance, Sum.elim f g, Sum.elim x y, Sum.rec h k, by simp⟩
  · rintro ⟨J, _, f, x, h, rfl⟩; exact sum_mem fun j _ => smul_ofRow_mem (h j).1 (h j).2.1 (h j).2.2

theorem span_mono (h : ∀ C : ℝ≥0, ∀ᶠ i in σ.𝒰, ∀ f ∈ A i, f ∈ s.fns n → (∀ z, ‖f z‖₊ ≤ C ^ σ.N i) → f ∈ B i) : L.span s A ≤ L.span s B :=
  span_le fun f a b => ofRow_mem a <| a.capped.elim fun C k => by filter_upwards [h C, k, b] with i h k b u using h _ (b u) (k u).1 (k u).2

theorem mem_span_mono (h : φ ∈ L.span s A) (l : ∀ᶠ i in σ.𝒰, ∀ f ∈ A i, f ∈ B i) : φ ∈ L.span s B := span_mono (fun _ => l.mono fun _ l f m _ _ => l f m) h

theorem span_le_sup (h : ∀ C : ℝ≥0, ∃ D : ℝ≥0, ∀ᶠ i in σ.𝒰, ∀ f ∈ A i, f ∈ s.fns n → (∀ z, ‖f z‖₊ ≤ C ^ σ.N i) →
    ∃ g ∈ B i, g ∈ s.fns n ∧ (∀ z, ‖g z‖₊ ≤ D ^ σ.N i) ∧ f - g ∈ A' i) : L.span s A ≤ L.span s B ⊔ L.span s A' := (AddSubgroup.closure_le _).2 <| by
  rintro _ ⟨f, x, a, b, l, rfl⟩
  obtain ⟨C, k⟩ := a.capped
  obtain ⟨D, h⟩ := h C
  obtain ⟨g, h⟩ := Filter.skolem.1 ((h.and (b.and k)).mono fun i h => Classical.skolem.1 fun u => h.1 _ (h.2.1 u) (h.2.2 u).1 (h.2.2 u).2)
  have r : IsRow s g := .of_capped D (h.mono fun _ h u => ⟨(h u).2.1, (h u).2.2.1⟩)
  simpa [ofRow_sub a r, smul_sub] using
    AddSubgroup.add_mem_sup (smul_ofRow_mem r (h.mono fun _ h u => (h u).1) l) (smul_ofRow_mem (A := A') (a.sub r) (h.mono fun _ h u => (h u).2.2.2) l)

theorem smul_mem_smul {r : ℝ≥0} {c : σ → Cl} (h : φ ∈ L.span s A) (g : Gauge r c) (l : ‖x‖ ≤ r) : op x • φ ∈ L.span s fun i => c i • A i :=
  span_induction h (by simp) (fun _ _ => by simpa using add_mem) fun f y a b k => by
    convert smul_ofRow_mem (L := L) (A := fun i => c i • A i) (a.smul (g.mem · _) (.of_forall g.le)) (b.mono fun _ h u => Set.smul_mem_smul_set (h u))
      ((norm_mul_le_of_le (g.norm_inv_le K) (norm_mul_le_of_le k l)).trans (by simpa using inv_mul_le_one)) using 1
    simp only [ofRow_smul a g.ord, smul_smul, ← op_mul, ← mul_assoc, SteinbergRankThree.scalarOp_mul_inv (.of_forall g.ne) g.ord g.ord_inv, one_mul]

theorem turn_eq {a} (h : L.proj a = 1) : L.turn a f = fun i u => Shtuka.mono (L.expo a) * f i u := by ext; simp [turn, h]

theorem raw_mem_span (l : L.level ≤ s.2) (a) (h : IsRow t f) (r : IsRow s (L.turn a f))
    (k : ∀ᶠ i in σ.𝒰, ∀ u, ∀ c ∈ box n s.2, Shtuka.mono c * L.turn a f i u ∈ A i) : L.raw (L.proj a) f ∈ L.span s A := by
  have d := sup_eq_left.2 l ▸ L.isDomain_dom s.2
  obtain ⟨T, m, e⟩ := d.exists_sum a
  rw [← Module.End.one_apply (R := (Bop K)ᵐᵒᵖ) (L.raw _ f), ← only_window, restrict_labelledRow_eq_smul L.measurable_window, ← e, Finset.op_sum, Finset.sum_smul]
  refine sum_mem fun u i => ?_
  obtain ⟨o, m⟩ := m u i
  convert smul_ofRow_mem (L := L) (s := s) (A := A) (f := L.turn (u * a) f) _ _ (L.label.norm_move (u * a)) using 1
  · have := L.label.move_cut (u * a) (d.measurable.const_smul (u * a)⁻¹)
    rw [smul_inv_smul] at this
    rw [ofRow, smul_smul, ← op_mul, cut_univ, ← this, op_mul, mul_smul (op _), move_smul_labelledRow_turn h, smul_smul, ← op_mul,
      label_mul_of_subset (L.measurable_domain.const_smul _) (d.measurable.const_smul _) (Set.smul_set_mono d.subset)]
    simp [o]
  all_goals rw [turn_mul, turn_eq o]
  exacts [(IsRow.monomial m).mul r, k.mono fun _ h v => h v _ m]

theorem span_le_span (l : s ≤ t) (h : ∀ᶠ i in σ.𝒰, ∀ f ∈ A i, ∀ c, (∀ j k, ‖c j k‖ ≤ ℓ ^ t.2) → Shtuka.mono c * f ∈ B i) : L.span s A ≤ L.span t B :=
  span_le fun f a b => by
    have h := (h.and b).mono fun _ h u => h.1 _ (h.2 u)
    obtain k | k := le_total L.level t.2
    · have := raw_mem_span (A := B) k 1 a
      rw [turn_one, map_one] at this; exact smul_mem (this (a.mono l) h) norm_cut
    · rw [ofRow, cut, dom_congr (k := t.2) (by simp [k, l.2.trans k])]
      exact ofRow_mem (a.mono l) (h.mono fun _ h u => by simpa [Pi.mul_def] using h u 0)

theorem span_descend (l : L.level ≤ s.2) (k : s ≤ t) (D : Descent n s t)
    (h : ∀ C, ∀ᶠ i in σ.𝒰, ∀ f ∈ A i, ∀ a, (∀ z, ‖D.proj a f z‖₊ ≤ C ^ σ.N i) → ∀ c ∈ box n s.2, Shtuka.mono c * D.proj a f ∈ B i) : L.span t A ≤ L.span s B :=
  span_le fun f r b => by
    refine smul_mem ?_ norm_cut
    have p (a) : IsRow s fun i u => D.proj a (f i u) := r.capped.elim fun C r => .of_capped _ <| (r.and (eventually_mul_pow σ D.C C)).mono
      fun _ h u => ⟨D.proj_mem a (h.1 u).1, fun _ => (D.proj_le a fun _ y _ => (h.1 u).2 y).trans h.2⟩
    choose c m e o d using D.basis_eq
    have q (a) : IsRow t fun i u => Shtuka.mono (e a) * D.proj a (f i u) := (IsRow.monomial (o a)).mul ((p a).mono k)
    rw [auxiliaryMap_congr (g := ∑ a, fun i u => c a • (Shtuka.mono (e a) * D.proj a (f i u)))
      (r.1.mono fun _ h => funext fun u => (D.sum_eq (h u)).symm.trans (by simp [d, mul_comm])),
      ofRow_sum₂ _ fun a => (q a).smul (r := 2) (fun _ => m a) (by simpa using eventually_mul_pow σ ‖c a‖₊ 1)]
    refine sum_mem fun a _ => ofRow_smul₂ (q a) (.const _) ▸ smul_mem ?_ (by simpa [SteinbergRankThree.scalarOp_const, Algebra.smul_def] using Bop.norm_smul_le (c a) (1 : Bop K))
    obtain ⟨u, o, m⟩ := L.exists_exponent_sub_mem (isOpen_box (k := s.2)) (-e a)
    have x (c d) (f : Pt n → Cl) : Shtuka.mono c * (Shtuka.mono d * f) = Shtuka.mono (c + d) * f := by ext; simp [Shtuka.mono_add, mul_assoc]
    rw [sub_neg_eq_add] at m; rw [← o]
    refine raw_mem_span l u (q a) ?_ ?_ <;> simp only [turn_eq o, x]
    · exact (IsRow.monomial m).mul (p a)
    · exact (p a).bdd.elim fun C k => by filter_upwards [h C, k, b] with i h k b u c j using h _ (b u) a (k u) _ (add_mem j m)

theorem mem_span_univ (φ : L.Fun) (l : L.level ≤ s.2) : φ ∈ L.span s fun _ => .univ := by
  refine φ.induction (fun γ _ f h => ?_) (fun _ _ => add_mem) fun x φ h => ?_
  · obtain ⟨a, rfl⟩ := L.surjective γ
    obtain ⟨t, r⟩ := exists_turn h a
    exact span_descend (t := s ⊔ t) (A := fun _ => .univ) l le_sup_left (exists_descent n le_sup_left).some (by simp)
      (raw_mem_span (l.trans le_sup_left) a h (r.mono le_sup_right) (by simp))
  · obtain ⟨c, g⟩ := exists_gauge σ (r := ‖x‖₊ + 1) (by positivity)
    exact span_mono (by simp) (smul_mem_smul h g (by simp))

theorem eventually_act_mem (h : φ ∈ L.span s A) (γ) : ∀ᶠ t : Stage in atTop, ∀ B : σ → Set (Pt n → Cl),
    (∀ i, ∀ f ∈ A i, ∀ c ∈ box n t.2, (Shtuka.mono c * fun z => f ((L.toSL γ)⁻¹ • z)) ∈ B i) → L.act γ φ ∈ L.span t B := by
  obtain ⟨s', -, m⟩ := exists_comp_translate_mem_functions s (L.toSL γ)⁻¹.1 1
  obtain ⟨a, rfl⟩ := L.surjective γ
  obtain ⟨k, o⟩ := (eventually_box (L.expo a)).exists
  simp only [Shtuka.translate_one] at m
  filter_upwards [L.eventually_level, eventually_ge_atTop s', eventually_ge_atTop ((⊥, k) : Stage)] with t l p q B e
  have o := box_mono q.2 o
  refine map_mem _ h fun f r b => ?_
  rw [ofRow, map_smul, act_ofRow₂, mul_one]
  refine smul_mem (only_mem (raw_mem_span l a r ((IsRow.monomial o).mul (g := fun i u z => f i u ((L.toSL (L.proj a))⁻¹ • z))
    (.mono ⟨r.1.mono fun _ h u => m _ (h u), r.2.imp fun _ h => h.mono fun _ h _ _ => h _ _⟩ p))
    (b.mono fun i b u c j => ?_)) (L.measurable_smul L.measurable_window _)) norm_cut
  convert e i _ (b u) _ (add_mem j o) using 1; ext; simp [turn, Shtuka.mono_add, mul_assoc]

end SteinbergForms.Leaf.Setting
