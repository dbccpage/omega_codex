import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Transfer

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField ordOp)
open SteinbergRankThree.Bop
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le sum_le add_le)
variable [SteinbergRankThree.Datum] {σ : Scale} {n : ℕ} {α : Type} [Fintype α] {s : Leaf.Stage} {A A' Y Y' U U' : Set (Pt n)} {a a' e t θ : ℝ}

variable (s A a e) in
def Almost (f : Pt n → Cl) : Prop := Val A a f ∧ ∃ g, s.Analytic A g ∧ Val A (a + e) (f - g)

variable (A A' t) in
def NearSum (F : Pt n → Pt n → Cl) : Prop := ∃ H, IsSum A A' H ∧ ∀ z ∈ A, Val A' t (F z - H z)

private theorem mul_le {x y v : Cl} (h : ‖x‖ ≤ (ℓ : ℝ) ^ (-a)) (k : ‖y‖ ≤ (ℓ : ℝ) ^ (-a')) (o : ‖v‖ ≤ 1) (l : t ≤ a + a' := by linarith) :
    ‖x * y * v‖ ≤ (ℓ : ℝ) ^ (-t) := by grw [norm_mul, norm_mul, h, k, o, mul_one, ← Real.rpow_add p_pos, p_rpow_le]; linarith

theorem nearSum_of_almost {f g : α → Pt n → Cl} {v : α → Cl} (h : ∀ k, Almost s A a e (f k)) (h' : ∀ k, Almost s A' a' e (g k)) (o : ∀ k, ‖v k‖ ≤ 1)
    (p : 0 ≤ e) (l : t ≤ a + a' + e) : NearSum A A' t fun z w => ∑ k, v k * f k z * g k w := by
  choose b F an d using h
  choose b' G an' d' using h'
  refine ⟨_, ⟨α, ‹_›, fun k => v k • F k, G, fun k => ⟨(analytic A).smul_mem ⟨s, an k⟩ _, s, an' k⟩, fun _ _ => rfl⟩, fun z i w j => ?_⟩
  rw [Pi.sub_apply, ← Finset.sum_sub_distrib]; refine sum_le (p_rpow_pos _).le fun k _ => ?_
  convert add_le (mul_le (t := t) (b k z i) (d' k w j) (o k)) (mul_le (d k z i) ((b' k).sub (d' k).mono w j) (o k)) using 2; simp; ring

theorem StableAt.almost (h : StableAt s A' U') (x : s.Fixes (· ∈ A')) (u : U ⊆ A) (u' : U' ⊆ A') : ∃ C, ∀ {q q'}, FormOn s U q → FormOn s U' q' →
    ∀ {α : Type} [Fintype α] {f g : α → Pt n → Cl} {v : α → Cl} {a a' e t : ℝ}, (∀ k, f k ∈ s.bdd n ∧ Val A a (f k)) → (∀ k, g k ∈ s.bdd n ∧ Almost s A' a' e (g k)) →
      (∀ k, v k ∈ s.1 ∧ ‖v k‖ ≤ 1) → t ≤ a + a' + e → (∀ z ∈ U, Val U' t fun w => ∑ k, v k * f k z * g k w) →
      ‖∑ k, q (f k) * q' (g k) * v k‖ ≤ C * (ℓ : ℝ) ^ (-t) := by
  obtain ⟨C, h⟩ := h.two (Y := U)
  refine ⟨max C ((ℓ : ℝ) ^ (2 : ℝ)), fun {q q'} Q Q' α _ f g v a a' e t F G o l b => ?_⟩
  choose m _ H an d using G
  have m' (k) : A'.indicator (H k) ∈ s.bdd n := ⟨(an k).indicator_mem x, (an k).exists_le.imp fun _ l z => by by_cases m : z ∈ A' <;> simp [m, l]⟩
  replace d (k) : Val A' (a' + e) (g k - A'.indicator (H k)) := fun z m => by simpa [m] using d k z m
  replace h := h Q Q' (t := t) (F · |>.1) (fun k => ⟨m' k, (an k).congr eqOn_indicator.symm⟩) (o · |>.1) fun z i w j => by
    convert Local.sub_le (b z i w j) (sum_le (s := .univ) (p_rpow_pos _).le fun k _ => mul_le ((F k).2 z (u i)) (d k w (u' j)) (o k).2) using 2
    rw [← Finset.sum_sub_distrib]; exact Fintype.sum_congr _ _ fun _ => by simp; ring
  have E (c : ℝ) : ℓ * (ℓ : ℝ) ^ (-c) = (ℓ : ℝ) ^ (-(c - 1)) := by rw [mul_comm, ← Real.rpow_add_one p_pos.ne']; ring_nf
  have := sum_le (s := .univ) (p_rpow_pos _).le fun k _ => mul_le (t := t - 2) ((Q.norm_le (F k).1 (p_rpow_pos _) fun z i => (F k).2 z (u i)).trans_eq (E _))
    ((Q'.norm_le (sub_mem (m k) (m' k)) (p_rpow_pos _) fun z i => d k z (u' i)).trans_eq (E _)) (o k).2
  rw [neg_sub, sub_eq_add_neg 2, Real.rpow_add p_pos] at this
  rw [max_mul_of_nonneg _ _ (p_rpow_pos _).le]; convert add_le (le_max_of_le_right this) (le_max_of_le_left h) using 2
  simp only [← Finset.sum_add_distrib, ← add_mul, ← mul_add, ← fun k => Q'.add _ (sub_mem (m k) (m' k)) _ (m' k), sub_add_cancel]

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [MeasureSpace G]
  {L L' : Setting K n Γ G} {T T' : Set Site} {Z Z' W : Set G} {φ : L.Fun}

theorem mem_span_almost {A : α → _} {a e ε : α → ℝ} (l : L.level ≤ s.2) (x : ∀ k, s.Fixes (· ∈ (A k : Set (Pt n)))) (p : ∀ k, 0 < ε k)
    (b : ∀ k, Low φ univ (A k) (a k)) (h : ∀ k, φ.Near (A k) fun _ => pw (a k + e k)) :
    φ ∈ L.span s fun i => {f | ∀ k, Almost s (A k) ((a k - ε k) * σ.N i) (e k * σ.N i) f} := by
  classical
  let B (k t) (i : σ) := below s.1 (A k) fun _ => pw (t - ε k) ^ σ.N i
  let O (k) : Submodule s.1.int (Pt n → Cl) := ⟨(ofStage s (A k)).toAddSubmonoid, fun c _ m => (Stage.Analytic.const c.2.1).mul m⟩
  have this (F : Finset α) : φ ∈ L.span s fun i => (F.inf fun k => (O k ⊔ B k (a k + e k) i) ⊓ B k (a k) i : Submodule ..) := by
    induction F using Finset.induction with | empty => exact mem_span_univ φ l | insert k F _ I
    obtain ⟨χ, c, (d : Low ..)⟩ := h k
    simp only [Finset.inf_insert, inf_comm _ (F.inf _), ← inf_assoc]
    refine (b k).mem_inf (x k) l (sub_lt_self _ (p k)) (mem_span_inf I (sub_add_cancel φ χ ▸ add_mem ?_ ?_)
      ⟨_, negPower_pos _, .of_forall fun _ _ _ h => Submodule.mem_sup_right fun z _ => h z⟩)
    exacts [span_mono (fun _ => .of_forall fun _ _ m _ _ => Submodule.mem_sup_right m.2) (d.mem_inf (Λ := ⊤) (x k) l (sub_lt_self _ (p k)) (mem_span_univ _ l)),
      span_mono (fun _ => .of_forall fun _ _ m _ _ => Submodule.mem_sup_left m) (c.mem_span (x k))]
  refine span_mono (fun _ => .of_forall fun i f m _ _ k => ?_) (this .univ)
  obtain ⟨m, o⟩ := Submodule.mem_finsetInf.1 m k (by simp)
  obtain ⟨g, u, f, v, rfl⟩ := Submodule.mem_sup.1 m
  exact ⟨val_iff.2 o, g, u, (add_sub_cancel_left g f).symm ▸ (val_iff.2 v).mono⟩

theorem exists_rows {Λ} (m : φ ∈ L.span s Λ) (o : φ.On Tᶜ) (c : T.Countable) (d : Disjoint T L.sites) (Z) :
    ∃ (J : Type) (_ : Fintype J) (f : J → ∀ i, L.Idx i → _) (x : J → Bop K), (∀ j, IsRow s (f j) ∧ (∀ᶠ i in σ.𝒰, ∀ u, f j i u ∈ Λ i) ∧ Deep 0 (x j) ∧ (x j).On Tᶜ) ∧
      ∀ q, IsTest s q → (L.cut s.2 Z • L.read s q) φ = ∑ j, (ordOp K L.chart fun i => .of fun u v => q i (f j i v) u) * x j := by
  obtain ⟨J, i, f, x, h, rfl⟩ := o.exists_sum c d m
  have w {Z} : (L.cut s.2 Z).On Tᶜ := on_cut.mono (subset_union_left.trans d.subset_compl_left)
  have z {Z y} (h : Deep 0 y) : Deep 0 (L.cut s.2 Z * y) := (deep_zero_iff.2 norm_cut).mul h
  refine ⟨J, i, f, fun j => L.cut s.2 Z * (L.cut s.2 univ * x j), fun j => ⟨(h j).1, (h j).2.1, z (z (deep_zero_iff.2 (h j).2.2.1)), w.mul (w.mul (h j).2.2.2)⟩, fun q t => ?_⟩
  simp only [map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul, op_smul_eq_mul, read_ofRow t (h _).1, (commute_cut _).left_comm, mul_assoc]

namespace Pair
variable (Φ : Pair L L' T T')

variable (A A' t) in
structure NearOn : Prop where
  left : Fixed A
  right : Fixed A'
  out : ∃ a a' e, 0 ≤ e ∧ t < a + a' + e ∧ Φ.Obeys A A' a a' ∧ (∀ k, (Φ.fst k).Near A fun _ => pw (a + e)) ∧ ∀ k, (Φ.snd k).Near A' fun _ => pw (a' + e)

def shadow (Z Z' : Set G) : Filter (ℝ × (Pt n → Pt n → Cl)) :=
  (⨅ j : {j : Set _ × Set _ × ℝ // Fixed j.1 ∧ Fixed j.2.1 ∧ Φ.HasValuationOnProduct Z j.1 Z' j.2.1 j.2.2}, 𝓟 {p | ∀ z ∈ j.1.1, Val j.1.2.1 (j.1.2.2 * p.1) (p.2 z)}) ⊓
    (⨅ j : {j : Set _ × Set _ × ℝ // Φ.NearOn j.1 j.2.1 j.2.2}, 𝓟 {p | NearSum j.1.1 j.1.2.1 (j.1.2.2 * p.1) p.2}) ⊓ 𝓟 {p | 0 < p.1}

theorem eventually_pos : ∀ᶠ p in Φ.shadow Z Z', 0 < p.1 := mem_inf_of_right (mem_principal_self _)

variable {Φ}

theorem HasValuationOnProduct.eventually (h : Φ.HasValuationOnProduct Z Y Z' Y' t) (a : Fixed Y) (b : Fixed Y') : ∀ᶠ p in Φ.shadow Z Z', ∀ z ∈ Y, Val Y' (t * p.1) (p.2 z) :=
  mem_inf_of_left (mem_inf_of_left (mem_iInf_of_mem ⟨(Y, Y', t), a, b, h⟩ (mem_principal_self _)))

theorem NearOn.eventually (h : Φ.NearOn A A' t) : ∀ᶠ p in Φ.shadow Z Z', NearSum A A' (t * p.1) p.2 :=
  mem_inf_of_left (mem_inf_of_right (mem_iInf_of_mem ⟨(A, A', t), h⟩ (mem_principal_self _)))

theorem NearOn.swap (h : Φ.NearOn A A' t) : Φ.swap.NearOn A' A t :=
  let ⟨a, a', e, p, l, o, x, y⟩ := h.out; ⟨h.right, h.left, a', a, e, p, by linarith, ⟨o.snd, o.fst, o.coef⟩, y, x⟩

theorem shadow_mono (l : W ⊆ Z) : Φ.shadow W Z' ≤ Φ.shadow Z Z' := inf_le_inf_right _ <| inf_le_inf_right _ <|
  iInf_mono' fun j => ⟨⟨j.1, j.2.1, j.2.2.1, j.2.2.2.mono l .rfl .rfl .rfl le_rfl⟩, le_rfl⟩

theorem tendsto_swap : Tendsto (Prod.map id flip) (Φ.swap.shadow Z' Z) (Φ.shadow Z Z') := by
  rw [shadow.eq_1 Φ]; simp only [tendsto_inf, tendsto_iInf, tendsto_principal]
  exact ⟨⟨fun j => (j.2.2.2.swap.eventually j.2.2.1 j.2.1).mono fun _ h z a w b => h w b z a, fun j => j.2.swap.eventually.mono fun _ ⟨H, ⟨ν, i, f, g, a, e⟩, h⟩ =>
    ⟨flip H, ⟨ν, i, g, f, (a · |>.symm), by simp [flip, e, mul_comm]⟩, fun z a w b => h w b z a⟩⟩, eventually_pos _⟩

theorem transfer (h : ∀ᶠ p in Φ.shadow Z Z', ∀ z ∈ U, Val U' (θ * p.1) (p.2 z)) (near : Φ.NearOn A A' θ) (m : MeasurableSet Z) (m' : MeasurableSet Z')
    (u : Fixed U) (sub : U ⊆ A) (u' : Stable A' U') : Φ.HasValuationOnProduct Z U Z' U' θ := by
  obtain ⟨⟨I, N⟩, ⟨fI, fN⟩, h⟩ := (((hasBasis_iInf_principal_finite _).inf (hasBasis_iInf_principal_finite _)).inf_principal _).eventually_iff.1 h
  obtain ⟨_, _⟩ := (fI.fintype, (fN.insert ⟨(A, A', θ), near⟩).fintype)
  choose a a' e p l o y y' using fun j : ↥(insert ⟨(A, A', θ), near⟩ N) => j.1.2.out
  obtain ⟨s, st, fn, fx, v, v', w, w'⟩ := (u'.out.and_eventually <| (eventually_all.2 fun j : ↥(insert ⟨(A, A', θ), near⟩ N) => j.1.2.left.and j.1.2.right).and <|
    (eventually_all.2 fun j : I => j.1.2.1.and j.1.2.2.1).and <| L.eventually_level.and <| L'.eventually_level.and <| u.and u'.fixed).exists
  choose J _ f x r rd using fun k => exists_rows (mem_span_almost v (fn · |>.1) (fun j => half_pos (sub_pos.2 (l j))) (o · |>.fst k) (y · k))
    ((Φ.on_fst k).mono (Φ.disjoint.subset_compl_right.trans subset_union_left)) Φ.right.2 (Φ.disjoint.symm.mono_right Φ.left.1) Z
  choose J' _ g x' r' rd' using fun k => exists_rows (mem_span_almost v' (fn · |>.2) (fun j => half_pos (sub_pos.2 (l j))) (o · |>.snd k) (y' · k))
    ((Φ.on_snd k).mono (by simp)) countable_empty (by simp) Z'
  have sub' : ↑L'.chart.sites ⊆ T' := subset_union_right.trans Φ.right.1
  have key {q q'} (c : IsTest s q) (c' : IsTest s q') : (L.cut s.2 Z • L.read s q) (Φ.slice (L'.cut s.2 Z' • L'.read s q')) =
      ∑ k : Σ k, J k × J' k, (ordOp K L.chart fun i => .of fun u v => q i (f _ k.2.1 i v) u) *
        (ordOp K L'.chart fun i => .of fun u v => q' i (g _ k.2.2 i v) u) * (x _ k.2.1 * (x' _ k.2.2 * Φ.coef k.1)) := by
    simp only [map_slice, Fintype.sum_sigma, Fintype.sum_prod_type_right, rd _ _ c, rd' _ _ c', Finset.sum_mul, Finset.mul_sum, mul_assoc,
      fun k j a => ((r k j).2.2.2.commute_ordOp L'.chart (disjoint_compl_left.mono_right sub') a).left_comm]
  let j₀ : ↥(insert ⟨(A, A', θ), near⟩ N) := ⟨_, mem_insert ..⟩
  obtain ⟨C, st⟩ := st.almost (fn j₀).2 sub u'.subset
  have := deep_rows (C := C) (U := U) (U' := U') (θ := θ) (Finset.disjoint_coe.1 (Φ.disjoint.mono (subset_union_right.trans Φ.left.1) sub'))
    (fun k : Σ k, J k × J' k => (r _ k.2.1).2.2.1.mul ((r' _ k.2.2).2.2.1.mul (θ := 0) ((o j₀).coef k.1))) (fun k => (r _ k.2.1).1) (fun k => (r' _ k.2.2).1) ?_
    fun (j : I) q q' c c' => (j.1.2.2.2 (isTest_cut_smul_read c.1 (fx j).1 v m Φ.left.1 c.le) (isTest_cut_smul_read c'.1 (fx j).2 v' m' Φ.right.1 c'.le)).of_eq (key c.1 c'.1)
  · refine (Φ.swap.vanishes_of_low_slice fun q c => low_of_test v' m' fun q' c' => ?_).swap
    rw [Φ.slice_swap (c.on <| Φ.on_fst ·) ((isTest_cut_smul_read c'.1 w' v' m' Φ.right.1 c'.le).on <| Φ.on_snd ·)]
    exact c.deep (low_of_test v m fun q c => (this q q' c c').of_eq (key c.1 c'.1).symm)
  filter_upwards [eventually_all.2 fun k => eventually_all.2 fun j => (row_bdd (r k j).1).and (r k j).2.1,
    eventually_all.2 fun k => eventually_all.2 fun j => (row_bdd (r' k j).1).and (r' k j).2.1] with i F G v int b q q' c c'
  have pos : (0 : ℝ) < σ.N i := mod_cast (σ.base_pos i).trans_le (σ.base_le i)
  exact st c c' (fun _ => ⟨(F ..).1 _, ((F ..).2 _ j₀).1⟩) (fun _ => ⟨(G ..).1 _, (G ..).2 _ j₀⟩) int (le_of_eq (by dsimp only [j₀]; ring)) <|
    h (x := (σ.N i, _)) ⟨⟨mem_iInter₂.2 fun j m => b ⟨j, m⟩, mem_iInter₂.2 fun j m => nearSum_of_almost (fun _ => (F ..).2 _ ⟨j, .inr m⟩)
      (fun _ => (G ..).2 _ ⟨j, .inr m⟩) (int · |>.2) (mul_nonneg (p _) pos.le) (le_of_eq (by ring))⟩, pos⟩

end Pair
end SteinbergForms.Filling.Cells
