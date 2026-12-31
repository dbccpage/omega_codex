import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.TwoVariableFunctions
import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.HahnBanach

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField ordOp Ordinary ellPow)
open SteinbergRankThree.Bop
open SteinbergRankThree.Half (Cl Coef)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le sum_le)
open scoped Kronecker
variable [SteinbergRankThree.Datum] {σ : Scale} {n : ℕ} {α β : Type} [Fintype α] [Fintype β] {𝕜 : Coef} {C : ℝ} {s : Leaf.Stage} {A A' Y Y' : Set (Pt n)}

theorem exists_combination {a : α → β → Cl} {b : β → Cl} (r : ∀ x j, a x j ∈ 𝕜) (h : ∀ v, (∀ j, v j ∈ 𝕜) → (∀ x, ‖a x ⬝ᵥ v‖ ≤ 1) → ‖b ⬝ᵥ v‖ ≤ C) :
    ∃ m : α → Cl, (∀ x, ‖m x‖ ≤ C ∧ ((∀ j, b j ∈ 𝕜) → m x ∈ 𝕜)) ∧ ∀ j, b j = ∑ x, m x * a x j := by
  classical
  let A : Submodule 𝕜.field (β → Cl) := .pi univ fun _ => ⟨𝕜.field.toAddSubmonoid, fun c _ m => mul_mem (s := 𝕜) c.2 m⟩
  obtain ⟨J, -, w, H, E⟩ := exists_pivots 𝕜 (dotProductBilin Cl Cl <| a ·) .univ A fun x _ m => sum_mem fun j _ => mul_mem (r x j) (m j trivial)
  simp only [dotProductBilin_apply_apply, Finset.mem_univ, forall_const] at H E
  have p : 0 ≤ C := by simpa using h 0 (by simp)
  have Z (v) (m : v ∈ A) (z : ∀ x, a x ⬝ᵥ v = 0) : b ⬝ᵥ v = 0 := by_contra fun e => by
    obtain ⟨k, l⟩ := pow_unbounded_of_one_lt (C / ‖b ⬝ᵥ v‖) ell_gt
    exact ((div_lt_iff₀ (norm_pos_iff.2 e)).1 l).not_ge (by
      simpa [z, Local.norm_p] using h ((ℓ : Cl)⁻¹ ^ k • v) fun j => mul_mem (pow_mem (inv_mem (natCast_mem ..)) _) (m j trivial))
  refine ⟨fun x => if x ∈ J then b ⬝ᵥ w x else 0, fun x => ?_, fun j => ?_⟩
  · dsimp only; split_ifs with m; swap; · simpa
    exact ⟨h _ ((H x m).1 · trivial) (H x m).2.1, fun k => sum_mem fun j _ => mul_mem (k j) ((H x m).1 j trivial)⟩
  have m : Pi.single j 1 ∈ A := fun i _ => by rw [Pi.single_apply]; split; exacts [one_mem 𝕜, zero_mem _]
  simpa [dotProduct_sum, sub_eq_zero, mul_comm] using Z (Pi.single j 1 - ∑ x ∈ J, a x j • w x) (sub_mem m (sum_mem fun x i => A.smul_mem ⟨_, r x j⟩ (H x i).1))
    fun x => by simpa [dotProduct_sum, sub_eq_zero] using E _ m x

theorem exists_testOn {ι : σ → Type} [∀ i, Fintype (ι i)] {f : ∀ i, ι i → Pt n → Cl} (h : ∀ᶠ i in σ.𝒰, ∀ u, ∃ C, ∀ z, ‖f i u z‖₊ ≤ C) (s Y) :
    ∃ q, TestOn s Y q ∧ ∀ᶠ i in σ.𝒰, ∀ z ∈ Y, ∃ m : ι i → Cl, (∀ x, ‖m x‖ ≤ 1) ∧ ∀ u, f i u z = ∑ x, m x * q i (f i u) x := by
  let M := below s.1 Y fun _ => 1
  obtain ⟨p, H⟩ := (Filter.skolem (P := fun i (p : ι i → _) => (∀ u, p u ∈ Labelled.polar M) ∧
      ∀ g ∈ Submodule.span s.1.field (.range (f i)), (∀ u, ‖p u g‖ ≤ 1) → g ∈ M)).1 <| h.mono fun i h => by
    choose C l using h
    obtain ⟨k, b⟩ := (eventually_all.2 fun u => eventually_le_pow (C u)).exists
    exact Labelled.exists_polars (f i) (δ := ℓ ^ k) (pow_mem (natCast_mem ..) _) (by simp) fun u z _ => by
      simpa [← NNReal.coe_le_coe, Local.norm_p, inv_mul_le_one₀ (pow_pos p_pos k)] using (NNReal.coe_le_coe.2 (l u z)).trans (b u)
  obtain ⟨q, t, E⟩ := exists_test (fun _ => ⊤) (fun i g u => p i u g) (isWide_below s Y 0) <| H.mono fun i H g _ =>
    ⟨fun _ _ => funext fun _ => map_add .., fun c m => funext fun u => (p i u).map_smul ⟨c, m⟩ g,
      fun u => ⟨(H.1 u).1 g, fun m => ((H.1 u).2 g (by simpa [M] using m)).2⟩⟩
  refine ⟨q, ⟨t, E.mono fun _ E => by simpa using E.2⟩, (H.and E).mono fun i ⟨H, E⟩ z m => ?_⟩
  simp only [E.1 _ trivial]
  refine (exists_combination (a := fun x u => p i x (f i u)) (b := (f i · z)) (C := 1) (fun x _ => (H.1 x).1 _) fun v k l => ?_).imp fun _ => .imp_left (· · |>.1)
  have := H.2 (∑ u, (⟨v u, k u⟩ : s.1.field) • f i u) (sum_mem fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩))
    (fun x => by simp only [map_sum, map_smul]; exact (congrArg norm (dotProduct_comm v _)).trans_le (l x)) z m
  rw [Finset.sum_apply] at this; exact (congrArg norm (dotProduct_comm _ v)).trans_le this

variable (s Y) in
structure FormOn (q : (Pt n → Cl) → Cl) : Prop where
  add : ∀ f ∈ s.bdd n, ∀ g ∈ s.bdd n, q (f + g) = q f + q g
  smul : ∀ c ∈ s.1, ∀ f ∈ s.bdd n, q (c • f) = c * q f
  mem : ∀ f ∈ s.bdd n, q f ∈ s.1
  le (f) : (∀ z ∈ Y, ‖f z‖ ≤ 1) → ‖q f‖ ≤ 1

theorem TestOn.formOn {ι : σ → Type} {q : ∀ i, (Pt n → Cl) → ι i → Cl} (h : TestOn s Y q) : ∀ᶠ i in σ.𝒰, ∀ u, FormOn s Y (q i · u) := by
  filter_upwards [h.add, h.smul, h.mem, h.le] with i x y z w u
  exact ⟨fun f a g b => congrFun (x f a g b) _, fun c a f b => congrFun (y c a f b) _, (z · · u), (w · · u)⟩

theorem FormOn.sum {q} (h : FormOn s Y q) {f : α → Pt n → Cl} {v : α → Cl} (a : ∀ k, f k ∈ s.bdd n) (b : ∀ k, v k ∈ s.1) :
    ∑ k, v k • f k ∈ s.bdd n ∧ q (∑ k, v k • f k) = ∑ k, v k * q (f k) := by
  have m (k) : v k • f k ∈ s.bdd n := (s.bdd n).smul_mem (a k) ⟨_, b k⟩
  exact ⟨sum_mem fun k _ => m k, by
    simpa [h.smul, a, b, -map_sum] using map_sum (AddMonoidHom.mk' (fun f : s.bdd n => q f) fun f g => h.add f f.2 g g.2) (⟨_, m ·⟩) .univ⟩

theorem FormOn.norm_le {q f} (h : FormOn s Y q) (m : f ∈ s.bdd n) (p : 0 < C) (l : ∀ z ∈ Y, ‖f z‖ ≤ C) : ‖q f‖ ≤ ℓ * C := by
  obtain ⟨k, a, b⟩ := exists_mem_Ioc_zpow p ell_gt
  have this (x : Cl) : ‖(ℓ : Cl) ^ (k + 1) * x‖ ≤ 1 ↔ ‖x‖ ≤ (ℓ : ℝ) ^ (k + 1) := by rw [norm_mul, norm_zpow, Local.norm_p, inv_zpow, inv_mul_le_one₀ (zpow_pos p_pos _)]
  have e := h.le ((ℓ : Cl) ^ (k + 1) • f) fun z m => (this _).2 ((l z m).trans b)
  rw [h.smul _ (zpow_mem (natCast_mem ..) _) f m, this, zpow_add_one₀ p_pos.ne', mul_comm] at e
  grw [e, a]

variable (s A Y) in
def StableAt : Prop := ∃ C > 0, ∀ q, FormOn s Y q → ∀ (ν : Type) [Fintype ν] (g : ν → Pt n → Cl) (v : ν → Cl), (∀ k, g k ∈ s.bdd n ∧ s.Analytic A (g k)) →
  ∀ t, Val Y t (∑ k, v k • g k) → ‖∑ k, v k * q (g k)‖ ≤ C * (ℓ : ℝ) ^ (-t)

theorem StableAt.two (h : StableAt s A Y') : ∃ C, ∀ {q q'}, FormOn s Y q → FormOn s Y' q' → ∀ {α : Type} [Fintype α] {f g : α → Pt n → Cl} {v : α → Cl} {t : ℝ},
    (∀ k, f k ∈ s.bdd n) → (∀ k, g k ∈ s.bdd n ∧ s.Analytic A (g k)) → (∀ k, v k ∈ s.1) → (∀ z ∈ Y, Val Y' t fun w => ∑ k, v k * f k z * g k w) →
    ‖∑ k, q (f k) * q' (g k) * v k‖ ≤ C * (ℓ : ℝ) ^ (-t) := by
  obtain ⟨C, p, h⟩ := h
  refine ⟨ℓ * C, fun {q q'} Q Q' α _ f g v t a b c l => ?_⟩
  obtain ⟨m, e⟩ := Q.sum a fun k => mul_mem (Q'.mem _ (b k).1) (c k)
  simp only [mul_rotate (q _), ← e]; rw [mul_assoc]
  exact Q.norm_le m (mul_pos p (p_rpow_pos _)) fun z i => by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_rotate (q' _)] using h q' Q' α g (fun k => v k * f k z) b t (by simpa [Val] using l z i)

private theorem bilinear_le {γ : Type} [Fintype γ] {c : β → Cl} {d : γ → Cl} {a : β → α → Cl} {b : γ → α → Cl} {v : α → Cl} (p : 0 ≤ C) (h : ∀ x, ‖c x‖ ≤ 1)
    (k : ∀ y, ‖d y‖ ≤ 1) (l : ∀ x y, ‖∑ j, a x j * b y j * v j‖ ≤ C) : ‖∑ j, v j * (∑ x, c x * a x j) * ∑ y, d y * b y j‖ ≤ C := by
  refine le_of_eq_of_le (congrArg _ ?_) (sum_le (s := .univ) p fun (y : γ × β) _ =>
    (norm_mul_le_of_le (norm_mul_le_of_le (h y.2) (k y.1)) (l y.2 y.1)).trans_eq (by simp))
  simp only [Finset.mul_sum, Finset.sum_mul]; symm; rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]; congr! 3; ring

variable (A Y) in
structure Stable : Prop where
  subset : Y ⊆ A
  fixed : Fixed Y
  out : ∃ᶠ s in atTop, StableAt s A Y

variable (A A') in
def IsSum (F : Pt n → Pt n → Cl) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (f g : ν → Pt n → Cl), (∀ k, Analytic A (f k) ∧ Analytic A' (g k)) ∧ ∀ z w, F z w = ∑ k, f k z * g k w

theorem norm_ellPow_mem (t : ℝ) (i : σ) : ‖ellPow t i‖ ∈ Icc ((ℓ : ℝ) ^ (-(t * σ.N i))) ((ℓ : ℝ) ^ (-(t * σ.N i)) * ℓ) := by
  simp only [ellPow, norm_zpow, Local.norm_p, ← Real.rpow_intCast, ← Real.rpow_neg_eq_inv_rpow, mem_Icc, ← Real.rpow_add_one p_pos.ne', p_rpow_le]
  exact ⟨neg_le_neg (Int.floor_le _), by linarith [Int.lt_floor_add_one (t * σ.N i)]⟩

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem deep_combination {ι : σ → Type} [∀ i, Fintype (ι i)] (R : Chart ι) {a : β → α → ∀ i, Matrix (ι i) (ι i) Cl} {b : α → ∀ i, Matrix (ι i) (ι i) Cl}
    {x : α → Bop K} {t : β → ℝ} {θ : ℝ} (o : ∀ j k, Ordinary (a j k)) (d : ∀ j, Deep (t j) (∑ k, ordOp K R (a j k) * x k))
    (h : ∀ᶠ i in σ.𝒰, (∀ k u v, b k i u v ∈ 𝕜 ∧ ∀ j, a j k i u v ∈ 𝕜) ∧ ∀ v : α × ι i → Cl, (∀ p, v p ∈ 𝕜) →
      (∀ j u, ‖∑ p, a j p.1 i u p.2 * v p‖ ≤ (ℓ : ℝ) ^ (-(t j * σ.N i))) → ∀ u, ‖∑ p, b p.1 i u p.2 * v p‖ ≤ C * (ℓ : ℝ) ^ (-(θ * σ.N i))) :
    Deep θ (∑ k, ordOp K R (b k) * x k) := by
  let c (j) (i : σ) : Cl := (ℓ : Cl)⁻¹ * (ellPow (t j) i)⁻¹
  have oc (j) : SteinbergRankThree.OrdScalar (c j) := by fun_prop
  obtain ⟨m, H⟩ := (Filter.skolem (P := fun i (m : ι i → β × ι i → Cl) => ∀ u, (∀ y, m u y ∈ 𝕜 ∧ ‖m u y‖ ≤ C * ((ℓ : ℝ) ^ (-θ)) ^ σ.N i) ∧
      ∀ k v, b k i u v = ∑ y, m u y * (c y.1 i * a y.1 k i y.2 v))).1 <| h.mono fun i ⟨r, h⟩ => by
    choose m l e using fun u => exists_combination (a := fun (y : β × ι i) (p : α × ι i) => c y.1 i * a y.1 p.1 i y.2 p.2) (b := fun p => b p.1 i u p.2)
      (fun _ _ => mul_mem (mul_mem (inv_mem (natCast_mem ..)) (inv_mem (SteinbergRankThree.ellPow_mem _ _ 𝕜))) ((r ..).2 _)) fun v k l => h v k (fun j w => by
        have := l (j, w)
        simp only [dotProduct, mul_assoc (c ..), ← Finset.mul_sum, norm_mul] at this
        rw [show ‖c j i‖ = ℓ / ‖ellPow (t j) i‖ by simp [c, Local.norm_p, div_eq_mul_inv], div_mul_eq_mul_div,
          div_le_one (norm_pos_iff.2 (SteinbergRankThree.ellPow_ne_zero _ _)), mul_comm] at this
        exact le_of_mul_le_mul_right (this.trans (norm_ellPow_mem ..).2) p_pos) u
    exact ⟨m, fun u => ⟨fun y => ⟨(l u y).2 fun _ => (r ..).1, by rw [← Real.rpow_mul_natCast p_pos.le, neg_mul]; exact (l u y).1⟩, fun k v => e u (k, v)⟩⟩
  let M (j i) : Matrix (ι i) (ι i) Cl := .of fun u v => m i u (j, v)
  have O (j) : Ordinary (M j) := .of_le (r := 2 * (ℓ : ℝ) ^ (-θ)) 𝕜 <| by
    filter_upwards [H, ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp σ.tendsto_N).eventually_ge_atTop C] with i H l u v
    exact ((H u).1 _).imp_right (·.trans (by grw [l, mul_pow]; rfl))
  have E (k) : ordOp K R (b k) = ∑ j, ordOp K R (M j) * (SteinbergRankThree.scalarOp K (c j) * ordOp K R (a j k)) := by
    rw [SteinbergRankThree.ordOp_congr R (b := fun i => ∑ j, M j i * (c j i • a j k i)) (H.mono fun i H => by
      ext u v; simp only [(H u).2, Fintype.sum_prod_type, Matrix.sum_apply]; rfl), SteinbergRankThree.ordOp_sum R]
    exact Fintype.sum_congr _ _ fun j => by rw [SteinbergRankThree.ordOp_mul R (O j), SteinbergRankThree.ordOp_smul R (oc j) (o j k)]
  simp only [E, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]; simp only [← Finset.mul_sum]
  refine .sum fun j _ => Deep.mul (s := θ) (SteinbergRankThree.norm_ordOp_le_of_mul R (p_rpow_pos _).le C (H.mono fun _ H u _ => ((H u).1 _).2)) (Deep.mul (s := -t j) ?_ (d j) le_rfl)
  rw [Deep, SteinbergRankThree.scalarOp_mul, SteinbergRankThree.scalarOp_const, ← Algebra.smul_def]; exact (Bop.norm_smul_le ..).trans (by simp)

theorem deep_integral {ι : σ → Type} [∀ i, Fintype (ι i)] (R : Chart ι) {a : β → α → ∀ i, Matrix (ι i) (ι i) Cl} {b : α → ∀ i, Matrix (ι i) (ι i) Cl}
    {x : α → Bop K} {t : β → ℝ} {θ : ℝ} (int : ∀ k, Deep 0 (x k)) (o : ∀ j k, Ordinary (a j k)) (d : ∀ j, Deep (t j) (∑ k, ordOp K R (a j k) * x k))
    (h : ∀ᶠ i in σ.𝒰, (∀ k u v, b k i u v ∈ 𝕜 ∧ ∀ j, a j k i u v ∈ 𝕜) ∧ ∀ v : α × ι i → Cl, (∀ p, v p ∈ 𝕜 ∧ ‖v p‖ ≤ 1) →
      (∀ j u, ‖∑ p, a j p.1 i u p.2 * v p‖ ≤ (ℓ : ℝ) ^ (-(t j * σ.N i))) → ∀ u, ‖∑ p, b p.1 i u p.2 * v p‖ ≤ C * (ℓ : ℝ) ^ (-(θ * σ.N i))) :
    Deep θ (∑ k, ordOp K R (b k) * x k) := by
  classical
  refine deep_combination (𝕜 := 𝕜) (C := C) (a := Sum.elim a fun j k _ => if k = j then 1 else 0) (t := Sum.elim t 0) R
    (Sum.forall.2 ⟨o, fun j k => by dsimp; split <;> fun_prop⟩) (Sum.forall.2 ⟨d, fun j => .sum fun k _ => Deep.mul (s := 0) (θ := 0) ?_ (int k)⟩)
    (h.mono fun i ⟨r, h⟩ => ⟨fun k u v => ⟨(r k u v).1, Sum.forall.2 ⟨(r k u v).2, fun j => ?_⟩⟩,
      fun v m l => h v (fun p => ⟨m p, ?_⟩) fun j => l (.inl j)⟩)
  · exact deep_zero_iff.2 (SteinbergRankThree.norm_ordOp_le_one (C := 1) _ (.of_forall fun i u v => by by_cases a : k = j <;> by_cases b : u = v <;> simp [a, b]))
  · by_cases a : k = j <;> by_cases b : u = v <;> simp [a, b]
  · simpa [Fintype.sum_prod_type_right, Matrix.ite_apply, Matrix.one_apply] using l (.inr p.1) p.2

theorem row_bdd {ι : σ → Type} {f : ∀ i, ι i → Pt n → Cl} (r : IsRow s f) : ∀ᶠ i in σ.𝒰, ∀ u, f i u ∈ s.bdd n :=
  r.bdd.elim fun _ k => (r.mem.and k).mono fun _ m u => ⟨m.1 u, _, m.2 u⟩

variable {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [MeasureSpace G] {L L' : Setting K n Γ G} {T T' : Set Site} {Z Z' : Set G} {φ : L.Fun}

theorem deep_rows {Y Y' : β → _} {t : β → ℝ} {U U'} {θ : ℝ} (d : Disjoint L.chart.sites L'.chart.sites) {f : α → ∀ i, L.Idx i → _} {g : α → ∀ i, L'.Idx i → _}
    {x : α → Bop K} (int : ∀ k, Deep 0 (x k)) (a : ∀ k, IsRow s (f k)) (b : ∀ k, IsRow s (g k))
    (h : ∀ᶠ i in σ.𝒰, ∀ v : α × L.Idx i × L'.Idx i → Cl, (∀ y, v y ∈ s.1 ∧ ‖v y‖ ≤ 1) →
      (∀ j, ∀ z ∈ (Y j : Set (Pt n)), Val (Y' j) (t j * σ.N i) fun w : Pt n => ∑ y, v y * f y.1 i y.2.1 z * g y.1 i y.2.2 w) →
      ∀ q q', FormOn s U q → FormOn s U' q' → ‖∑ y, q (f y.1 i y.2.1) * q' (g y.1 i y.2.2) * v y‖ ≤ C * (ℓ : ℝ) ^ (-(θ * σ.N i))) :
    let D (Y Y' t) := ∀ q q', TestOn s Y q → TestOn s Y' q' → Deep t
      (∑ k, (ordOp K L.chart fun i => .of fun u v => q i (f k i v) u) * (ordOp K L'.chart fun i => .of fun u v => q' i (g k i v) u) * x k)
    (∀ j, D (Y j) (Y' j) (t j)) → D U U' θ := by
  intro D H q q' Q Q'
  obtain ⟨F, G⟩ := And.intro (eventually_all.2 fun k => row_bdd (a k)) (eventually_all.2 fun k => row_bdd (b k))
  choose p P N using fun j => exists_testOn (f := fun i (u : α × _) => f u.1 i u.2) (F.mono fun _ m u => (m u.1 u.2).2) s (Y j)
  choose p' P' N' using fun j => exists_testOn (f := fun i (u : α × _) => g u.1 i u.2) (G.mono fun _ m u => (m u.1 u.2).2) s (Y' j)
  have X (j k) : TestOn s (Y j) fun i f u => p j i f (k, u) := ⟨isTest_comp (P j).1 _, (P j).le.mono fun _ h f l _ => h f l _⟩
  have X' (j k) : TestOn s (Y' j) fun i f u => p' j i f (k, u) := ⟨isTest_comp (P' j).1 _, (P' j).le.mono fun _ h f l _ => h f l _⟩
  simp only [← fun k => SteinbergRankThree.ordOp_kronecker (K := K) _ _ d (ordinary_test Q.1 (a k)) (ordinary_test Q'.1 (b k))]
  refine deep_integral (𝕜 := s.1) (C := C) (t := fun j : β × α × α => t j.1) _ int
    (fun j k => (ordinary_test (X j.1 j.2.1).1 (a k)).kronecker (ordinary_test (X' j.1 j.2.2).1 (b k))) (fun j => ?_) ?_
  · exact (H j.1 _ _ (X _ j.2.1) (X' _ j.2.2)).of_eq (Fintype.sum_congr _ _ fun k => by
      rw [SteinbergRankThree.ordOp_kronecker _ _ d (ordinary_test (X j.1 j.2.1).1 (a k)) (ordinary_test (X' j.1 j.2.2).1 (b k))])
  filter_upwards [F, G, eventually_all.2 N, eventually_all.2 N', eventually_all.2 fun j => (P j).mem, eventually_all.2 fun j => (P' j).mem, Q.formOn, Q'.formOn, h]
    with i F G N N' P P' r r' h
  simp only [Matrix.kroneckerMap_apply, Matrix.of_apply]
  refine ⟨fun k u v => ⟨mul_mem ((r u.1).mem _ (F k v.1)) ((r' u.2).mem _ (G k v.2)), fun j => mul_mem (P _ _ (F k v.1) _) (P' _ _ (G k v.2) _)⟩,
    fun v k l u => h v k (fun j z m w o => ?_) (q i · u.1) (q' i · u.2) (r u.1) (r' u.2)⟩
  obtain ⟨⟨c, c₁, e⟩, c', c₂, e'⟩ := And.intro (N j z m) (N' j w o)
  simp only [Prod.forall] at e e'; simp only [e, e']
  exact bilinear_le (p_rpow_pos _).le c₁ c₂ fun x y => l (j, x.1, y.1) (x.2, y.2)

end SteinbergForms.Filling.Cells
