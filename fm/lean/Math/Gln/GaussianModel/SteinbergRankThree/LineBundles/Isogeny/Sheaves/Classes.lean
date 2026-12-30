import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.DegreeUnderMaps
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.IntegerLineCone
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Parallelogram
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.ConvexCone
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub Filter Topology Matrix
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ν' ι κ α : Type} [Fintype ν] [Fintype ν'] [Fintype ι] [Fintype κ] [Fintype α] {τ : Bool → ℍ}
  {V : ι → Twist τ ν} {V' : κ → Twist τ ν} {U S : Subsheaf K ν ι} {U' : Subsheaf K ν κ} {A : Point ν → Matrix κ ι ℂ} {Z : Cls ν}

private theorem add_deg (M M' Z : Cls ν) : (M + M').deg Z = M.deg Z + M'.deg Z := (against Z).map_add M M'

private theorem zero_deg (Z : Cls ν) : Cls.deg 0 Z = 0 := (against Z).map_zero

private theorem smul_deg (t : ℝ) (M Z : Cls ν) : (t • M).deg Z = t * M.deg Z := (against Z).map_smul t M

private theorem sum_deg {β : Type} (p : Finset β) (M : β → Cls ν) (Z : Cls ν) : (∑ i ∈ p, M i).deg Z = ∑ i ∈ p, (M i).deg Z := map_sum (against Z) M p

private theorem symm_smul (r : ℝ) (T : Twist τ ν) (f) : ((r • T.cls) f).IsSymm := ((T.isSymm f).map ((↑) : ℤ → ℝ)).smul r

theorem Twist.cls_on_line (T : Twist τ ν) (f) (s : ν → ℤ) : T.cls.deg (.line f fun i => s i) = T.deg f s := by
  simp only [deg_line_eq, Twist.cls, Twist.deg, dotProduct, mulVec, Finset.mul_sum, map_apply]; push_cast; congr! 2; ring

theorem isSymm_cls (f) : (cls V U f).IsSymm := by
  have n (s δ) (h : DegreeGe V U f s δ) : DegreeGe V U f (-s) δ := h.mono fun x h n c => (h n (-c)).trans <| by
    have t := IsLocal.pullFun (K := K) (ι := ι) fun y : ℂ => -y
    rw [← isSpace_sections.dim_map_eq t fun φ _ e => funext fun y => by simpa [pullFun] using congrFun e (-y)]
    refine (isSpace_sections.map t).dim_mono isSpace_sections ?_
    rintro _ ⟨φ, m, rfl⟩; simpa using scale_mem_sections m (k := -1) (by simp)
  have e (s t) : degree V U f (s - t) = degree V U f (t - s) := congrArg sSup (Set.ext fun δ => ⟨fun h => neg_sub s t ▸ n _ δ h, fun h => neg_sub t s ▸ n _ δ h⟩)
  ext i j; simp only [transpose_apply, cls]; rw [add_comm, e]

theorem Algebraic.degree_eq (h : Algebraic V U) (f s) : degree V U f s = (cls V U).deg (.line f fun i => s i) := by
  classical rw [deg_line_eq]; exact eq_sum_of_parallelogram (h.parallelogram f) s

@[simp] theorem algebraic_top : Algebraic V (⊤ : Subsheaf K ν ι) := fun _ _ => ⟨_, degreeGe_top⟩

theorem degreeGe_bot {f s δ} : DegreeGe V (⊥ : Subsheaf K ν ι) f s δ ↔ δ ≤ 0 :=
  (eventually_congr ((generic_ray (at_bot (K := K) (ι := ι))).mono fun x h => by
    simp [sections, lineSections.congr (h f s), lineSections.bot])).trans (eventually_const (f := generic (Point ν)))

@[simp] theorem algebraic_bot : Algebraic V (⊥ : Subsheaf K ν ι) := fun _ _ => ⟨_, degreeGe_bot.2 le_rfl⟩

@[simp] theorem cls_bot : cls V (⊥ : Subsheaf K ν ι) = 0 := by ext; simp [cls, degree, degreeGe_bot]

theorem algebraic_const (T : Twist τ ν) (X : K.Sub ι) : Algebraic (fun _ => T) (const K _ X) := fun _ _ => ⟨_, degreeGe_const T X⟩

theorem cls_const (T : Twist τ ν) (X : K.Sub ι) : cls (fun _ => T) (const K _ X) = rk X • T.cls :=
  ext_lines isSymm_cls (symm_smul _ T) fun f s => by
    rw [← (algebraic_const T X).degree_eq, smul_deg, T.cls_on_line]
    exact le_antisymm (by simpa using ((algebraic_const T X).degreeGe f s).le_of_const) (degreeGe_const T X).le_degree

omit [Fintype ι] [Fintype κ] in
theorem isMap_constant {A : Matrix κ ι ℂ} (h : ∀ k i, A k i ≠ 0 → V' k = V i) : IsMap V V' fun _ => A := fun k i => by
  by_cases e : A k i = 0
  exacts [by simpa [e] using .zero, by simpa [h k i e] using .const _]

namespace Algebraic

theorem map (h : Algebraic V U) (k : Algebraic V' U') (a : IsMap V V' A) : Algebraic V (U ⊓ preimage A U') ∧ Algebraic V' (image A U ⊔ U') :=
  ⟨fun f s => ⟨_, ((h.degreeGe f s).map (k.degreeGe f s) a).1 (exists_dim_le ..).choose_spec⟩,
    fun f s => ⟨_, ((h.degreeGe f s).map (k.degreeGe f s) a).2 (exists_dim_le ..).choose_spec⟩⟩

theorem super_map (h : Algebraic V U) (k : Algebraic V' U') (a : IsMap V V' A) (z : Z.Nonneg) :
    (cls V U).deg Z + (cls V' U').deg Z ≤ (cls V (U ⊓ preimage A U')).deg Z + (cls V' (image A U ⊔ U')).deg Z := by
  simp only [← add_deg]; refine deg_le_of_lines z fun f s => le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨u, v⟩ := h.map k a
  simp only [add_deg, ← h.degree_eq, ← k.degree_eq, ← u.degree_eq, ← v.degree_eq]
  linarith [(((h.degreeGe f s).map (k.degreeGe f s) a).1 (v.large f s p)).le_degree]

private theorem lattice (h : Algebraic V U) (k : Algebraic V S) : (Algebraic V (U ⊓ S) ∧ Algebraic V (U ⊔ S)) ∧
    ∀ Z : Cls ν, Z.Nonneg → (cls V U).deg Z + (cls V S).deg Z ≤ (cls V (U ⊓ S)).deg Z + (cls V (U ⊔ S)).deg Z := by
  classical
  have a : IsMap V V fun _ => 1 := isMap_constant (by simp [one_apply])
  simpa only [image_const, preimage_const, mapC_one, comapC_one] using And.intro (h.map k a) fun Z => h.super_map (Z := Z) k a

protected theorem inf (h : Algebraic V U) (k : Algebraic V S) : Algebraic V (U ⊓ S) := (h.lattice k).1.1

protected theorem sup (h : Algebraic V U) (k : Algebraic V S) : Algebraic V (U ⊔ S) := (h.lattice k).1.2

theorem super (h : Algebraic V U) (k : Algebraic V S) (z : Z.Nonneg) :
    (cls V U).deg Z + (cls V S).deg Z ≤ (cls V (U ⊓ S)).deg Z + (cls V (U ⊔ S)).deg Z := (h.lattice k).2 Z z

protected theorem image (h : Algebraic V U) (a : IsMap V V' A) : Algebraic V' (image A U) := by simpa using (h.map algebraic_bot a).2

protected theorem preimage (h : Algebraic V' U') (a : IsMap V V' A) : Algebraic V (preimage A U') := by simpa using (algebraic_top.map h a).1

theorem cls_image (h : Algebraic V U) (a : IsMap V V' A) (i : ∀ x, (A x).mulVec.Injective) : cls V' (image A U) = cls V U :=
  ext_lines isSymm_cls isSymm_cls fun f s => le_antisymm
    (by rw [← h.degree_eq, ← (h.image a).degree_eq]; exact (((h.image a).degreeGe f s).of_image a i).le_degree) <| by
    have : preimage A (⊥ : Subsheaf K ν κ) = ⊥ := ext_at <| by
      filter_upwards [at_preimage (⊥ : Subsheaf K ν κ) a.entire, at_bot (K := K) (ι := ι), at_bot (K := K) (ι := κ)] with x a b c
      rw [a, b, c]; ext v; simpa using map_eq_zero_iff _ (matAct_injective (K := K) (i x))
    simpa [this, zero_deg] using h.super_map algebraic_bot a (Cls.nonneg_line f _)

theorem twist (h : Algebraic V U) (T : Twist τ ν) : Algebraic (V · + T) U := fun f s => ⟨_, (degreeGe_twist T).2 (h.degreeGe f s)⟩

theorem cls_twist (h : Algebraic V U) (T : Twist τ ν) : cls (V · + T) U = cls V U + rk U • T.cls :=
  ext_lines isSymm_cls (fun f => (isSymm_cls f).add (symm_smul _ T f)) fun f s => by
    rw [add_deg, smul_deg, T.cls_on_line, ← h.degree_eq, ← (h.twist T).degree_eq]
    exact (sub_le_iff_le_add.1 ((degreeGe_twist T).1 (by simpa using (h.twist T).degreeGe f s)).le_degree).antisymm
      ((degreeGe_twist T).2 (h.degreeGe f s)).le_degree

theorem degreeGe_pull (h : Algebraic V U) (φ : Affine ν' ν) (d o f s) :
    DegreeGe (fun i => (V i).comp φ) (pull φ d o U) f s (degree V U f (φ.R f *ᵥ s)) := by
  filter_upwards [sections_pull (V := V) (U := U) φ d o, (tendsto_generic d o).eventually (h.degreeGe f (φ.R f *ᵥ s))] with x e h
  simpa [e] using h

protected theorem pull (h : Algebraic V U) (φ : Affine ν' ν) (d s) : Algebraic (fun i => (V i).comp φ) (pull φ d s U) :=
  fun _ _ => ⟨_, h.degreeGe_pull φ ..⟩

theorem cls_pull (h : Algebraic V U) (φ : Affine ν' ν) (d s) :
    cls (fun i => (V i).comp φ) (pull φ d s U) = fun f => ((φ.R f).map ((↑) : ℤ → ℝ))ᵀ * cls V U f * (φ.R f).map ((↑) : ℤ → ℝ) := by
  refine ext_lines isSymm_cls (fun f => by simp [Matrix.IsSymm, (isSymm_cls f).eq, Matrix.mul_assoc]) fun f t => ?_
  have m {μ : Type} [Fintype μ] (M : Cls μ) (v) : M.deg (.line f v) = v ⬝ᵥ M f *ᵥ v := by
    simp only [deg_line_eq, dotProduct, mulVec, Finset.mul_sum]; congr! 2; ring
  have r (M : Cls ν) : Cls.deg (fun f => ((φ.R f).map ((↑) : ℤ → ℝ))ᵀ * M f * (φ.R f).map ((↑) : ℤ → ℝ)) (.line f fun i => t i) =
      M.deg (.line f fun i => ((φ.R f *ᵥ t) i : ℤ)) := by
    rw [m, m, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; simp [mulVec, dotProduct]
  rw [r, ← (h.pull φ d s).degree_eq, ← h.degree_eq]
  refine (le_of_forall_pos_le_add fun ε p => ?_).antisymm (h.degreeGe_pull φ d s f t).le_degree
  obtain ⟨x, e, a, b⟩ := ((sections_pull (V := V) (U := U) φ d s).and (((tendsto_generic d s).eventually (h.large f (φ.R f *ᵥ t) p)).and
    ((h.pull φ d s).degreeGe f t))).exists
  obtain ⟨n, a⟩ := a.exists
  have := b n 0; rw [e] at this; simpa using this.trans a

theorem extend {e : κ → ι} (h : Algebraic (V ∘ e) U') (i : e.Injective) (m : ∀ v, v ∈ U ↔ v ∘ e ∈ U' ∧ ∀ j ∉ Set.range e, v j = 0) :
    Algebraic V U ∧ cls V U = cls (V ∘ e) U' := by
  classical
  let B : Matrix ι κ ℂ := .of fun j k => if e k = j then 1 else 0
  have a : IsMap (V ∘ e) V fun _ => B := isMap_constant (by simp +contextual [B])
  obtain rfl : image (fun _ => B) U' = U := by
    ext v; rw [image_const, mem_mapC, m]
    refine ⟨?_, fun k => ⟨_, k.1, funext fun j => ?_⟩⟩
    · rintro ⟨w, k, rfl⟩; simpa +contextual [Function.comp_def, B, i.eq_iff]
    · by_cases n : j ∈ Set.range e
      · obtain ⟨j, rfl⟩ := n; simp [B, i.eq_iff]
      · simp [B, k.2 j n, not_exists.1 n]
  exact ⟨h.image a, h.cls_image a fun _ v w k => funext fun j => by simpa [mulVec, dotProduct, B, i.eq_iff] using congrFun k (e j)⟩

theorem project (h : Algebraic V U) (e : κ → ι) : Algebraic V (U ⊓ ker (.pull e)) ∧ Algebraic (V ∘ e) (U.map (.pull e)) ∧
    ∀ Z : Cls ν, Z.Nonneg → (cls V U).deg Z ≤ (cls V (U ⊓ ker (.pull e))).deg Z + (cls (V ∘ e) (U.map (.pull e))).deg Z := by
  classical
  let B : Matrix κ ι ℂ := .of fun k j => if e k = j then 1 else 0
  have a : IsMap V (V ∘ e) fun _ => B := isMap_constant (by simp +contextual [B])
  have b (v : ι → (Fn K (Point ν)).M) : matAct B v = v ∘ e := by ext; simp [B]
  rw [show ker (.pull e) = preimage (fun _ => B) (⊥ : Subsheaf K ν κ) by ext; simp [preimage_const, b, Function.comp_def],
    show U.map (.pull e) = image (fun _ => B) U by ext; simp [image_const, b, Function.comp_def]]
  exact ⟨(h.map algebraic_bot a).1, h.image a, fun Z z => by simpa [zero_deg] using h.super_map algebraic_bot a z⟩

private theorem rename (h : Algebraic V U) (e : ι ≃ κ) : Algebraic (V ∘ e.symm) (U.reindex e) ∧ cls (V ∘ e.symm) (U.reindex e) = cls V U := by
  have := extend (V := V ∘ e.symm) (U := U.reindex e) (U' := U) (e := e)
  simp only [Function.comp_assoc, e.symm_comp_self, Function.comp_id] at this; exact this h e.injective (by simp [Function.comp_def])

protected theorem reindex (h : Algebraic V U) (e : ι ≃ κ) : Algebraic (V ∘ e.symm) (U.reindex e) := (h.rename e).1

theorem cls_reindex (h : Algebraic V U) (e : ι ≃ κ) : cls (V ∘ e.symm) (U.reindex e) = cls V U := (h.rename e).2

private theorem sum {V : α → ι → Twist τ ν} {U : α → Subsheaf K ν ι} (h : ∀ a, Algebraic (V a) (U a)) :
    Algebraic V.uncurry (pi U) ∧ cls V.uncurry (pi U) = ∑ a, cls (V a) (U a) := by
  classical
  let W (p : Finset α) := pi fun a => if a ∈ p then U a else ⊥
  have m (p v) : v ∈ W p ↔ ∀ a, (a ∈ p → (fun i => v (a, i)) ∈ U a) ∧ (a ∉ p → ∀ i, v (a, i) = 0) :=
    Lin.Sub.mem_pi.trans (forall_congr' fun a => by split <;> simp [*, funext_iff])
  suffices ∀ p, Algebraic V.uncurry (W p) ∧ cls V.uncurry (W p) = ∑ a ∈ p, cls (V a) (U a) by simpa [W] using this .univ
  intro p; induction p using Finset.induction with
  | empty => simp [W]
  | insert a p n i =>
    obtain ⟨u, e⟩ := extend (V := V.uncurry) (U := W {a}) (U' := U a) (e := (a, ·)) (h a) (Prod.mk_right_injective a) fun v => by
      simp [m, forall_and, Function.comp_def]; grind
    have s : W p ⊔ W {a} = W (insert a p) := by
      simp only [W, ← pi_sup]; exact congrArg Lin.Sub.pi (funext fun b => by by_cases c : b = a <;> simp [c, n])
    have t : W p ⊓ W {a} = ⊥ := by ext v; simp only [mem_inf, m]; refine ⟨fun k => ?_, fun k => ?_⟩ <;> simp_all [funext_iff, ← Pi.zero_def]; grind
    have k := s ▸ i.1.sup u
    have x : W (insert a p) ⊓ ker (.pull (a, ·)) = W p := by
      ext v; simp only [Lin.Sub.mem_inf, m, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.pull_app, funext_iff, Function.comp_apply, Pi.zero_apply]
      have : (∀ i, v (a, i) = 0) → (fun i => v (a, i)) ∈ U a := fun z => by simp only [z]; exact zero_mem _
      grind
    have y : (W (insert a p)).map (.pull (a, ·)) = U a := by
      ext v; simp only [Lin.Sub.mem_map, m]
      refine ⟨by rintro ⟨v, k, rfl⟩; simpa using (k a).1 (by simp), fun k => ⟨fun q => if q.1 = a then v q.2 else 0, fun b => ?_, by ext; simp⟩⟩
      by_cases c : b = a <;> simp [c, k, ← Pi.zero_def]
    refine ⟨k, ?_⟩
    rw [Finset.sum_insert n, ← i.2]
    refine ext_lines isSymm_cls (fun f => (isSymm_cls f).add (isSymm_cls f)) fun f r => ?_
    have b := i.1.super u (Cls.nonneg_line f fun i => r i); have c := (k.project (a, ·)).2.2 _ (Cls.nonneg_line f fun i => r i)
    rw [s, t, e, cls_bot, zero_deg, zero_add] at b; rw [x, y] at c; rw [add_deg, add_comm]; exact c.antisymm b

protected theorem pi {V : α → ι → Twist τ ν} {U : α → Subsheaf K ν ι} (h : ∀ a, Algebraic (V a) (U a)) : Algebraic V.uncurry (pi U) := (sum h).1

theorem cls_pi {V : α → ι → Twist τ ν} {U : α → Subsheaf K ν ι} (h : ∀ a, Algebraic (V a) (U a)) : cls V.uncurry (pi U) = ∑ a, cls (V a) (U a) := (sum h).2

theorem deg_le_sum (h : Algebraic V U) (z : Z.Nonneg) (u : ℝ) : (cls V U).deg Z ≤ u * rk U + ∑ i, max ((V i).cls.deg Z - u) 0 := by
  classical
  suffices ∀ p : Finset ι, (∀ v ∈ U, ∀ i ∉ p, v i = 0) → (cls V U).deg Z ≤ u * rk U + ∑ i ∈ p, max ((V i).cls.deg Z - u) 0 from this _ (by simp)
  intro p m; induction p using Finset.induction generalizing U with
  | empty => obtain rfl : U = ⊥ := eq_bot_iff.2 fun v k => by simpa [funext_iff] using m v k
             simp [zero_deg]
  | insert a p n i =>
    obtain ⟨x, y, l⟩ := h.project fun _ : Unit => a
    have b := i x fun v k j n => by
      rcases eq_or_ne j a with rfl | c
      exacts [by simpa [funext_iff] using (Lin.Sub.mem_inf.1 k).2, m v k.1 j (by simp [*])]
    have e := rk_exact (.pull fun _ : Unit => a) U
    generalize U.map (.pull fun _ : Unit => a) = I at *
    have c : (cls (V ∘ fun _ : Unit => a) I).deg Z ≤ (rk I • (V a).cls).deg Z := deg_le_of_lines z fun f s => by
      rw [← y.degree_eq, smul_deg, Twist.cls_on_line]; exact (y.degreeGe f s).le_of_const
    rw [smul_deg] at c; rw [Finset.sum_insert n, ← e]
    nlinarith [l Z z, rk_nonneg I, (by simpa using rk_mono (le_top (a := I)) : rk I ≤ 1), le_max_left ((V a).cls.deg Z - u) 0, le_max_right ((V a).cls.deg Z - u) 0]

theorem deg_le (h : Algebraic V U) (z : Z.Nonneg) {b : ℝ} (l : ∀ i, (V i).cls.deg Z ≤ b) : (cls V U).deg Z ≤ b * rk U := by
  simpa [l] using h.deg_le_sum z b

theorem deg_le_top (h : Algebraic V U) (z : Z.Nonneg) {a : ℝ} (l : ∀ i, a ≤ (V i).cls.deg Z) :
    (cls V U).deg Z + a * (Fintype.card ι - rk U) ≤ ∑ i, (V i).cls.deg Z := by
  have := h.deg_le_sum z a; simp [l] at this; linarith

theorem semicontinuous_line (h : Algebraic V U) (f) (s : ν → ℤ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ S in 𝓝 U, Algebraic V S → (cls V S).deg (.line f fun i => s i) ≤ (cls V U).deg (.line f fun i => s i) + ε :=
  (h.degree_near f s p).mono fun S l k => by simpa only [h.degree_eq, k.degree_eq] using l k

theorem semicontinuous (h : Algebraic V U) (z : Z.Pos) {ε : ℝ} (p : 0 < ε) : ∀ᶠ S in 𝓝 U, Algebraic V S → (cls V S).deg Z ≤ (cls V U).deg Z + ε := by
  refine pos_induction z (p := fun Z => ∀ ε > 0, ∀ᶠ S in 𝓝 U, Algebraic V S → (cls V S).deg Z ≤ (cls V U).deg Z + ε)
    (fun f s _ => h.semicontinuous_line f s) (fun Z Z' a b ε p => ?_) (fun t q Z a ε p => ?_) ε p
  · filter_upwards [a _ (half_pos p), b _ (half_pos p)] with S a b k; simp only [Cls.deg_add]; linarith [a k, b k]
  · filter_upwards [a _ (div_pos p q)] with S a k; grw [Cls.deg_smul, Cls.deg_smul, a k, mul_add, mul_div_cancel₀ _ q.ne']

theorem cls_near (h : Algebraic V U) (z : Z.Pos) {ε : ℝ} (p : 0 < ε) :
    ∃ δ > 0, ∀ S, Algebraic V S → dist S U ≤ δ → (cls V U).deg Z - δ ≤ (cls V S).deg Z → ∀ f i j, |cls V S f i j - cls V U f i j| ≤ ε := by
  classical
  have key (f) (s : ν → ℤ) : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ S, Algebraic V S → dist S U ≤ δ → (cls V U).deg Z - δ ≤ (cls V S).deg Z →
      |(cls V S).deg (.line f fun i => s i) - (cls V U).deg (.line f fun i => s i)| ≤ ε := by
    obtain ⟨t, q, y⟩ := exists_pos_sub z f fun i => s i
    obtain ⟨r, u, l⟩ := Metric.eventually_nhds_iff.1 ((h.semicontinuous y (half_pos (mul_pos q p))).and (h.semicontinuous_line f s p))
    filter_upwards [eventually_lt_nhds u, eventually_lt_nhds (half_pos (mul_pos q p))] with δ a b S k c d
    obtain ⟨v, w⟩ := l (c.trans_lt a)
    simp only [← Cls.degL_apply, map_sub, map_smul, smul_eq_mul] at v w d ⊢
    exact abs_le.2 ⟨le_of_mul_le_mul_left (by linarith [v k]) q, by linarith [w k]⟩
  obtain ⟨δ, q, l⟩ := (eventually_all.2 fun x : Bool × ν × ν =>
    (key x.1 (Pi.single x.2.1 1 + Pi.single x.2.2 1)).and (key x.1 (Pi.single x.2.1 1 - Pi.single x.2.2 1))).exists_gt
  refine ⟨δ, q, fun S a b c f i j => ?_⟩
  rw [entry_eq (isSymm_cls f), entry_eq (isSymm_cls f), abs_le]
  constructor <;> linarith [abs_le.1 ((l (f, i, j)).1 S a b c), abs_le.1 ((l (f, i, j)).2 S a b c)]

end Algebraic

private theorem part (p : Set ι) [Fintype p] : Algebraic V (summand p : Subsheaf K ν ι) ∧ cls V (summand p : Subsheaf K ν ι) = cls (V ∘ (↑)) (⊤ : Subsheaf K ν p) :=
  algebraic_top.extend Subtype.val_injective fun v => by simp [summand, funext_iff]

theorem algebraic_summand (p : Set ι) : Algebraic V (summand p : Subsheaf K ν ι) := by classical exact (part p).1

@[simp] theorem cls_top : cls V (⊤ : Subsheaf K ν ι) = ∑ i, (V i).cls := by
  refine ext_lines isSymm_cls (fun f => by simp [Matrix.IsSymm, transpose_sum, Twist.cls, (((V _).isSymm f).map _).eq]) fun f s => ?_
  obtain ⟨a, l⟩ := Finite.exists_ge fun i => (V i).cls.deg (.line f fun i => s i)
  rw [sum_deg]; refine le_antisymm (by simpa using (algebraic_top (K := K)).deg_le_top (Cls.nonneg_line f _) l) ?_
  simpa only [← algebraic_top.degree_eq, Twist.cls_on_line] using degreeGe_top.le_degree

theorem cls_summand (p : Finset ι) : cls V (summand p : Subsheaf K ν ι) = ∑ i ∈ p, (V i).cls := by
  rw [(part _).2, cls_top]; exact p.sum_coe_sort fun i => (V i).cls

variable (K V) in
theorem exists_deg_le (z : Z.Nonneg) : ∃ C, ∀ S : Subsheaf K ν ι, Algebraic V S → (cls V S).deg Z ≤ C :=
  ⟨∑ i, max ((V i).cls.deg Z) 0, fun S h => by simpa using h.deg_le_sum z 0⟩

theorem isClosed_algebraic (z : Z.Pos) (b : ℝ) : IsClosed {S : Subsheaf K ν ι | Algebraic V S ∧ b ≤ (cls V S).deg Z} := by
  refine isClosed_iff_frequently.2 fun U h => ?_
  have a : Algebraic V U := fun f s => by
    obtain ⟨t, q, y⟩ := exists_pos_sub z f fun i => s i
    obtain ⟨C, l⟩ := exists_deg_le K V y.nonneg
    refine ⟨(b - C) / t, isClosed_iff_frequently.1 (isClosed_degreeGe ..) U (h.mono fun S k => (k.1.degreeGe f s).mono fun x m n c => le_trans ?_ (m n c))⟩
    have u := l S k.1; have v := k.2
    rw [add_le_add_iff_left, k.1.degree_eq, div_le_iff₀ q]; simp only [← Cls.degL_apply, map_sub, map_smul, smul_eq_mul] at u v ⊢; linarith
  refine ⟨a, le_of_forall_pos_le_add fun ε p => ?_⟩
  obtain ⟨S, k, l⟩ := (h.and_eventually (a.semicontinuous z p)).exists
  exact k.2.trans (l k.1)
