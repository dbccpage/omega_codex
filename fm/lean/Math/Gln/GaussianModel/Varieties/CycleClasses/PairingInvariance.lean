import Gln.GaussianModel.Varieties.CycleClasses.WindowGauge
import Gln.GaussianModel.Varieties.CycleClasses.CycleClass

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

noncomputable section

namespace GaussianVarieties.Class
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory Family
open Fintype (card)
open scoped GaussianVarieties.Class.Scalars GaussianCohomology.ClassSpace GaussianCohomology.CorrespondenceSpace

variable {F R : Type} {I : Type*} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {s : Stages S I}
  {o o' b : Order I} {A M E : Family X R I} {N : I → ℝ} {y : I → ClassSpace X R} {m : ℕ}

theorem Family.Res.value {T : Type} {l : Filter T} (r : Res o (s.axes X) m A y) (n : Near o (s.axes X) A M) (Φ : T → Family X R I → I → ℝ) (ℓ : T → I → ClassSpace X R → ℝ)
    (sub : ∀ t i a b, ℓ t i (a - b) = ℓ t i a - ℓ t i b)    (small : ∀ M : Family X R I, M.Small o (s.axes X) → ∀ᶠ t in l, o' (|Φ t M ·|))
    (add : ∀ A B C : Family X R I, (∀ i, Seq (A i) (B i) (C i)) → A.Regular o (s.axes X) → ∀ᶠ t in l, o' fun i => |Φ t B i - (Φ t A i + Φ t C i)|)
    (honest : ∀ E : Family X R I, E.EventuallyRegularSections (s.axes X) → ∀ᶠ t in l, ∀ i, Φ t E i = ℓ t i (E i).cl) : ∀ᶠ t in l, o' fun i => |Φ t M i - ℓ t i (y i)| := by
  let Z : AddSubgroup (T → I → ℝ) := ⟨⟨⟨{f | ∀ᶠ t in l, o' (|f t ·|)}, fun a b => (a.and b).mono fun _ h => o'.le (o'.add h.1 h.2) fun _ => abs_add_le ..⟩,
    .of_forall fun _ => o'.le o'.zero (by simp)⟩, fun a => a.mono (by simp)⟩
  replace small (M s) : (Φ · M) ∈ Z := small M s
  replace add (A B C t r) : (Φ · B) - ((Φ · A) + (Φ · C)) ∈ Z := add A B C t r
  refine ((n.iff (P := fun M => M.Regular o (s.axes X) ∧ (Φ · M) - (fun t i => ℓ t i (y i)) ∈ Z) fun A B C t => ⟨fun a => ?_, fun c => ?_⟩).1 ⟨r.regular, ?_⟩).2
  · exact and_congr ⟨.right t a.regular, .middle t a.regular⟩ (Iff.trans (iff_of_eq (congrArg _ (by abel))) (Z.add_mem_cancel_left (Z.add_mem (add A B C t a.regular) (small A a))))
  · refine (and_congr_right fun r => ?_).trans (and_congr_left' ⟨(.middle t · c.regular), (.left t · c.regular)⟩)
    exact (Z.add_mem_cancel_left (Z.add_mem (add A B C t r) (small C c))).symm.trans (iff_of_eq (congrArg _ (by abel)))
  replace honest (E h) : (Φ · E) - (fun t i => ℓ t i (E i).cl) ∈ Z := (honest E h).mono fun _ h => o'.le o'.zero (by simp [h])
  clear n
  induction r with
  | zero h => exact honest _ h
  | @succ m y A B M u v r b e t ih =>
    convert Z.sub_mem (Z.add_mem (Z.add_mem (honest _ b) (small _ t)) (add ⟨_⟩ A ⟨_⟩ (fun i => seq_image (u i)) t.regular)) (Z.add_mem ih
      (add ⟨fun i => Rep.image (u i)⟩ B M (fun i => ⟨Rep.fromImage _, v i, Subtype.val_injective, fun m => ((e i).1 m).trans (Set.ext_iff.1 Subtype.range_val m).symm, (e i).2⟩)
        (.right (fun i => seq_image (u i)) t.regular r.regular))) using 1
    ext; simp only [Pi.add_apply, Pi.sub_apply, sub]; ring

theorem Family.Res.chi (r : Res o (s.axes X) m A y) (n : Near o (s.axes X) A M) :
    ∀ᶠ j : ℤ in atTop, o fun i => |dim (M i) (j • (s.axes X i).deg) - ClassSpace.chi (ClassSpace.twist (j • (s.axes X i).deg) (y i))| :=
  r.value n (fun j M i => dim (M i) (j • (s.axes X i).deg)) (fun j i c => ClassSpace.chi (ClassSpace.twist (j • (s.axes X i).deg) c)) (by simp only [map_sub, implies_true])
    (fun _ h => h.mono fun _ h => o.le h fun _ => (abs_of_nonneg (dim_nonneg ..)).le) (fun _ _ _ t _ => .of_forall fun _ => o.le o.zero fun i => by simp [(t i).dim])
    fun _ h => h.mono fun _ g i => ((ClassSpace.chi_twist_cl (h.isSheaf s.ample i) _).trans
      ((Rep.Fine.of_good (g i) inferInstance inferInstance).chi.trans (Rep.dimH_of_good (g i)))).symm

theorem exists_boxIso {X Y : Variety Qbar} {Λ : Type} [Ring Λ] [Algebra Qbar Λ] {P : Pairing Qbar R Λ R} {A : X.Rep R} {M : Y.Rep Λ} {G G' b b'} (h : P.Boxes A M G b)
    (h' : P.Boxes A M G' b') : ∃ u : G ⟶ G', Bijective u.hom := (h.exists_hom h' (𝟙 _) (𝟙 _)).imp fun u => h.tensor.bijective h'.tensor u.lin

theorem good_box {Y T} [e' : Embedded Y T] (P : Pairing Qbar R R R) {A : X.Rep R} {M : Variety.Rep Y R} [Spaced A] [Spaced M] {u v g h} (p : ∀ k, 0 < u k) (q : ∀ k, 0 < v k)
    (a : ∀ n : ℕ, A.Good (g + n • e.unit u)) (b : ∀ n : ℕ, M.Good (h + n • e'.unit v)) : (P.box A M).Good (g, h) :=
  have ⟨_, B⟩ := Pairing.exists_boxes_outer A M
  ((Rep.isMap _ P.both).regular (g := (g, h)) ((e.polarises p).prod (e'.polarises q)) ((generated_unit X u).prod (generated_unit Y v))
    (fun n => (Mod.isBox ..).good (a n) (b n)) fun n => (B.part (g + n • e.unit u) (h + n • e'.unit v)).projective).good

theorem Kernel.pair_eq_app_twist_dot_twist (K : Kernel X s N) {P : I → Pairing Qbar R R R} (usual : ∀ i, Usual X (P i)) (h : E.EventuallyRegularSections (s.axes X)) (k : M.EventuallyRegularSections (s.axes X)) :
    ∀ᶠ t : ℤ × ℤ in atTop ×ˢ atTop, ∀ i, pair (P i) (K.cx i) (E.twist (s.axes X) t.1 i) (M.twist (s.axes X) t.2 i) =
      CorrespondenceSpace.app (ClassSpace.ord R (K.sheaf i)) (ClassSpace.twist (t.1 • (s.axes X i).deg) (E i).cl) ⬝ ClassSpace.twist (t.2 • (s.axes X i).deg) (M i).cl := by
  have good {M : Family X R I} (h : M.EventuallyRegularSections (s.axes X)) := (eventually_all_finset (.Iic (2 + (X.prod X).width))).2 fun p _ =>
    (eventually_forall_ge_atTop.2 (h.twist (K.tw p))).mono fun g h i (n : ℕ) => show (M.twist (s.axes X) g i).Good (0 + K.tw p • (s.axes X i).deg + n • (s.axes X i).deg) from
      Mod.good_twist.2 ((congrArg _ (by module)).mp (Mod.good_twist.1 (h (g + n) (by omega) i)))
  refine ((good h).prod_mk (good k)).mono fun t g i => ?_
  have a := (h.isSheaf s.ample i).twist (t.1 • (s.axes X i).deg)
  have b := (k.isSheaf s.ample i).twist (t.2 • (s.axes X i).deg)
  have c := ClassSpace.isSheaf_box (P i) a b
  have G := good_syzygy (g := 0) (p := 1) (K.split i) c fun p l => good_box (P i) (s.pos i) (s.pos i) (g.1 p (by simpa) i) (g.2 p (by simpa) i)
  rw [← CorrespondenceSpace.dot_box, ClassSpace.dot_def, ← usual i, ClassSpace.twist_cl, ClassSpace.twist_cl, ClassSpace.box_cl _ a b, ← ClassSpace.times_eq_mul (K.bundle i), ClassSpace.times_cl (K.bundle i) c,
    ← (syzygy_zero_like_tensor _ (K.presents i).choose_spec).cl]
  exact ((ClassSpace.chi_cl (isSheaf_syzygy (K.split i) c 1)).trans ((Rep.Fine.of_good G inferInstance inferInstance).chi.trans (Rep.dimH_of_good G))).symm

theorem Kernel.pair_res (K : Kernel X s N) {P : I → Pairing Qbar R R R} (usual : ∀ i, Usual X (P i)) (h : E.EventuallyRegularSections (s.axes X)) (small : E.Small b (s.axes X))
    (r : Res o (s.axes X) m A y) (n : Near o (s.axes X) A M) (mul : ∀ {f g : I → ℝ}, 0 ≤ f → 0 ≤ g → o f → b g → o'.times s.vol (f * g)) :
    ∀ᶠ t : ℤ × ℤ in atTop ×ˢ atTop, o'.times N fun i => |pair (P i) (K.cx i) (E.twist (s.axes X) t.1 i) (M.twist (s.axes X) t.2 i) -
      CorrespondenceSpace.app (ClassSpace.ord R (K.sheaf i)) (ClassSpace.twist (t.1 • (s.axes X i).deg) (E i).cl) ⬝ ClassSpace.twist (t.2 • (s.axes X i).deg) (y i)| := by
  refine r.value (o' := o'.times N) n (fun (t : ℤ × ℤ) M i => pair (P i) (K.cx i) (E.twist (s.axes X) t.1 i) (M.twist (s.axes X) t.2 i))
    (fun t i c => CorrespondenceSpace.app (ClassSpace.ord R (K.sheaf i)) (ClassSpace.twist (t.1 • (s.axes X i).deg) (E i).cl) ⬝ ClassSpace.twist (t.2 • (s.axes X i).deg) c) (by simp only [map_sub, implies_true])
    (fun M a => ?_) (fun A B C t a => ?_) fun _ => K.pair_eq_app_twist_dot_twist usual h
  · exact ((small.window |K.tw 1|).prod_mk (a.window |K.tw 1|)).mono fun t h => Order.le _ (K.times 1 (mul (fun _ => dim_nonneg ..) (fun _ => dim_nonneg ..) (h.2 _ le_rfl)
      (h.1 _ le_rfl)) fun _ => mul_nonneg (dim_nonneg ..) (dim_nonneg ..)) fun _ => (pair_le ..).trans_eq (congrArg _ (mul_comm ..))
  · refine ((((h.regular (o := .exact I)).window (K.radius 3 + margin R X)).and (small.window (K.radius 3 + margin R X))).prod_mk (a.window (K.radius 3 + margin R X))).mono
      fun g h => Order.le _ (K.small_ker_toTerm (p := 0) (M := ⟨fun i => (P i).box (E.twist (s.axes X) g.1 i) (A.twist (s.axes X) g.2 i)⟩) (defect_box P fun a b p q => ?_))
        fun i => ((t i).twist.boxRight (P i)).abs_dim_syzygy_sub_add_le 0
    exact Order.add _ (Order.le _ (Order.zero _) fun i => mul_nonpos_of_nonpos_of_nonneg (h.1.1 a p i) (dim_nonneg ..))
      (mul (fun _ => defect_nonneg ..) (fun _ => dim_nonneg ..) (h.2 b q) (h.1.2 a p))

omit e in
theorem dim_syzygy_eq_of_isMap {σ} {x : X.System σ} {tw} (L : Jets.Cx x.scale tw) {A B : X.Rep R} [Spaced A] [Spaced B] {φ : R →ₐ[Qbar] R} {u} (h : Rep.IsMap φ A B u) (d) :
    dim (syz B L 1) d = dim (syz A L 1) d := by
  have k (A : X.Rep R) [Spaced A] : dim (syz A L 1) d = rdim R (L.V 1 → (A.twist (tw 1 • x.deg)).Part d) - rdim R (L.V 2 → (A.twist (tw 2 • x.deg)).Part d) +
      rdim R ((piPart _ d).1 ∘ₗ (step A L 1).part d ∘ₗ (piPart _ d).symm.1).ker := by
    rw [LinearEquiv.ker_comp, LinearMap.ker_comp, realModuleDim_congr ((piPart (fun _ : L.V 2 => A.twist (tw 2 • x.deg)) d).symm.ofSubmodule' ((step A L 1).part d).ker), ← realModuleDim_congr (piPart _ d), ← realModuleDim_congr (piPart _ d), dim_coker, dim]
    linarith [realDim_ker_add_lrank ((step A L 1).part d)]
  let P : Pairing Qbar R Qbar R := ⟨φ, Algebra.ofId .., fun _ _ => (Algebra.commutes ..).symm⟩
  have one (U : Type) [AddCommGroup U] [Module R U] : IsTensor (.id R) (algebraMap Qbar R) fun (u : U) (c : Qbar) => algebraMap Qbar R c • u :=
    ⟨⟨by simp, by simp [add_smul], fun _ _ _ => by simp [smul_smul, Algebra.commutes], by simp [mul_smul]⟩, fun T _ _ f b =>
      ⟨⟨⟨(f · 1), (b.1 · · 1)⟩, (b.3 · · 1)⟩, fun u c => (b.3 ..).trans ((b.4 c u 1).symm.trans (by simp))⟩, fun _ h u => by simpa using h u 1⟩
  have t (p) := isTensor_pi fun _ : L.V p => (one _).induced (l' := (P.left : R →+* R)) (r' := (P.right : Qbar →+* R)) ((h.twist (tw p • x.deg)).induced d) (fun _ => rfl) φ.commutes
  rw [k, k, (t 1).realModuleDim_eq_mul, (t 2).realModuleDim_eq_mul, rdim_ker_eq_rdim_ker_mul P (t 2) (t 1) ((piPart _ d).1 ∘ₗ (step A L 1).part d ∘ₗ (piPart _ d).symm.1) _ fun v c =>
    funext fun j => Rep.Part.ext (congrFun (mulMat_comp (L.d 1) (u.hom ∘ₗ A.act (algebraMap _ _ c)) fun i => (v i).1) j)]
  simp

include e in
theorem pair_line (P : Pairing Qbar R R R) {σ} {x : (X.prod X).System σ} {tw} (L : Jets.Cx x.scale tw) (A : X.Rep R) [Spaced A] (d) :
    pair P L A ((X.O.times R R).twist d) = dim ((syz (A.pull (X.fst X)) L 1).push (X.snd X)) d := by
  obtain ⟨b, B, -⟩ := exists_boxes_pull X A
  let N := (A.pull (X.fst X)).twist (0, d)
  have B : (scalars Qbar R).Boxes A ((plain X).twist d) N b := ⟨B.1, B.2, B.3, fun p q => B.mem (by rwa [add_zero]) q⟩
  obtain ⟨_, m⟩ : ∃ u, Rep.IsMap (Algebra.ofId Qbar R) (plain X) (X.O.times R R) u :=
    have k {Λ : Type} [Ring Λ] [Algebra Qbar Λ] {A B : X.Rep Λ} (u : A ⟶ B) (b : Bijective u.hom) : Rep.IsMap (.id Qbar Λ) A B u.mod :=
      ⟨u.hom.map_add, u.comm, .of_bijective surjective_id b⟩
    have i := k (A := plain X) (B := X.O.times Qbar Qbar) ⟨⟨(TensorProduct.AlgebraTensorModule.rid Qbar X.A X.A).symm.1, (Mod.tmul_mem_times (M := X.O) · 1)⟩,
      fun c a => TensorProduct.smul_tmul (R := Qbar) (M := X.A) c a (1 : Qbar)⟩
      (TensorProduct.rid Qbar X.A).symm.bijective
    ⟨_, i.comp (.times (φ := Algebra.ofId Qbar R) X.O (Algebra.linearMap Qbar R) (IsInduced.self (algebraMap Qbar R)).induces)⟩
  have a := B.map (Q := P.comap (.id ..) (Algebra.ofId ..)) (N.isMap P.left) (fun _ => rfl) fun c => (P.left.commutes c).trans (P.right.commutes c).symm
  have c := (boxes P A ((X.O.times R R).twist d)).comap (.id A) (m.twist d)
  obtain ⟨u, h⟩ := exists_boxIso c a
  have := Boxes.spaced a
  refine (dim_congr ((syzygyFunctor L 1).mapIso (Rep.isoOfBijective u h)) 0).trans ((dim_syzygy_eq_of_isMap L (N.isMap P.left) 0).trans ?_)
  have k (N : (X.prod X).Rep R) [Spaced N] (t) : dim (syz (N.twist t) L 1) 0 = dim (syz N L 1) t := by
    rw [dim_coker, dim_coker, dim_copies, dim_copies, dim_twist, ← rdim_map_level_eq_lrank, ← rdim_map_level_eq_lrank, zero_add, add_comm,
      show level (term (N.twist t) L (1 + 1)) 0 = level (term N L (1 + 1)) t from Submodule.ext fun _ => Mod.mem_pi.trans (Iff.trans
        (forall_congr' fun _ => iff_of_eq (congrArg (_ ∈ N.deg ·) (show 0 + tw (1 + 1) • x.deg + t = t + tw (1 + 1) • x.deg by abel))) Mod.mem_pi.symm)]
    rfl
  exact (k ..).trans (dim_push _ (X.snd X) d).symm

variable [IsHard (lin R)] [AlgClosed R] {γ : Germs F R}

private theorem limit {x y : ℕ → ClassSpace X R} {a c} {u v h : ℕ → ℝ} (p : ∀ i, 0 < u i) (q : ∀ i, 0 < v i) (s : γ.LimCl (fun i => (u i)⁻¹ • x i) a)
    (t : γ.LimCl (fun i => (v i)⁻¹ • y i) c) {M : Family X R ℕ} (eq : ∀ i, (M i).cl = x i) {n g : ℤ} (good : ∀ j ≥ g, ∀ i, (M i).Good (j • (axesAt X γ id i).deg))
    (k : (nullVolumeOrder S γ).times (u * v) fun i => |h i - x i ⬝ ClassSpace.twist ((n + g) • (axesAt X γ id i).deg) (y i)|) :
    (nullVolumeOrder S γ).times u fun i => |h i / v i - coord (Λ.dot (ray X γ n * c)).1 i (M.twist (axesAt X γ id) g i)| := by
  have := (((nul_times_abs_iff_tendsto fun i => mul_pos (p i) (q i)).1 k).add (s.dot (limCl_ray t (n + g)))).sub (((Λ.dot (ray X γ n * c)).continuous.tendsto _).comp (limCl_ray s g))
  rw [zero_add, sub_eq_zero.2 (by rw [← ray_ray, Λ.dot_def, Λ.dot_def]; congr 1; ring)] at this
  refine (nul_times_abs_iff_tendsto p).2 (this.congr fun i => ?_)
  rw [sub_div (h i / _), sub_div (h i / _ / _), coord_div, ρ_eq i _ fun j l => Mod.good_twist.2 (by rw [← add_smul]; exact good _ (by omega) i), ← ClassSpace.twist_cl, eq]
  simp only [Function.comp_apply, map_smul, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe]; ring

theorem Kernel.exists_testFamily_kernel {T : Type} {N : T × ℕ → ℝ} (K : Kernel X ((γ.stages S).comap Prod.snd) N) : ∃ n ≥ K.radius 3 + margin R X, ∃ y : T × Probe X γ n → Λ X γ,
    let μ (d : T × Probe X γ n) i (M : X.Rep R) := pair d.2.P (K.cx (d.1, i)) (d.2.A i) (M.twist (n • (axesAt X γ id i).deg)) / (N (d.1, i) * d.2.w i) -
      coord (Λ.dot (ray X γ n * y d)).1 i M
    (∀ d, Gauge γ (μ d)) ∧ (∀ (D : Type 1) (p : D → _) o b (E : Family X R (D × ℕ)), Suits S γ o b → E.EventuallyRegularSections (axesAt _ γ Prod.snd) → E.Small b (axesAt _ γ Prod.snd) →
      VanishesAfterConvolutions γ (μ <| p ·) 1 o E) ∧ VanishesAfterConvolutions γ μ 0 (.pi fun _ => nullVolumeOrder S γ) ⟨fun _ => X.O.times R R⟩ := by
  obtain ⟨n, l, l', big⟩ := ((eventually_ge_atTop (K.radius 3 + margin R X)).and ((eventually_ge_atTop (-K.tw 1)).and
    ((eventually_all_finset (.range (6 * cutAt R X + 1))).2 fun q _ => eventually_ge_atTop (K.radius (q + 1 + 3) + margin R X)))).exists
  let v (d : T × Probe X γ n) (i) := N (d.1, i) * d.2.w i
  have v0 (d i) : 0 < v d i := mul_pos (K.pos _) (d.2.pos i)
  let c (d : T × Probe X γ n) (i) := K.round (d.1, i) (d.2.A i)
  let M {D : Type 1} (p : D → T × Probe X γ n) := (K.comap fun x : D × ℕ => ((p x.1).1, x.2)).conv ⟨fun x => (p x.1).2.A x.2⟩
  have res {D : Type 1} (p : D → T × Probe X γ n) (o : Order ℕ) (h : ∀ f, nullVolumeOrder S γ f → o f) : let o := (Order.pi fun _ => o).times fun x => v (p x.1) x.2
      ∃ A, Res o (axesAt X γ Prod.snd) (cutAt R X + truncationMargin R X + 1) A (fun x => c (p x.1) x.2) ∧ Near o (axesAt X γ Prod.snd) A (M p) := by
    have := Resolves.res (K := K.comap fun x : D × ℕ => ((p x.1).1, x.2)) (M := ⟨fun x => (p x.1).2.A x.2⟩) (o := (Order.pi fun _ => o).times fun x => (p x.1).2.w x.2) fun q l =>
      small_window _ _ fun j k => (Order.times_iff _ fun _ => Probe.pos ..).2 fun d => h _ <|
        (nul_iff_tendsto fun _ => div_nonneg (defect_nonneg ..) (Probe.pos ..).le).2 ((p d).2.tendsto j (k.trans (big q (Finset.mem_range.2 l))))
    rwa [Order.times_times _ (K.comap _).pos_le] at this
  have this (d) : ∃ y, γ.LimCl (fun i => (v d i)⁻¹ • c d i) y := by
    obtain ⟨A, r, k⟩ := res id (bdd S γ) (by simpa using bdd_times_of_nul_times (w := 1))
    have := ((K.comap fun x : (T × Probe X γ n) × ℕ => (x.1.1, x.2)).small_free_of (o := (Order.pi fun _ => bdd S γ).times fun x => x.1.2.w x.2) (M := ⟨fun x => x.1.2.A x.2⟩) 1
      ((Order.times_iff _ fun _ => Probe.pos ..).2 fun d => have ⟨C, _, h⟩ := d.2.dim_le (K.tw 1)
        ⟨fun _ => C, ⟨C, by simp⟩, fun i => (div_le_iff₀' (d.2.pos i)).2 ((h i).trans_eq (mul_left_comm ..))⟩))
    rw [Order.times_times _ (K.comap _).pos_le] at this
    have := r.norm (k.small.2 (this.of_le fun _ => dim_le_of_surjective (Rep.pushMap (Rep.toCoker _) _) ((X.snd X).pushMap_surjective (Submodule.mkQ_surjective _))))
    rw [Order.pi_times] at this
    exact exists_limCl (v0 d) (this d)
  choose y lim using this
  refine ⟨n, l, y, fun d => (d.2.gauge (K.comap (d.1, ·)) l (show 0 ≤ K.tw 1 + n by omega)).diff (computes_coord _).gauge, ?_, ?_⟩
  · rintro D p _ _ E ⟨w, w0, rfl, rfl⟩ h s N' K'
    obtain ⟨A, r, k⟩ := res p _ fun _ => id
    have := K'.pair_res (o' := (Order.pi fun _ => nullVolumeOrder S γ).times fun x => w x * v (p x.1) x.2) (fun x => (p x.1).2.usual) h s r k fun {f g} f0 _ a b => by
      rw [Order.times_iff _ (Stages.vol_pos _), Order.times_iff _ fun _ => mul_pos (w0 _) (v0 ..)]
      intro d
      have q (i) := div_nonneg (f0 (d, i)) (v0 (p d) i).le
      exact Order.le _ (absorbs ((nul_iff_tendsto q).1 ((Order.times_iff _ fun _ => v0 ..).1 a d)) (fun i => div_nonneg (q i) (γ.volAt_pos S i).le) ((Order.times_iff _ w0).1 b d))
        fun i => le_of_eq (by dsimp only [id, Pi.mul_apply]; rw [show ((γ.stages S).comap Prod.snd).vol (d, i) = _ from γ.vol_stages i]; ring)
    filter_upwards [this.curry, K'.convolution_of_regular h, K'.eventually_honest_conv_twist h, K'.small_conv s] with g k q good s
    replace s := (Res.zero good).norm s
    filter_upwards [(tendsto_atTop_add_const_left _ n tendsto_id).eventually k, eventually_forall_ge_atTop.2 good] with j k good
    rw [Order.times_times _ K'.pos_le, Order.pi_times] at k s ⊢
    intro d
    refine limit (fun _ => mul_pos (K'.pos _) (w0 _)) (v0 (p d)) (exists_limCl (fun _ => mul_pos (K'.pos _) (w0 _)) (s d)).choose_spec (lim (p d))
      (M := ⟨fun i => K'.conv (E.twist (axesAt X γ Prod.snd) g) (d, i)⟩) (fun _ => rfl) (fun j l _ => good j l _) ?_
    convert k d using 2 with i
    · exact funext fun _ => mul_assoc ..
    · rw [q.2, twist_eq, pair_comm]; simp only [add_smul]; rfl
  · obtain ⟨A, r, k⟩ := res id _ fun _ => id
    filter_upwards [(tendsto_atTop_add_const_left _ n tendsto_id).eventually (r.chi k), eventually_forall_ge_atTop.2 (unit_family γ X (D := Unit)).1] with g h good d
    rw [Order.pi_times] at h
    rw [← Order.times_one (nullVolumeOrder S γ)]
    exact limit (u := 1) (x := fun _ => 1) (M := ⟨fun _ => X.O.times R R⟩) (n := n) (by simp) (v0 d) (by simpa using Germs.LimCl.one) (lim d)
      (fun _ => rfl) (fun j l i => good j l ((), i)) (by have := h d; simp only [one_mul, twist_eq, pair_line, ClassSpace.dot_def, add_smul] at this ⊢; exact this)

end GaussianVarieties.Class
