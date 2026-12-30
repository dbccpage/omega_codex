import Gln.GaussianModel.Foundations.Laurent.Dirichlet.OuterFunctions

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet.AnalyticTower
open Set Function Ser Label Metric

variable {R F F' : Type} [OpField R] [OpField F] [OpField F'] {φ : F →ₒ F'} {γ : Type*} [MulAction Sym γ] [Nominal γ] {z : γ} {d i l : ℕ} {r δ B : ℝ}

def all (e : ℕ → R) : ℕ → R | 0 => 1 | d + 1 => e d * all e d

theorem all_induction {e : ℕ → R} (P : R → Prop) (o : P 1) (m : ∀ x y, P x → P y → P (x * y)) (h : ∀ i < d, P (e i)) : P (all e d) := by
  induction d with
  | zero => exact o
  | succ d q => exact m _ _ (h d (by simp)) (q fun i _ => h i (by omega))

theorem all_congr {e e' : ℕ → R} (h : ∀ i < d, e i = e' i) : all e d = all e' d := by induction d <;> grind [all]

theorem all_val {e : ℕ → Ser F} (h : ∀ i < d, e i ∈ Val r) : all e d ∈ Val (d * r) := by
  induction d with
  | zero => simp [all]
  | succ d q => exact Val.mul_le (h d (by simp)) (q fun i _ => h i (by omega)) (by push_cast; linarith)

theorem all_eq {T : Type*} [MeasurableSpace T] {Q : Label R T} {e : ℕ → R} {S : ℕ → T → Prop} (h : ∀ i < d, e i = Q {x | S i x})
    (m : ∀ i, Measurable (S i) := by fun_prop) : all e d = Q {x | ∀ i < d, S i x} := by
  induction d with
  | zero => simp [all]
  | succ d q => rw [all, q (by grind), h d (by simp), Q.mul (m d).setOf (Measurable.setOf (by fun_prop))]; congr 1; ext; simp [-Order.lt_add_one_iff, Nat.forall_lt_succ_right, and_comm]

variable {G : Type} [Group G] [MetricSpace G] [MeasurableSpace G] [CGroup G] (𝒟 : Disc F G)

def sheet (p : ℕ → Point φ) (a : ℕ → Frame) (i : ℕ) : Label (Ser F') G := 𝒟.c (p 0) (p i) (a 0) (a i)

def near (d : ℕ) (p : ℕ → Point φ) (a : ℕ → Frame) (g : ℕ → G) (δ : ℝ) : Ser F' := all (fun i => sheet 𝒟 p a i (ball (g i) δ)) d

def align (d : ℕ) (p : ℕ → Point φ) (a b : ℕ → Frame) (δ : ℝ) : Ser F' := all (fun i => 𝒟.c (p i) (p i) (a i) (b i) (ball 1 (3 * δ))) d

variable {𝒟} {p : ℕ → Point φ} {a b : ℕ → Frame} {g : ℕ → G} {X Z : Ser F'}

theorem near_apart (h : ∀ i < d, a i ⫫ z) : near 𝒟 d p a g δ ⫫ z :=
  all_induction (· ⫫ z) .one (fun _ _ => .mul) fun i l => apply_apart (Link.apply_apart (h 0 l.pos) (h i l))

theorem not_apart (a : Frame) : ¬a ⫫ a := fun h => Frame.apart_frame.1 h 0 0 rfl

theorem near_one (e : g 0 = 1) (o : 0 < δ) : near 𝒟 1 p a g δ = 1 := by
  classical simp [near, all, sheet, Link.junk _ (not_apart _), one_def, const_apply measurableSet_ball, e, o]

variable [𝒟.HasEquivalentFibres]

theorem c_val (h : ∀ i < d, (p i).n ≤ B) (x : i < d) (y : l < d) (a b A) : 𝒟.c (p i) (p l) a b A ∈ Val (-(2 * B * 𝒟.D)) :=
  Val.mono ((𝒟.poles_c _ _).val ..) (by nlinarith [h i x, h l y, 𝒟.one_le])

theorem near_val (h : ∀ i < d, (p i).n ≤ B) : near 𝒟 d p a g δ ∈ Val (d * -(2 * B * 𝒟.D)) := all_val fun _ l => c_val h (by omega) l ..
theorem align_val (h : ∀ i < d, (p i).n ≤ B) : align 𝒟 d p a b δ ∈ Val (d * -(2 * B * 𝒟.D)) := all_val fun _ l => c_val h l l ..

theorem val_of_succ (o : 0 < δ) (h : ∀ i < d + 1, (p i).n ≤ B) (v : ∀ x, near 𝒟 (d + 1) p a (update g d x) δ * X ∈ Val r) :
    near 𝒟 d p a g δ * X ∈ Val (r - (0 + 2 * B * 𝒟.D)) := by
  refine (above_of_local (s := .left) (P := sheet 𝒟 p a d) (c_val h (by simp) (by simp) _ _) fun x =>
    ⟨ball x δ, isOpen_ball, mem_ball_self o, ?_⟩).val fun _ => le_rfl
  have : near 𝒟 d p a g δ = near 𝒟 d p a (update g d x) δ := all_congr fun i l => by simp [l.ne]
  rw [this]; simpa [near, all, mul_assoc] using v x

variable (𝒟 p) in
theorem exists_joint {ι : Type} (n : ι → ℕ) {a : ι → Frame} (h : Pairwise (a · ⫫ a ·)) (f : {i | n i < d}.Finite) : ∃ Q : Label (Ser F') (ι → G),
    ∀ i l g δ, n i < d → n l < d → 𝒟.c (p (n i)) (p (n l)) (a i) (a l) (ball g δ) = Q {x | dist (x i * (x l)⁻¹) g < δ} := by
  have := f.to_subtype
  obtain ⟨Q, e⟩ := Link.exists_joint (ι := {i | n i < d}) (fun i j k => 𝒟.comp (p (n i)) (p (n j)) (p (n k))) (h.comp_of_injective Subtype.val_injective)
  have e (i l : {i | n i < d}) : 𝒟.c (p (n i)) (p (n l)) (a i) (a l) = Q.map fun x => x i * (x l)⁻¹ := by
    obtain rfl | n := eq_or_ne i l
    exacts [by simp [Link.junk _ (not_apart _), one_eq_map Q], e i l n]
  refine ⟨Q.map (fun x i => if m : n i < d then x ⟨i, m⟩ else 1) (measurable_pi_iff.2 fun i => by split_ifs <;> fun_prop), fun i l g δ x y => ?_⟩
  rw [e ⟨i, x⟩ ⟨l, y⟩, map_apply _ measurableSet_ball, map_apply _ (Measurable.setOf (by fun_prop))]
  simp only [preimage_ofPred_eq, x, y, ball]; rfl

theorem near_ne_zero (h : Pairwise (a · ⫫ a ·)) (o : 0 < δ) (l : 1 ≤ d) : near 𝒟 d p a 1 δ ≠ 0 := by
  induction d, l using Nat.le_induction with
  | base => simp [near_one, o]
  | succ d l q =>
    obtain ⟨w, f⟩ := Frame.exists_fresh a
    obtain ⟨V, v, m, s⟩ := exists_open_nhds_one_mul_subset (ball_mem_nhds (1 : G) o)
    rw [Frame.apart_pi] at f
    have k (i) (l : i < d) : a i ⫫ (w, 𝒟.c (p 0) (p d) w (a d) V) := by have := f i; have : a i ⫫ a d := h l.ne; apart
    have e := (isMul_iff_apply.1 ((𝒟.isIso (p 0) (p d)).left (f 0).symm (h (by omega)) (f d))).2 _ _ _ v.measurableSet v.measurableSet measurableSet_ball s
    refine fun (z : 𝒟.c _ _ _ _ (ball 1 δ) * near 𝒟 d p a 1 δ = 0) =>
      (𝒟.connected_fibre (p 0)).mul_ne_zero (.id _) ((k 0 l).prod (near_apart k)) v ⟨1, m⟩ q (𝒟.c_ne_zero _ _ (f d) v ⟨1, m⟩) ?_
    rw [OpHom.id_apply, OpHom.id_apply, (apart_prod.1 (near_apart k)).2.commute.right_comm, ← e, mul_assoc, z, mul_zero]

variable [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]

omit [MeasurableSpace G] [CGroup G] in
theorem dist_mul_le (x y x' y' : G) : dist (x * y) (x' * y') ≤ dist x x' + dist y y' := by simpa using dist_triangle (x * y) (x' * y) (x' * y')

theorem near_mul (h : Pairwise (a · ⫫ a ·)) (x : i < d) (y : l < d) (s : Side) :
    s.mul (near 𝒟 d p a g δ) (𝒟.c (p i) (p l) (a i) (a l) (ball ((g i)⁻¹ * g l) (2 * δ))) = near 𝒟 d p a g δ := by
  obtain ⟨Q, e⟩ := exists_joint 𝒟 p (·) h (finite_lt_nat d)
  rw [show near 𝒟 d p a g δ = _ from all_eq fun i l => e 0 i _ _ l.pos l, e i l _ _ x y, s.eq_mul (Q.commute_apply ..)]
  refine mul_of_subset (Measurable.setOf (by fun_prop)) fun w m => ?_
  have := dist_mul_le (w 0 * (w i)⁻¹)⁻¹ (w 0 * (w l)⁻¹) (g i)⁻¹ (g l)
  rw [dist_inv_inv, show (w 0 * (w i)⁻¹)⁻¹ * (w 0 * (w l)⁻¹) = w i * (w l)⁻¹ by group] at this
  exact this.trans_lt (by linarith [m i x, m l y])

variable (𝒟 d p δ) in
theorem align_facts (h : Pairwise (a · ⫫ a ·)) (k : Pairwise (b · ⫫ b ·)) (ab : ∀ i l, a i ⫫ b l) (o : 0 < d) :
    (∀ g, near 𝒟 d p a g δ * align 𝒟 d p a b δ = align 𝒟 d p a b δ * near 𝒟 d p a g δ * near 𝒟 d p b g (7 * δ)) ∧
    (∀ i < d, Commute (sheet 𝒟 p a i (ball 1 δ)) (align 𝒟 d p a b δ)) ∧
    𝒟.c (p 0) (p 0) (a 0) (b 0) (ball 1 δ) * align 𝒟 d p a b δ * (near 𝒟 d p b 1 δ * near 𝒟 d p a 1 δ) =
      𝒟.c (p 0) (p 0) (a 0) (b 0) (ball 1 δ) * (near 𝒟 d p b 1 δ * near 𝒟 d p a 1 δ) := by
  obtain ⟨Q, e⟩ := exists_joint (d := d) 𝒟 p (Sum.elim id id) (a := Sum.elim a b) (by rintro (i | i) (l | l) n; exacts [h (by simpa using n), ab .., (ab ..).symm, k (by simpa using n)])
    (finite_preimage_inl_and_inr.1 ⟨finite_lt_nat d, finite_lt_nat d⟩)
  have x (g δ) : near 𝒟 d p a g δ = _ := all_eq fun i l => e (.inl 0) (.inl i) _ _ o l
  have y (g δ) : near 𝒟 d p b g δ = _ := all_eq fun i l => e (.inr 0) (.inr i) _ _ o l
  have z : align 𝒟 d p a b δ = _ := all_eq fun i l => e (.inl i) (.inr i) _ _ l l
  have u : 𝒟.c (p 0) (p 0) (a 0) (b 0) (ball 1 δ) = _ := e (.inl 0) (.inr 0) _ _ o o
  have one (x y : G) : dist (x * y⁻¹) 1 = dist x y := by simpa using dist_mul_right x y y⁻¹
  refine ⟨fun g => ?_, fun i l => ?_, ?_⟩
  on_goal 2 => rw [z, show sheet 𝒟 p a i (ball 1 δ) = _ from e (.inl 0) (.inl i) _ _ o l]; simp
  all_goals simp (disch := exact Measurable.setOf (by fun_prop)) only [x, y, z, u, Q.mul, ← ofPred_and]; congr 2; ext w
  · refine ⟨fun m => ⟨m.symm, fun i l => ?_⟩, fun m => m.1.symm⟩
    have := dist_mul_le (w (.inl 0)) (w (.inl i))⁻¹ (w (.inr 0)) (w (.inr i))⁻¹
    simp only [one, dist_inv_inv] at m this
    linarith [m.1 i l, m.2 i l, m.2 0 o, dist_triangle_left (w (.inr 0) * (w (.inr i))⁻¹) (g i) (w (.inl 0) * (w (.inl i))⁻¹)]
  · simp only [Pi.one_apply, one]
    refine ⟨fun m => ⟨m.1.1, m.2⟩, fun m => ⟨⟨m.1, fun i l => ?_⟩, m.2⟩⟩
    linarith [m.1, m.2.1 i l, m.2.2 i l, dist_triangle4 (w (.inl i)) (w (.inl 0)) (w (.inr 0)) (w (.inr i)), dist_comm (w (.inl 0)) (w (.inl i))]

variable (𝒟) in
structure Centred (d : ℕ) (p : ℕ → Point φ) (δ : ℝ) (a : ℕ → Frame) (Z : Ser F') : Prop where
  frames : Pairwise (a · ⫫ a ·)
  ne : Z ≠ 0
  eq : ∀ i < d, sheet 𝒟 p a i (ball 1 δ) * Z = Z

omit [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] in
theorem centred_near (h : Pairwise (a · ⫫ a ·)) (o : 0 < d) (pos : 0 < δ) : Centred 𝒟 d p δ a (near 𝒟 d p a 1 δ) := by
  obtain ⟨Q, e⟩ := exists_joint 𝒟 p (·) h (finite_lt_nat d)
  refine ⟨h, near_ne_zero h pos o, fun i l => ?_⟩
  rw [show near 𝒟 d p a 1 δ = _ from all_eq fun i l => e 0 i _ _ o l, sheet, e 0 i _ _ o l, Q.commute_apply]
  exact mul_of_subset (Measurable.setOf (by fun_prop)) fun w m => m i l

theorem Centred.align (h : Centred 𝒟 d p δ a Z) (k : Pairwise (b · ⫫ b ·)) (ab : ∀ i, b i ⫫ (a, Z)) (o : 0 < d) (pos : 0 < δ) :
    Centred 𝒟 d p δ a (align 𝒟 d p a b δ * (Z * near 𝒟 d p b 1 δ)) := by
  obtain ⟨-, c, e⟩ := align_facts d δ 𝒟 p h.frames k (fun i l => (apart_prod.1 (ab l)).1.symm.apply i) o
  refine ⟨h.frames, fun z => ?_, fun i l => by rw [(c i l).left_comm, ← mul_assoc (sheet 𝒟 p a i _), h.eq i l]⟩
  have n : near 𝒟 d p b 1 δ ⫫ (a, Z) := near_apart fun i _ => ab i
  have s : (a 0, Z) ⫫ (b 0, near 𝒟 d p b 1 δ) := ((ab 0).prod n).symm.of (by simp +contextual [funext_iff])
  have x : near 𝒟 d p a 1 δ * Z = Z := all_induction (· * Z = Z) (one_mul _) (by simp +contextual [mul_assoc]) h.eq
  apply (𝒟.connected_fibre (p 0)).mul_ne_zero (.id _) s isOpen_ball ⟨1, mem_ball_self pos⟩ h.ne (near_ne_zero k pos o)
  simpa [mul_assoc, x, (apart_prod.1 n).2.commute.eq, z, Disc.c_self] using congrArg (· * Z) e.symm

end GaussianFoundations.Laurent.Dirichlet.AnalyticTower
