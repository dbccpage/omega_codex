import Gln.GaussianModel.SteinbergRankThree.Surface.Profile.StrictInclusion
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
noncomputable section
namespace SteinbergRankThree.Frame
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : HaarGroup} {P : Type} [MulAction G P] {I : Type*} {ψ φ A B C : Profile G} {ε : ℝ}
  (T T' : Frame Ω G P) (x : P)

theorem rk_pos : 0 < rk T.space := T.rk_space ▸ mul_pos T.unit_pos (pow_pos T.width_pos 2)

theorem space_ne_bot : T.space ≠ ⊥ := rk_eq_zero.not.1 T.rk_pos.ne'

@[gcongr] theorem K_anti (l : ψ ≤ φ) : T.K x φ ≤ T.K x ψ := by rw [← sup_of_le_right l, T.K_sup]; exact inf_le_left

@[simp] theorem K_le (ψ) : T.K x ψ ≤ T.space := T.K_zero x ▸ T.K_anti x bot_le

theorem K_finsetSup (s : Finset I) (ψ : I → Profile G) : T.K x (s.sup ψ) = T.space ⊓ s.inf fun i => T.K x (ψ i) := by
  induction s using Finset.cons_induction with
  | empty => simp [T.K_zero]
  | cons i s _ ih => rw [sup_cons, inf_cons, T.K_sup, ih, inf_left_comm]

theorem excess_space_le₂ (ψ) : exc T.space (T.K x ψ) ≤ T.unit * ψ.area := by simpa [T.K_zero] using T.exc_le x (bot_le (a := ψ))

theorem excess_kernel_kernel_le (ψ φ) : exc (T.K x ψ) (T.K x φ) ≤ T.unit * ((ψ ⊔ φ).area - ψ.area) :=
  (excess_mono₃ le_rfl (T.K_anti x le_sup_right)).trans (T.exc_le x le_sup_left)

theorem dist_K_le (ψ φ) : dist (T.K x ψ) (T.K x φ) ≤ T.unit * ψ.areaDist φ := by
  grw [dist_eq_excess_add_excess, excess_kernel_kernel_le, excess_kernel_kernel_le, areaDist_eq, sup_comm φ]; linarith

theorem dist_K_of_le (l : ψ ≤ φ) : dist (T.K x ψ) (T.K x φ) ≤ T.unit * (φ.area - ψ.area) := areaDist_of_le l ▸ T.dist_K_le ..

theorem eventually_K {l : Filter I} {φ : I → Profile G} (t : Tendsto (fun i => (φ i).areaDist ψ) l (𝓝 0)) (e : 0 < ε) :
    ∀ᶠ i in l, ∀ x, dist (T.K x (φ i)) (T.K x ψ) < ε :=
  ((t.const_mul T.unit).eventually_lt_const (u := ε) (by simpa)).mono fun _ h x => (T.dist_K_le x ..).trans_lt h

theorem tendsto_K {l : Filter I} {φ : I → Profile G} (t : Tendsto (fun i => (φ i).areaDist ψ) l (𝓝 0)) :
    Tendsto (fun i => T.K x (φ i)) l (𝓝 (T.K x ψ)) := Metric.tendsto_nhds.2 fun _ e => (T.eventually_K t e).mono fun _ h => h x

theorem continuous_K_smul (ψ) : Continuous fun g : G => T.K (g • x) ψ := by
  simp only [T.K_smul]; exact continuous_iff_continuousAt.2 fun g => T.tendsto_K x (ψ.tendsto_areaDist_about g)

theorem continuous_K_translate (ψ : Profile G) : Continuous fun g : G => T.K x (g • ψ) :=
  continuous_iff_continuousAt.2 fun g => T.tendsto_K x (ψ.tendsto_areaDist_translate g)

theorem tendsto_K_lower (ψ : Profile G) : Tendsto (fun δ => T.K x (ψ.lower δ)) (𝓝 0) (𝓝 (T.K x ψ)) := by
  simpa using T.tendsto_K x (ψ.tendsto_areaDist_lower 0)

theorem eventually_K_lower (ψ : Profile G) (e : 0 < ε) : ∀ᶠ δ in 𝓝 0, ∀ x, dist (T.K x (ψ.lower δ)) (T.K x ψ) < ε := by
  simpa using T.eventually_K (ψ.tendsto_areaDist_lower 0) e

theorem eventually_K_smul (ψ) (e : 0 < ε) : ∀ᶠ g : G in 𝓝 1, ∀ x, dist (T.K (g • x) ψ) (T.K x ψ) < ε := by
  simpa [T.K_smul] using T.eventually_K (ψ.tendsto_areaDist_about 1) e

theorem eventually_K_translate (ψ : Profile G) (e : 0 < ε) : ∀ᶠ g : G in 𝓝 1, ∀ x, dist (T.K x (g • ψ)) (T.K x ψ) < ε := by
  simpa using T.eventually_K (ψ.tendsto_areaDist_translate 1) e

theorem K_smul_of_fixes {U : Level G} (f : U.Fixes ψ) {u} (m : u ∈ U) : T.K (u • x) ψ = T.K x ψ := by rw [T.K_smul, Level.fixes_iff_about.1 f u m]

@[simp] theorem translate_one : T.translate 1 = T := by simp [translate]

@[simp] theorem translate_translate (g h : G) : (T.translate g).translate h = T.translate (g * h) := by simp [translate, mul_smul]

@[simp] theorem move_one : T.move 1 = T := by simp [move]

@[simp] theorem move_move (g h) : (T.move g).move h = T.move (h * g) := by simp [move, perm_mul, Set.image_image]

theorem move_congr {g h : Equiv.Perm Site} (e : ∀ s ∈ T.sites, g s = h s) : T.move g = T.move h := by
  simp [move, On.congr T.on_space e, fun x ψ => On.congr (T.on_K x ψ) e, Set.image_congr e]

theorem move_eq_self {g : Equiv.Perm Site} (e : ∀ s ∈ T.sites, g s = s) : T.move g = T := (T.move_congr (h := 1) e).trans T.move_one

theorem move_translate (g h) : (T.translate g).move h = (T.move h).translate g := rfl

theorem map_translate (j : SitedFieldEmbedding Ω Ω') (g) : (T.translate g).map j = (T.map j).translate g := rfl

theorem map_move (j : SitedFieldEmbedding Ω Ω') (g) : (T.move g).map j = (T.map j).move g := by simp [move, map]

theorem box_le (A B) : T.box T' x A B ≤ T.space ⊓ T'.space := sup_le (inf_le_inf_right _ (T.K_le ..)) (inf_le_inf_left _ (T'.K_le ..))

theorem box_comm (A B) : T'.box T x B A = T.box T' x A B := by simp only [box, inf_comm, sup_comm]

@[gcongr] theorem box_anti {A' B'} (a : A ≤ A') (b : B ≤ B') : T.box T' x A' B' ≤ T.box T' x A B := by unfold box; gcongr

theorem box_smul (g : G) (A B : Profile G) : T.box T' (g • x) A B = T.box T' x (A.about g) (B.about g) := by simp only [box, K_smul]

theorem on_box (A B) : On (T.sites ∪ T'.sites) (T.box T' x A B) := by unfold box; sites [T.on_space, T'.on_space, T.on_K x A, T'.on_K x B]

@[simp] theorem box_zero_left (B) : T.box T' x 0 B = T.space ⊓ T'.space := (T.box_le ..).antisymm (T.K_zero x ▸ le_sup_left)

@[simp] theorem box_zero_right (A) : T.box T' x A 0 = T.space ⊓ T'.space := by rw [box_comm, box_zero_left, inf_comm]

section
variable {T T'}

theorem le_box_of_lower {X x} (h : ∀ δ > 0, X ≤ T.box T' x A (B.lower δ)) : X ≤ T.box T' x A B :=
  ge_of_tendsto (x := 𝓝[>] 0) (tendsto_const_nhds.sup_nhds (tendsto_const_nhds.inf_nhds ((T'.tendsto_K_lower x B).mono_left nhdsWithin_le_nhds)))
    (eventually_nhdsWithin_of_forall h)

theorem indep_K (d : Disjoint T.sites T'.sites) (x A y B) : Indep (T.K x A) (T'.K y B) := On.indep (T.on_K ..) (T'.on_K ..) d

theorem excess_layer_box (d : Disjoint T.sites T'.sites) (x) (l : A ≤ C) (y B) :
    exc (T.K x A ⊓ T'.space) (T.K x C ⊓ T'.space ⊔ T.K x A ⊓ T'.K y B) = exc (T.K x A) (T.K x C) * exc T'.space (T'.K y B) := by
  have a := T.K_anti x l
  have b := T'.K_le y B
  have i (A) := On.indep (T.on_K x A) T'.on_space d
  rw [excess_of_ge₂ (sup_le (inf_le_inf_right _ a) (inf_le_inf_left _ b)), excess_of_ge₂ a, excess_of_ge₂ b, sup_comm, (i A).rk_inf,
    isProduct_inf.rk_sup (i C) (indep_K d ..) (indep_K d ..) a b]
  ring

theorem excess_box₃ (d : Disjoint T.sites T'.sites) (x A B) :
    exc (T.space ⊓ T'.space) (T.box T' x A B) = exc T.space (T.K x A) * exc T'.space (T'.K x B) := by
  simpa [T.K_zero, box] using excess_layer_box d x (bot_le (a := A)) x B

theorem box_sup_left (d : Disjoint T.sites T'.sites) (x A C B) : T.box T' x (A ⊔ C) B = T.box T' x A B ⊓ T.box T' x C B := by
  have i (A) := On.indep (T.on_K x A) T'.on_space d
  have e (A) : T.box T' x A B = T.space ⊓ (⊤ ⊓ T'.K x B ⊔ T.K x A ⊓ T'.space) := by
    rw [top_inf_eq, ← inf_sup_assoc_of_le _ (inf_le_left.trans (T.K_le x A)), box, sup_comm]
  rw [e, e, e, T.K_sup, isProduct_inf.layer_inf (i A) (indep_K d ..) (i C) (indep_K d ..) (T'.K_le x B), inf_inf_distrib_left]

theorem box_sup_right (d : Disjoint T.sites T'.sites) (x A B C) : T.box T' x A (B ⊔ C) = T.box T' x A B ⊓ T.box T' x A C := by
  simp only [T'.box_comm T, box_sup_left d.symm]

end

variable [Complete Ω] [Complete Ω']

theorem D_le (ψ) : T.D T' ψ ≤ T.space ⊓ T'.space := inf_le_left

@[simp] theorem D_le_left (ψ) : T.D T' ψ ≤ T.space := (T.D_le ..).trans inf_le_left

@[simp] theorem D_le_right (ψ) : T.D T' ψ ≤ T'.space := (T.D_le ..).trans inf_le_right

variable {T T'} in
theorem le_D {X} : X ≤ T.D T' ψ ↔ X ≤ T.space ⊓ T'.space ∧ ∀ x A B, InGraphs ψ A B → X ≤ T.box T' x A B := by simp [D]

theorem D_le_box (i : InGraphs ψ A B) : T.D T' ψ ≤ T.box T' x A B := (le_D.1 le_rfl).2 x A B i

theorem on_D (ψ) : On (T.sites ∪ T'.sites) (T.D T' ψ) :=
  (On _).inf ((On _).inf (On.inl T.on_space) (On.inr T'.on_space)) (on_iInf fun _ => on_iInf fun _ => on_iInf fun _ => on_iInf fun _ => T.on_box ..)

@[gcongr] theorem D_anti (l : ψ ≤ φ) : T.D T' φ ≤ T.D T' ψ := le_D.2 ⟨T.D_le .., fun x _ _ i => T.D_le_box T' x (i.mono l le_rfl le_rfl)⟩

@[simp] theorem D_zero : T.D T' 0 = T.space ⊓ T'.space := by
  refine (T.D_le ..).antisymm (le_D.2 ⟨le_rfl, fun x A B i => ?_⟩)
  obtain rfl | a := eq_or_ne A 0
  · simp
  obtain ⟨u, a⟩ := DFunLike.ne_iff.1 a
  rw [show B = 0 from Divisor.ext fun v => by_contra fun b => (add_pos (apply_pos.2 a) (apply_pos.2 b)).not_ge (i u v (apply_pos.2 a) (apply_pos.2 b))]
  simp

@[simp] theorem D_star (ψ : Profile G) : T'.D T ψ.star = T.D T' ψ := by
  simp only [D, inGraphs_star, T.box_comm T', inf_comm T'.space]; exact congrArg _ (iInf_congr fun _ => iInf_comm)

theorem D_move (g ψ) : (T.move g).D (T'.move g) ψ = perm g (T.D T' ψ) := by simp [D, box]

theorem D_map (j : SitedFieldEmbedding Ω Ω') (ψ) : (T.map j).D (T'.map j) ψ = j (T.D T' ψ) := by simp [D, box]

theorem D_translate (g h : G) (ψ : Profile G) : (T.translate g).D (T'.translate h) ψ = T.D T' ((h • ψ).about g⁻¹) := by
  refine eq_of_forall_le_iff fun X => ?_
  rw [le_D, le_D]
  refine and_congr .rfl (forall_congr' fun x => .symm ?_)
  rw [(MulAction.surjective g).forall]
  refine forall_congr' fun A => ?_
  rw [(MulAction.surjective h).forall]
  simp only [inGraphs_translate, box, translate_K, translate_space]

theorem D_translate_left (g : G) (ψ : Profile G) : (T.translate g).D T' ψ = T.D T' (ψ.about g⁻¹) := by simpa using T.D_translate T' g 1 ψ

theorem D_translate_right (g : G) (ψ : Profile G) : T.D (T'.translate g) ψ = T.D T' (g • ψ) := by simpa using T.D_translate T' 1 g ψ

theorem tendsto_D_lower (ψ : Profile G) : Tendsto (fun δ => T.D T' (ψ.lower δ)) (𝓝 0) (𝓝 (T.D T' ψ)) := by
  have l (δ) := T.D_anti T' (ψ.lower_le_self δ)
  have e : T.D T' ψ = ⨅ δ : {δ : ℝ // 0 < δ}, T.D T' (ψ.lower δ) := le_antisymm (le_iInf fun _ => l _)
    (le_D.2 ⟨iInf_le_of_le 1 (T.D_le ..), fun x A B i => le_box_of_lower fun δ d => iInf_le_of_le ⟨δ, d⟩ (T.D_le_box T' x (i.lower δ))⟩)
  rw [e] at l ⊢
  exact tendsto_iInf_of_eventually (fun δ => (eventually_le_nhds δ.2).mono fun _ h => by gcongr) (.of_forall l)

variable {T T'} in
theorem D_sup (d : Disjoint T.sites T'.sites) (ψ φ) : T.D T' (ψ ⊔ φ) = T.D T' ψ ⊓ T.D T' φ := by
  have z : T.D T' ψ ⊓ T.D T' φ ≤ _ := inf_le_of_left_le (T.D_le ..)
  refine le_antisymm (le_inf (T.D_anti _ le_sup_left) (T.D_anti _ le_sup_right)) (le_D.2 ⟨z, fun x A B i => le_box_of_lower fun δ p => ?_⟩)
  obtain ⟨V, n, h⟩ := exists_nhds_split_inv ((ψ.inside_lower p).eventually_about.and (φ.inside_lower p).eventually_about)
  obtain ⟨n, α, g, a, e⟩ := A.exists_sup_subset (W := fun g => (· * g⁻¹) ⁻¹' V) fun g => (continuous_mul_const _).tendsto' g 1 (by simp) n
  rw [← e]
  refine Finset.sup_induction (p := fun A => _ ≤ T.box T' x A _) (z.trans (by simp)) (fun _ a _ b => box_sup_left d .. ▸ le_inf a b) fun j _ => ?_
  obtain ⟨u, m⟩ := (α j).continuous.exists_forall_ge_of_hasCompactSupport (α j).hasCompactSupport
  obtain q | q := le_or_gt (α j u) 0
  · exact z.trans (by simp [nonpos_iff_eq_zero.1 (show α j ≤ 0 from fun v => (m v).trans q)])
  have s (v) (r : 0 < α j v) := h _ ((a j).1 (subset_tsupport _ q.ne')) _ ((a j).1 (subset_tsupport _ r.ne'))
  simp only [mul_div_mul_right_eq_div] at s
  have k (ψ : Profile G) (s : ∀ v, 0 < α j v → ((ψ.lower δ).about (u / v)).Inside ψ) :
      InGraphs ψ (α j) (((ψ.lower δ).about u).lower (α j u)) := fun v w r => by
    have t := Divisor.le_def.1 (s v r).le (w * v⁻¹)
    rw [about_group_apply, show w * v⁻¹ * (u / v)⁻¹ = w * u⁻¹ by simp [div_eq_mul_inv, mul_assoc]] at t
    have := m v
    rw [lower_apply, about_group_apply]; grind
  grw [T.D_le_box T' x (k ψ fun v r => (s v r).1), T.D_le_box T' x (k φ fun v r => (s v r).2), ← box_sup_right d]
  refine T.box_anti T' x le_rfl (Divisor.le_def.2 fun w => ?_)
  have := i.mono le_rfl (a j).2 le_rfl u w q
  simp only [lower_apply, about_group_apply, Divisor.sup_apply] at this ⊢
  clear * - this p q; grind

end SteinbergRankThree.Frame
