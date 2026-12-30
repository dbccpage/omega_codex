import Gln.GaussianModel.SteinbergForms.Variety.Defs
import Gln.GaussianModel.SteinbergForms.Variety.Cell.Tiles
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
noncomputable section
namespace SteinbergForms.Frame
open GaussianFoundations GaussianFoundations.Galois Maass Cell Filter Topology Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : DimGroup} {P : Type} [MulAction G P] {I : Type*} {ψ φ A B C : Cell G} {ε : ℝ}
  (T T' : Frame Ω G P) (x : P)

theorem rk_pos : 0 < rk T.space := T.rk_space ▸ mul_pos T.unit_pos (G.vol_pos T.width_pos)

theorem space_ne_bot : T.space ≠ ⊥ := rk_eq_zero.not.1 T.rk_pos.ne'

@[gcongr] theorem K_anti (l : ψ ≤ φ) : T.K x φ ≤ T.K x ψ := by rw [← sup_of_le_right l, T.K_sup]; exact inf_le_left

@[simp] theorem K_le (ψ) : T.K x ψ ≤ T.space := T.K_zero x ▸ T.K_anti x bot_le

theorem K_finsetSup (s : Finset I) (ψ : I → Cell G) : T.K x (s.sup ψ) = T.space ⊓ s.inf fun i => T.K x (ψ i) := by
  induction s using Finset.cons_induction with
  | empty => simp [T.K_zero]
  | cons i s _ ih => rw [sup_cons, inf_cons, T.K_sup, ih, inf_left_comm]

theorem excess_space_le₂ (ψ) : exc T.space (T.K x ψ) ≤ T.unit * ψ.area := by simpa [T.K_zero] using T.exc_le x (bot_le (a := ψ))

theorem excess_kernel_le_area_sub (ψ φ) : exc (T.K x ψ) (T.K x φ) ≤ T.unit * ((ψ ⊔ φ).area - ψ.area) :=
  (excess_mono₃ le_rfl (T.K_anti x le_sup_right)).trans (T.exc_le x le_sup_left)

theorem dist_K_le (ψ φ) : dist (T.K x ψ) (T.K x φ) ≤ T.unit * ψ.areaDist φ := by
  grw [dist_eq_excess_add_excess, excess_kernel_le_area_sub, excess_kernel_le_area_sub, areaDist_eq, sup_comm φ]; linarith

theorem dist_K_of_le (l : ψ ≤ φ) : dist (T.K x ψ) (T.K x φ) ≤ T.unit * (φ.area - ψ.area) := areaDist_of_le l ▸ T.dist_K_le ..

theorem eventually_K {l : Filter I} {φ : I → Cell G} (t : Tendsto (fun i => (φ i).areaDist ψ) l (𝓝 0)) (e : 0 < ε) :
    ∀ᶠ i in l, ∀ x, dist (T.K x (φ i)) (T.K x ψ) < ε :=
  ((t.const_mul T.unit).eventually_lt_const (u := ε) (by simpa)).mono fun _ h x => (T.dist_K_le x ..).trans_lt h

theorem tendsto_K {l : Filter I} {φ : I → Cell G} (t : Tendsto (fun i => (φ i).areaDist ψ) l (𝓝 0)) :
    Tendsto (fun i => T.K x (φ i)) l (𝓝 (T.K x ψ)) := Metric.tendsto_nhds.2 fun _ e => (T.eventually_K t e).mono fun _ h => h x

theorem continuous_K_smul (ψ) : Continuous fun g : G => T.K (g • x) ψ := by
  simp only [T.K_smul]; exact continuous_iff_continuousAt.2 fun g => T.tendsto_K x (ψ.tendsto_areaDist_about g)

theorem continuous_K_translate (ψ : Cell G) : Continuous fun g : G => T.K x (g • ψ) :=
  continuous_iff_continuousAt.2 fun g => T.tendsto_K x (ψ.tendsto_areaDist_translate g)

theorem tendsto_K_lower (ψ : Cell G) : Tendsto (fun δ => T.K x (ψ.lower δ)) (𝓝 0) (𝓝 (T.K x ψ)) := by
  simpa using T.tendsto_K x ψ.tendsto_areaDist_lower

theorem eventually_K_lower (ψ : Cell G) (e : 0 < ε) : ∀ᶠ δ in 𝓝 0, ∀ x, dist (T.K x (ψ.lower δ)) (T.K x ψ) < ε := by
  simpa using T.eventually_K ψ.tendsto_areaDist_lower e

theorem eventually_K_smul (ψ) (e : 0 < ε) : ∀ᶠ g : G in 𝓝 1, ∀ x, dist (T.K (g • x) ψ) (T.K x ψ) < ε := by
  simpa [T.K_smul] using T.eventually_K (ψ.tendsto_areaDist_about 1) e

theorem eventually_K_translate (ψ : Cell G) (e : 0 < ε) : ∀ᶠ g : G in 𝓝 1, ∀ x, dist (T.K x (g • ψ)) (T.K x ψ) < ε := by
  simpa using T.eventually_K (ψ.tendsto_areaDist_translate 1) e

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

theorem box_smul (g : G) (A B : Cell G) : T.box T' (g • x) A B = T.box T' x (A.about g) (B.about g) := by simp only [box, K_smul]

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

theorem excess_box_eq_mul (d : Disjoint T.sites T'.sites) (x A B) :
    exc (T.space ⊓ T'.space) (T.box T' x A B) = exc T.space (T.K x A) * exc T'.space (T'.K x B) := by
  simpa [T.K_zero, box] using excess_layer_box d x (bot_le (a := A)) x B

theorem box_sup_left (d : Disjoint T.sites T'.sites) (x A C B) : T.box T' x (A ⊔ C) B = T.box T' x A B ⊓ T.box T' x C B := by
  have i (A) := On.indep (T.on_K x A) T'.on_space d
  have e (A) : T.box T' x A B = T.space ⊓ (⊤ ⊓ T'.K x B ⊔ T.K x A ⊓ T'.space) := by
    rw [top_inf_eq, ← inf_sup_assoc_of_le _ (inf_le_left.trans (T.K_le x A)), box, sup_comm]
  rw [e, e, e, T.K_sup, isProduct_inf.layer_inf (i A) (indep_K d ..) (i C) (indep_K d ..) (T'.K_le x B), inf_inf_distrib_left]

theorem box_sup_right (d : Disjoint T.sites T'.sites) (x A B C) : T.box T' x A (B ⊔ C) = T.box T' x A B ⊓ T.box T' x A C := by
  simp only [T'.box_comm T, box_sup_left d.symm]

theorem le_box_of_boxes (d : Disjoint T.sites T'.sites) {X x} (z : X ≤ T.space ⊓ T'.space) {V : Set G} (n : V ∈ 𝓝 1)
    (h : ∀ (β : Cell G) u a, (u, a) ∈ B → (∀ v b, (v, b) ∈ β → v * u⁻¹ ∈ V ∧ b ≤ a) → X ≤ T.box T' x A β) : X ≤ T.box T' x A B :=
  le_box_of_lower fun _ p => let ⟨_, l, k⟩ := B.exists_boxes n p
    (T.box_anti T' x le_rfl l).trans' (Finset.sup_induction (p := fun B => X ≤ T.box T' x A B) (by simpa using z)
      (fun _ a _ b => box_sup_right d .. ▸ le_inf a b) fun β m => let ⟨u, a, k⟩ := k β m; h β u a k.1 k.2)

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
  obtain ⟨u, a, m⟩ := ne_zero.1 a
  rw [show B = 0 from Cell.le_zero.1 fun _ k => i _ _ _ _ m k]
  simp

@[simp] theorem D_star (ψ : Cell G) : T'.D T ψ.star = T.D T' ψ := by
  simp only [D, inGraphs_star, T.box_comm T', inf_comm T'.space]; exact congrArg _ (iInf_congr fun _ => iInf_comm)

theorem D_move (g ψ) : (T.move g).D (T'.move g) ψ = perm g (T.D T' ψ) := by simp [D, box]

theorem D_map (j : SitedFieldEmbedding Ω Ω') (ψ) : (T.map j).D (T'.map j) ψ = j (T.D T' ψ) := by simp [D, box]

theorem D_translate (g h : G) (ψ : Cell G) : (T.translate g).D (T'.translate h) ψ = T.D T' ((h • ψ).about g⁻¹) := by
  refine eq_of_forall_le_iff fun X => ?_
  rw [le_D, le_D]
  refine and_congr .rfl (forall_congr' fun x => .symm ?_)
  rw [(MulAction.surjective g).forall]
  refine forall_congr' fun A => ?_
  rw [(MulAction.surjective h).forall]
  simp only [inGraphs_translate, box, translate_K, translate_space]

theorem D_translate_left (g : G) (ψ : Cell G) : (T.translate g).D T' ψ = T.D T' (ψ.about g⁻¹) := by simpa using T.D_translate T' g 1 ψ

theorem D_translate_right (g : G) (ψ : Cell G) : T.D (T'.translate g) ψ = T.D T' (g • ψ) := by simpa using T.D_translate T' 1 g ψ

theorem tendsto_D_lower (ψ : Cell G) : Tendsto (fun δ => T.D T' (ψ.lower δ)) (𝓝 0) (𝓝 (T.D T' ψ)) := by
  have l (δ) := T.D_anti T' (ψ.lower_le_self δ)
  have e : T.D T' ψ = ⨅ δ : {δ : ℝ // 0 < δ}, T.D T' (ψ.lower δ) := le_antisymm (le_iInf fun _ => l _)
    (le_D.2 ⟨iInf_le_of_le 1 (T.D_le ..), fun x A B i => le_box_of_lower fun δ d => iInf_le_of_le ⟨δ, d⟩ (T.D_le_box T' x (i.lower δ))⟩)
  rw [e] at l ⊢
  exact tendsto_iInf_of_eventually (fun δ => (eventually_le_nhds δ.2).mono fun _ h => by gcongr) (.of_forall l)

variable {T T'} in
theorem D_sup (d : Disjoint T.sites T'.sites) (ψ φ) : T.D T' (ψ ⊔ φ) = T.D T' ψ ⊓ T.D T' φ := by
  have z : T.D T' ψ ⊓ T.D T' φ ≤ _ := inf_le_of_left_le (T.D_le ..)
  refine le_antisymm (le_inf (T.D_anti _ le_sup_left) (T.D_anti _ le_sup_right)) (le_D.2 ⟨z, fun x A B i => le_box_of_lower fun δ p => ?_⟩)
  obtain ⟨⟨V, W⟩, ⟨v, w⟩, h⟩ := ((𝓝 (1 : G)).basis_sets.prod_nhds (𝓝 (1 : G)).basis_sets).eventually_iff.1
    ((ψ.inside_lower p).eventually.and (φ.inside_lower p).eventually)
  refine le_box_of_boxes d z v fun β v b m k => ?_
  rw [T'.box_comm T]
  refine le_box_of_boxes d.symm (z.trans (inf_comm _ _).le) (inv_mem_nhds_one G w) fun α u a n l => ?_
  rw [T.box_comm T']
  have c (ψ : Cell G) (h : ∀ g ∈ V ×ˢ W, (g.1 • (ψ.lower δ).about g.2).Inside ψ) (m : (v * u⁻¹, a + b) ∈ ψ.lower δ) : InGraphs ψ α β :=
    fun u' v' _ _ p q => by
      refine (h (v' * v⁻¹, (u' * u⁻¹)⁻¹) ⟨(k _ _ q).1, (l _ _ p).1⟩).le ?_
      rw [mem_translate, mem_about, show (v' * v⁻¹)⁻¹ * (v' * u'⁻¹) * (u' * u⁻¹)⁻¹⁻¹ = v * u⁻¹ by group]
      exact mem_of_le m ((pos p).add (pos q).le) (add_le_add (l _ _ p).2 (k _ _ q).2)
  obtain ⟨q, r | r⟩ := i.lower δ _ _ _ _ n m
  exacts [inf_le_of_left_le (T.D_le_box T' x (c ψ (fun _ g => (h g).1) ⟨q, r⟩)), inf_le_of_right_le (T.D_le_box T' x (c φ (fun _ g => (h g).2) ⟨q, r⟩))]

end SteinbergForms.Frame
