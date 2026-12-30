import Gln.GaussianModel.SteinbergForms.Variety.Frames.Kernels

noncomputable section

namespace SteinbergForms
open GaussianFoundations Maass Filter Topology MeasureTheory Set

structure OpenHom (H G : DimGroup) extends H →* G where
  isOpenEmbedding : IsOpenEmbedding toMonoidHom
  m_eq : H.m = G.m
  comap_volume : volume.comap toMonoidHom = volume

namespace OpenHom
variable {H G : DimGroup} (f : OpenHom H G) {ψ φ A B : Cell H} {u : G} {a : Width}

instance : CoeFun (OpenHom H G) fun _ => H → G := ⟨fun f => f.toMonoidHom⟩

def twist (α : H ≃ₜ* H) (m : MeasurePreserving α) : OpenHom H G where
  toMonoidHom := f.toMonoidHom.comp α.toMonoidHom
  isOpenEmbedding := f.isOpenEmbedding.comp α.toHomeomorph.isOpenEmbedding
  m_eq := f.m_eq
  comap_volume := Measure.ext fun s _ => by
    have e : MeasurableEmbedding α := α.toHomeomorph.measurableEmbedding
    refine ((f.isOpenEmbedding.measurableEmbedding.comp e).comap_apply ..).trans ?_
    rw [image_comp, ← f.isOpenEmbedding.measurableEmbedding.comap_apply, f.comap_volume, ← m.measure_preimage_emb e, e.injective.preimage_image]

@[simp] theorem twist_apply (α m g) : f.twist α m g = f (α g) := rfl
@[simp] theorem inj {g h} : f g = f h ↔ g = h := f.isOpenEmbedding.injective.eq_iff

theorem isClosedEmbedding : IsClosedEmbedding f := ⟨f.isOpenEmbedding.1, f.range.isClosed_of_isOpen f.isOpenEmbedding.2⟩

theorem isClosedEmbedding_map : IsClosedEmbedding (Prod.map f (id : Width → _)) :=
  ⟨f.isOpenEmbedding.1.prodMap .id, by simpa using f.isClosedEmbedding.2.prod isClosed_univ⟩

def push (ψ : Cell H) : Cell G where
  carrier := Prod.map f id '' ψ
  isOpen' := (f.isOpenEmbedding.prodMap .id).isOpenMap _ ψ.isOpen
  bounded' := ⟨_, ψ.isCompact.image f.isClosedEmbedding_map.continuous, image_mono subset_closure⟩
  pos' := by rintro _ _ ⟨⟨u, a⟩, m, ⟨⟩⟩; exact Cell.pos m
  lower' m p l := by
    obtain ⟨⟨u, a⟩, k, ⟨⟩⟩ := (f.isClosedEmbedding_map.closure_image_eq _).le m
    exact ⟨_, Cell.mem_of_lt k p l, rfl⟩

def pull (ψ : Cell G) : Cell H :=
  have c := f.isClosedEmbedding_map
  ⟨Prod.map f id ⁻¹' ψ, ψ.isOpen.preimage c.continuous, ⟨_, c.isCompact_preimage ψ.isCompact, preimage_mono subset_closure⟩, Cell.pos (ψ := ψ),
    fun m => Cell.mem_of_lt (ψ := ψ) (c.continuous.closure_preimage_subset _ m)⟩

theorem mem_push : (u, a) ∈ f.push ψ ↔ ∃ v, (v, a) ∈ ψ ∧ f v = u :=
  ⟨by rintro ⟨⟨u, a⟩, m, ⟨⟩⟩; exact ⟨u, m, rfl⟩, by rintro ⟨v, m, rfl⟩; exact ⟨_, m, rfl⟩⟩

@[simp] theorem apply_mem_push {u} : (f u, a) ∈ f.push ψ ↔ (u, a) ∈ ψ := by simp [mem_push]
@[simp] theorem mem_pull {ψ u} : (u, a) ∈ f.pull ψ ↔ (f u, a) ∈ ψ := .rfl
@[simp] theorem push_zero : f.push 0 = 0 := by ext; simp [mem_push]
theorem push_sup (ψ φ) : f.push (ψ ⊔ φ) = f.push ψ ⊔ f.push φ := by ext; simp [mem_push, or_and_right, exists_or]
theorem push_mono (l : ψ ≤ φ) : f.push ψ ≤ f.push φ := fun _ ⟨p, m, e⟩ => ⟨p, l m, e⟩
theorem push_scale (t : Width) (ψ) : f.push (t • ψ) = t • f.push ψ := by ext; simp [mem_push, and_assoc]
theorem push_smul (t : ℝ) (ψ) : f.push (t • ψ) = t • f.push ψ := f.push_scale _ ψ

theorem push_about (ψ : Cell H) (g) : f.push (ψ.about g) = (f.push ψ).about (f g) := by
  ext; rw [mem_push, (Group.mulRight_bijective g).2.exists]; simp [mem_push, eq_mul_inv_iff_mul_eq]

theorem push_translate (g : H) (ψ) : f.push (g • ψ) = f g • f.push ψ := by
  ext; rw [mem_push, (Group.mulLeft_bijective g).2.exists]; simp [mem_push, eq_inv_mul_iff_mul_eq]

theorem push_sub (ψ φ) : f.push (ψ - φ) = f.push ψ - f.push φ := by
  refine Cell.ext fun u a => ⟨fun m => ?_, fun m => ?_⟩
  · obtain ⟨v, h, rfl⟩ := f.mem_push.1 m; simpa [Cell.mem_sub] using h
  · obtain ⟨-, _, -, -, h⟩ := Cell.mem_sub.1 m
    obtain ⟨v, -, rfl⟩ := f.mem_push.1 h; simpa [Cell.mem_sub] using m

@[simp] theorem peak_push (ψ) : (f.push ψ).peak = ψ.peak :=
  le_antisymm (Cell.peak_le ψ.peak_nonneg fun _ _ m => (f.mem_push.1 m).elim fun _ h => Cell.le_peak h.1)
    (Cell.peak_le (Cell.peak_nonneg _) fun _ _ m => Cell.le_peak (f.apply_mem_push.2 m))

@[simp] theorem supp_push (ψ) : (f.push ψ).supp = f '' ψ.supp := by
  rw [Cell.supp, Cell.supp, ← f.isClosedEmbedding.closure_image_eq]; congr 1; ext; simp only [mem_push, mem_image]; grind

@[simp] theorem area_push (ψ) : (f.push ψ).area = ψ.area := by
  have o : G.orders = H.orders := by simp only [DimGroup.orders, DimGroup.order, f.m_eq]
  have e := f.isOpenEmbedding.measurableEmbedding
  have m : MeasurePreserving f volume (volume.restrict (range f)) := ⟨e.measurable, f.comap_volume ▸ e.map_comap _⟩
  have k := (m.prod (.id H.orders)).measure_preimage (f.push ψ).isOpen.nullMeasurableSet
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_eq_self _ (by rintro _ ⟨p, -, rfl⟩; simp)] at k
  simp only [Cell.area, Measure.real, DimGroup.jets, o, ← k]
  congr 2; exact f.isClosedEmbedding_map.injective.preimage_image _

theorem push_pull {ψ : Cell G} (h : ∀ u a, (u, a) ∈ ψ → u ∈ f.range) : f.push (f.pull ψ) = ψ :=
  Cell.ext fun u a => f.mem_push.trans ⟨by rintro ⟨v, m, rfl⟩; exact m, fun m => by obtain ⟨v, rfl⟩ := h u a m; exact ⟨v, m, rfl⟩⟩

@[simp] theorem inGraphs_push : InGraphs (f.push ψ) (f.push A) (f.push B) ↔ InGraphs ψ A B := by
  refine ⟨fun h u v a b p q => f.apply_mem_push.1 (by simpa using h _ _ a b (f.apply_mem_push.2 p) (f.apply_mem_push.2 q)), fun h _ _ a b p q => ?_⟩
  obtain ⟨u, r, rfl⟩ := f.mem_push.1 p
  obtain ⟨v, s, rfl⟩ := f.mem_push.1 q
  simpa using f.apply_mem_push.2 (h u v a b r s)

theorem margin_push (h : ψ.Margin A B) : (f.push ψ).Margin (f.push A) (f.push B) := fun _ _ a b p q => by
  obtain ⟨u, r, rfl⟩ := f.mem_push.1 p
  obtain ⟨v, s, rfl⟩ := f.mem_push.1 q
  simpa using f.apply_mem_push.2 (h u v a b r s)

variable {Ω : Lin} [Tensor Ω] {P : Type} [MulAction G P]

@[nolint unusedArguments] def Points (_f : OpenHom H G) (P : Type) : Type := P

def pt : f.Points P ≃ P := .refl P

instance instMulActionCarrierPoints : MulAction H (f.Points P) := .compHom P f.toMonoidHom

@[simp] theorem pt_smul (g : H) (x : f.Points P) : f.pt (g • x) = f g • f.pt x := rfl

@[simps space K unit sites] def frame (T : Frame Ω G P) : Frame Ω H (f.Points P) :=
  { T with
    K x ψ := T.K (f.pt x) (f.push ψ)
    on_K _ _ := T.on_K ..
    rk_space := by simp only [T.rk_space, DimGroup.vol, f.m_eq]
    K_zero := by simp [T.K_zero]
    K_sup := by simp [push_sup, T.K_sup]
    K_smul := by simp [push_about, T.K_smul]
    exc_le x _ _ l := by simpa using T.exc_le (f.pt x) (f.push_mono l) }

variable (T T' : Frame Ω G P)

@[simp] theorem frame_width : (f.frame T).width = T.width := rfl

theorem frame_translate (g) : (f.frame T).translate g = f.frame (T.translate (f g)) := Frame.ext rfl (by simp [funext_iff, push_translate]) rfl rfl rfl

@[simp] theorem frame_box (x A B) : (f.frame T).box (f.frame T') x A B = T.box T' (f.pt x) (f.push A) (f.push B) := rfl

variable (Ω P) in
theorem exists_box {A B : Cell G} (h : InGraphs (f.push ψ) A B) :
    ∃ (A' B' : _) (g : G), InGraphs ψ A' B' ∧ 
      ∀ (T T' : Frame Ω G P) (t : Width) x, T.box T' (g • x) (t • f.push A') (t • f.push B') = T.box T' x (t • A) (t • B) := by
  by_cases z : A = 0 ∨ B = 0
  · exact ⟨0, 0, 1, by simp [InGraphs], by obtain rfl | rfl := z <;> simp⟩
  obtain ⟨u, a, p⟩ := Cell.ne_zero.1 (not_or.1 z).1
  obtain ⟨v, b, q⟩ := Cell.ne_zero.1 (not_or.1 z).2
  have k {u v a b} (p : (u, a) ∈ A) (q : (v, b) ∈ B) : v * u⁻¹ ∈ f.range := (f.mem_push.1 (h u v a b p q)).imp fun _ => And.right
  have x := f.push_pull (ψ := A.about u⁻¹) fun w c m => by simpa [mul_assoc] using mul_mem (inv_mem (k (Cell.mem_about.1 m) q)) (k p q)
  have y := f.push_pull (ψ := B.about u⁻¹) fun w c m => by simpa using k p (Cell.mem_about.1 m)
  refine ⟨f.pull (A.about u⁻¹), f.pull (B.about u⁻¹), u, f.inGraphs_push.1 ?_, by simp [x, y, Frame.box_smul, Cell.about_about, Cell.scale_about]⟩
  rw [x, y]
  exact fun _ _ _ _ p q => by simpa [mul_assoc] using h _ _ _ _ (Cell.mem_about.1 p) (Cell.mem_about.1 q)

@[simp] theorem frame_D [Complete Ω] (ψ) : (f.frame T).D (f.frame T') ψ = T.D T' (f.push ψ) := by
  refine le_antisymm (Frame.le_D.2 ⟨(f.frame T).D_le _ ψ, fun x A B i => ?_⟩)
    (Frame.le_D.2 ⟨T.D_le T' _, fun x _ _ i => T.D_le_box T' (f.pt x) (f.inGraphs_push.2 i)⟩)
  obtain ⟨A, B, g, i, e⟩ := f.exists_box Ω P i
  exact ((f.frame T).D_le_box (f.frame T') (f.pt.symm (g • x)) i).trans_eq (by simpa using e T T' 1 x)

end OpenHom
end SteinbergForms
