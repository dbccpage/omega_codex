import Gln.GaussianModel.MaassForms.Curve.Ideals

noncomputable section

namespace Maass

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {k : Lin} [Tensor k] {G G' : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G' P']

variable (P P') in
structure HaarGroup.Level.Quotient (l : G.Level G') where
  proj : P' → P
  surjective : Surjective proj
  proj_smul {g} (y) : g ∈ l.dom → proj (g • y) = l.proj g • proj y
  exists_smul {y y'} : proj y = proj y' → ∃ g ∈ l.dom, l.proj g = 1 ∧ g • y = y'
  free {g} {y : P'} : g ∈ l.dom → l.proj g = 1 → g • y = y → g = 1

namespace HaarGroup.Level.Quotient

variable (G P) in
@[simps] def rescale (t : ℝ) (p : 0 < t) : (ofEquiv (.refl G) t p).Quotient P P :=
  ⟨id, surjective_id, fun _ _ => rfl, fun h => ⟨1, trivial, rfl, by simpa using h⟩, fun _ h _ => h⟩

variable {l : G.Level G'} (q : l.Quotient P P')

theorem exists_lift {u : G} {x y} (h : u • q.proj x = q.proj y) : ∃ g ∈ l.dom, l.proj g = u ∧ g • x = y := by
  obtain ⟨g, m, rfl⟩ := l.surjective u
  obtain ⟨u, n, o, e⟩ := q.exists_smul ((q.proj_smul x m).trans h)
  exact ⟨u * g, mul_mem n m, by simp [l.map_mul n m, o], by rwa [mul_smul]⟩

def pull (E : Divisor G P) : Divisor G' P' := ⟨fun y => l.thickness * E (q.proj y), fun _ => mul_nonneg l.pos.le (E.nonneg _), fun x => continuous_iff_continuousAt.2 fun g => by
  have c := (l.continuousOn.continuousAt l.dom.mem_nhds_one).comp_of_eq (continuous_mul_const g⁻¹).continuousAt (mul_inv_cancel g)
  refine (((E.continuous_orbit (q.proj (g • x))).continuousAt.comp c).const_mul l.thickness).congr ?_
  filter_upwards [(continuous_mul_const g⁻¹).tendsto' g 1 (mul_inv_cancel g) l.dom.mem_nhds_one] with u m
  simp [← q.proj_smul _ m, smul_smul], by
  obtain ⟨K, F, c, f, h⟩ := E.eventually_zero
  refine ⟨_, _, l.isCompact_preimage c, f.image (surjInv q.surjective), fun y n => ?_⟩
  obtain ⟨u, k, x, m, o⟩ := h (right_ne_zero_of_mul n)
  obtain ⟨g, d, rfl, e⟩ := q.exists_lift (u := u) (x := surjInv q.surjective x) (y := y) (by rwa [surjInv_eq q.surjective])
  exact ⟨g, ⟨d, k⟩, _, ⟨x, m, rfl⟩, e⟩⟩

@[simp] theorem pull_apply (E y) : q.pull E y = l.thickness * E (q.proj y) := rfl
@[simp] theorem pull_zero : q.pull 0 = 0 := by ext; simp
theorem pull_add (E E') : q.pull (E + E') = q.pull E + q.pull E' := by ext; simp [mul_add]
theorem pull_sup (E E') : q.pull (E ⊔ E') = q.pull E ⊔ q.pull E' := by ext; simp [mul_max_of_nonneg, l.pos.le]
theorem pull_smul (c : ℝ) (E) : q.pull (c • E) = c • q.pull E := by ext; simp [mul_left_comm]
theorem pull_translate {g} (m : g ∈ l.dom) (E) : q.pull (l.proj g • E) = g • q.pull E := by ext; simp [q.proj_smul, m, l.proj_inv]

variable [Points G P] [Points G' P']

theorem pull_about (ψ : Profile G) (y) : q.pull (ψ.about (q.proj y)) = (l.profile ψ).about y := by
  ext x
  refine (mul_finsum_mem (s := {u : G | u • q.proj y = q.proj x}) ψ l.thickness).trans ?_
  refine (finsum_mem_eq_of_bijOn (s := {g | g • y = x} ∩ l.dom) (t := {u : G | u • q.proj y = q.proj x}) l.proj ⟨?_, ?_, ?_⟩
    (f := l.profile ψ) (g := (l.thickness * ψ ·)) fun g m => l.profile_of_mem ψ m.2).symm.trans (finsum_mem_inter_support_eq' _ _ {g | g • y = x} fun g n =>
      and_iff_left (l.profile_pos.1 (Divisor.apply_pos.2 n)).1)
  · exact fun g m => (q.proj_smul y m.2).symm.trans (congrArg _ m.1)
  · rintro g ⟨a : g • y = x, m : g ∈ l.dom⟩ u ⟨b : u • y = x, n : u ∈ l.dom⟩ e
    exact inv_mul_eq_one.1 (q.free (y := y) (mul_mem (inv_mem m) n) (by simp [l.map_mul, l.proj_inv, m, n, e]) (by simp [mul_smul, b, ← a]))
  · exact fun u e => (q.exists_lift e).imp fun g h => ⟨⟨h.2.2, h.1⟩, h.2.1⟩
@[simp] theorem mass_pull (E) : (q.pull E).mass = l.scale * E.mass := by
  obtain ⟨n, α, x, -, rfl⟩ := E.exists_cells univ_mem
  obtain ⟨x, rfl⟩ := q.surjective.comp_left x
  rw [show q.pull (∑ i, _) = ∑ i, q.pull _ from map_sum (AddMonoidHom.mk ⟨q.pull, q.pull_zero⟩ q.pull_add) ..]
  simp [pull_about, Finset.mul_sum]
theorem isBox_pull {ψ : Profile G} {A B} (h : IsBox ψ A B) : IsBox (l.profile ψ) (q.pull A) (q.pull B) := fun y x => by
  simpa [← q.pull_about, ← mul_add, l.pos] using h (q.proj y) (q.proj x)

@[simps] def frame (T : Frame k G' P') : Frame k G P :=
  ⟨fun E => T.K (q.pull E), T.width / l.scale, T.unit * l.scale, T.sites, mul_pos T.unit_pos l.scale_pos, T.countable, fun _ => T.on_K _,
    fun E => by simp [T.rk_K, mul_assoc, mul_max_of_nonneg _ _ l.scale_pos.le, mul_sub, mul_div_cancel₀ _ l.scale_pos.ne'], by simp [pull_sup, T.K_sup]⟩

theorem maps (T : Frame k G' P') (y) : l.Maps id (q.frame T) (q.proj y) T y := ⟨(mul_div_cancel₀ _ l.scale_pos.ne').symm, by simp [pull_about]⟩
theorem frame_sub (T : Frame k G' P') (E) : (q.frame T).sub E = q.frame (T.sub (q.pull E)) := by
  apply Frame.ext <;> simp [funext_iff, pull_add, sub_div, l.scale_pos.ne']
theorem frame_translate (T : Frame k G' P') {g} (m : g ∈ l.dom) : (q.frame T).translate (l.proj g) = q.frame (T.translate g) := by
  apply Frame.ext <;> simp [funext_iff, q.pull_translate m]
@[simp] theorem box_frame (T T' : Frame k G' P') (A B) : (q.frame T).box (q.frame T') A B = T.box T' (q.pull A) (q.pull B) := by simp [Frame.box]

variable [Complete k] [IsRich k] (C : Curve k G' P') {T T' : Frame k G' P'}

theorem D_frame (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) (ψ) : (q.frame T).D (q.frame T') ψ = T.D T' (l.profile ψ) := by
  refine le_antisymm (Curve.le_D_of_far m m' d (by simpa using (q.frame T).D_le (q.frame T') ψ) fun η p => frequently_iff.2 fun s => ?_)
    ((Frame.le_D ..).2 fun A B h => q.box_frame T T' A B ▸ T.D_le_box T' (q.isBox_pull h))
  obtain ⟨δ, pos, small⟩ := (((ψ.tendsto_mass_lower.const_sub ψ.mass).const_mul (T.unit * T'.unit * l.scale)).eventually_le_const (u := η) (by simpa)).exists_gt
  obtain ⟨c, share⟩ := l.thin_share s
  obtain ⟨α, ⟨β, s, b, -⟩, box⟩ := (share.and (ψ.thin_isBox (P := P) pos)).exists
  refine ⟨β, s, .of_forall fun y => ?_⟩
  have e (A B) : T.box T' A B = T'.mark B (T.K A) ⊓ T.K 0 := by
    rw [Frame.mark, sup_comm, sup_inf_assoc_of_le _ (inf_le_left.trans (T.K_le A))]; simp [Frame.box, inf_comm]
  have le := l.profile_mono (show ψ.lower δ ≤ ψ from Divisor.le_def.2 (by simp))
  have o (A) := On.compl (T.on_K A) d.symm
  have tri := T'.jets_triangle (o ((l.profile (ψ.lower δ)).about y)) (o ((l.profile ψ).about y)) (β.about y) (T'.mark (β.about y) (T.K ((l.profile (ψ.lower δ)).about y)))
  have u := T'.unit_pos; have := β.mass_nonneg
  grw [Frame.jets, Frame.jets, excess_self₃, div_le_iff₀ u, Divisor.mass_about, T.excess_kernel_le, Divisor.mass_sub (Divisor.about_mono le y)] at tri
  grw [Frame.D_le_box _ _ (box (q.proj y)), box_frame, pull_about, pull_about, e, e, excess_inf_right_le, Morphisms.mark_anti (Divisor.about_mono b y), tri, ← small]
  simp; linarith

theorem exists_nhd : ∃ V ∈ 𝓝 (1 : G), ∀ T ∈ C.frames, ∀ T' ∈ C.frames, Disjoint T.sites T'.sites →
    (q.frame T).Compatible (C.bound * l.thickness / l.scale) V (q.frame T') := by
  obtain ⟨V, n, inj⟩ := exists_injOn_smul G P
  have s := l.scale_pos
  refine ⟨V, n, fun T m T' m' d ψ => ⟨T.D T' (l.profile ψ), fun F F' w w' => ?_⟩⟩
  rw [frame_width, lt_div_iff₀' s, ← q.mass_pull] at w w'
  rw [frame_sub, frame_sub]
  refine ⟨fun h => ?_, ?_, fun {E A} v a b le h => ?_⟩
  · simpa [Curve.D_sub m m' d, inf_comm] using (T.sub (q.pull F)).D_le_box (T'.sub (q.pull F')) (q.isBox_pull h)
  · convert Curve.excess_diagonal_le₂ m m' d (l.profile ψ) w.le w'.le using 1 <;> simp [l.integral_sq]
    field_simp
  rw [frame_width, lt_div_iff₀' s, ← q.mass_pull] at b
  have le : q.pull A ≤ q.pull E := fun y => mul_le_mul_of_nonneg_left (le _) l.pos.le
  have free {u} (p : 0 < ψ u) (x : P) := ψ.about_eq_single fun g o => inj x (v (subset_tsupport ψ o.ne')) (v (subset_tsupport ψ p.ne'))
  refine ((excess_mono₃ ?_ ((T.D_sub_le T' ..).trans inf_le_left)).trans (Curve.excess_box_le (E := q.pull E) (C.sub_mem m (q.pull F)) (C.sub_mem m' (q.pull F')) d
    (sub_nonneg.2 w.le) ((Divisor.mass_mono le).trans b.le) (fun x y => ?_) fun u x p _ => ?_)).trans_eq ?_
  · rw [box_frame, Frame.box, Frame.box]; gcongr
  · simp only [← q.pull_about, pull_apply, ← mul_add, mul_pos_iff_of_pos_left l.pos, mul_le_mul_iff_right₀ l.pos, Divisor.about_pos]
    rintro ⟨u, p, e⟩ z
    rw [← e, free p]; exact (h u _ p z).trans (min_le_left ..)
  · obtain ⟨d, p⟩ := l.profile_pos.1 p
    rw [← q.pull_about, pull_apply, q.proj_smul _ d, free p, l.profile_of_mem _ d]
  · simp [l.integral_sq]; field_simp

@[simps frames bound] def curve : Curve k G P := ⟨q.frame '' C.frames, C.bound * l.thickness / l.scale, (q.exists_nhd C).choose,
  div_nonneg (mul_nonneg C.bound_nonneg l.pos.le) l.scale_pos.le,
  (q.exists_nhd C).choose_spec.1, fun w => let ⟨T, m, h⟩ := C.unbounded (w * l.scale); ⟨_, ⟨T, m, rfl⟩, (le_div_iff₀ l.scale_pos).2 h⟩,
  by rintro _ ⟨T, m, rfl⟩ E; exact ⟨_, C.sub_mem m _, (q.frame_sub T E).symm⟩,
  by rintro _ ⟨T, m, rfl⟩ g; obtain ⟨g, d, rfl⟩ := l.surjective g; exact ⟨_, C.translate_mem m g, (q.frame_translate T d).symm⟩,
  by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, C.move_mem m g, rfl⟩,
  by rintro _ _ ⟨T, m, rfl⟩ ⟨T', m', rfl⟩; exact (q.exists_nhd C).choose_spec.2 T m T' m'⟩

@[simps] def hom (τ : P → P') (h : ∀ y, q.proj (τ y) = y) : (q.curve C).Hom C := ⟨.id k, l, τ,
  by rintro _ ⟨T, m, rfl⟩; exact ⟨T, m, fun y => by have := q.maps T (τ y); rwa [h] at this⟩⟩

end HaarGroup.Level.Quotient

end Maass
