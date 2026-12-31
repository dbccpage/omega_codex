import Gln.GaussianModel.SteinbergRankThree.Surface.Sections
import Gln.GaussianModel.SteinbergRankThree.Surface.Jets
import Gln.GaussianModel.SteinbergRankThree.Surface.Frames
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section

namespace SteinbergRankThree.Surface.Var
open Filter Topology GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Surface Ω G P} (v : S.Var) {T T' : Frame Ω G P} {A B : Ω.Sub κ} {C : Ω.Sub Unit} {Z : Set Site} {c d w : ℝ} {α β φ : Profile G}

structure Gauge where
  frames : Set (Frame Ω G P)
  move_mem {T : Frame Ω G P} : T ∈ frames → ∀ g, T.move g ∈ frames
  f (T : Frame Ω G P) {κ : Type} [Finite κ] : Ω.Sub κ → ℝ
  copy {T : Frame Ω G P} {κ : Type} [Finite κ] {A : Ω.Sub κ} (g) : T ∈ frames → v.dom T A → f (T.move g) (perm g A) = f T A
  const {T : Frame Ω G P} {κ : Type} [Finite κ] {A : Ω.Sub κ} : T ∈ frames → v.const A → On T.sitesᶜ A → f T A = 0
  inf {T : Frame Ω G P} {κ : Type} [Finite κ] {A B : Ω.Sub κ} : T ∈ frames → v.dom T A → v.dom T B → f T (A ⊓ B) ≤ f T A + f T B
  map {T : Frame Ω G P} {ι κ : Type} [Finite ι] [Finite κ] {A : Ω.Sub κ} (m : Mat κ ι) : T ∈ frames → v.dom T A → f T (A.map m) ≤ f T A
  comap {T : Frame Ω G P} {ι κ : Type} [Finite ι] [Finite κ] {A : Ω.Sub κ} (m : Mat ι κ) : T ∈ frames → v.dom T A → f T (A.comap m) ≤ f T A
  cut {T : Frame Ω G P} {Z : Set Site} {κ : Type} [Finite κ] {A : Ω.Sub κ} {C : Ω.Sub Unit} : T ∈ frames → v.dom T A → On Z A → v.const C → On (T.sites ∪ Z)ᶜ C →
    f T (A ⊓ C.pow κ) ≤ rk C * f T A

variable {v}

def Gauge.IsBoundedOnFrames (F : v.Gauge) (A : Ω.Sub κ) (c : ℝ) : Prop := v.field A ∧ ∀ T ∈ F.frames, On T.sitesᶜ A → F.f T A ≤ c

namespace Gauge.IsBoundedOnFrames
variable {F : v.Gauge}

theorem of_off (a : v.field A) (z : Z.Countable) (h : ∀ T ∈ F.frames, Disjoint T.sites Z → On T.sitesᶜ A → F.f T A ≤ c) : F.IsBoundedOnFrames A c := by
  refine ⟨a, fun T m o => ?_⟩
  have ⟨U, l, u, e⟩ := o
  obtain ⟨g, k, d⟩ := exists_copies Unit u T.countable z (Set.subset_compl_iff_disjoint_right.1 l)
  have e := e _ (k.fix ())
  rw [← F.copy (g ()) m ⟨a, o⟩, e]
  exact h _ (F.move_mem m _) (d ()).symm (by simpa [e, Equiv.image_compl] using On.image o (g ()))

theorem mono (h : F.IsBoundedOnFrames A c) (l : c ≤ d) : F.IsBoundedOnFrames A d := ⟨h.1, fun T m o => (h.2 T m o).trans l⟩
theorem const (a : v.const A) : F.IsBoundedOnFrames A 0 := ⟨v.const_le a, fun _ m o => (F.const m a o).le⟩

theorem inf (h : F.IsBoundedOnFrames A c) (k : F.IsBoundedOnFrames B d) : F.IsBoundedOnFrames (A ⊓ B) (c + d) := by
  obtain ⟨Z, z, a, b⟩ := Site.exists_large ((eventually_on A).and (eventually_on B))
  exact of_off (v.field.inf h.1 k.1) z fun T m d _ =>
    (F.inf m ⟨h.1, by sites⟩ ⟨k.1, by sites⟩).trans (add_le_add (h.2 T m (by sites)) (k.2 T m (by sites)))

theorem map (h : F.IsBoundedOnFrames A c) (f : Mat κ ι) : F.IsBoundedOnFrames (A.map f) c := by
  obtain ⟨Z, z, a⟩ := Site.exists_large (eventually_on A)
  exact of_off (v.field.map h.1) z fun T m d _ => (F.map f m ⟨h.1, by sites⟩).trans (h.2 T m (by sites))

theorem comap (h : F.IsBoundedOnFrames A c) (f : Mat ι κ) : F.IsBoundedOnFrames (A.comap f) c := by
  obtain ⟨Z, z, a⟩ := Site.exists_large (eventually_on A)
  exact of_off (v.field.comap h.1) z fun T m d _ => (F.comap f m ⟨h.1, by sites⟩).trans (h.2 T m (by sites))

theorem cut (h : F.IsBoundedOnFrames A c) (k : v.const C) (i : Indep A C) : F.IsBoundedOnFrames (A ⊓ C.pow κ) (rk C * c) := by
  obtain ⟨Z, U, z, u, e, a, b⟩ := i.exists_countable
  exact of_off (v.field.inf h.1 (v.field.pow (v.const_le k))) (z.union u) fun T m d _ =>
    (F.cut m ⟨h.1, by sites⟩ a k (by sites)).trans (mul_le_mul_of_nonneg_left (h.2 T m (by sites)) (rk_nonneg _))

theorem copy (h : F.IsBoundedOnFrames A c) (g) : F.IsBoundedOnFrames (perm g A) c := by
  refine ⟨v.field.perm_mem g h.1, fun T m o => ?_⟩
  rw [← F.copy g⁻¹ m ⟨v.field.perm_mem g h.1, o⟩]
  simpa using h.2 _ (F.move_mem m g⁻¹) (by simpa [Equiv.image_compl] using On.image o g⁻¹)

end Gauge.IsBoundedOnFrames

variable (v)

theorem dom_move (a : v.dom T A) (g) : v.dom (T.move g) (perm g A) := ⟨v.field.perm_mem g a.1, by simpa [Equiv.image_compl] using On.image a.2 g⟩

def degreeGauge (w : ℝ) : v.Gauge where
  frames := {T | T ∈ v.frames ∧ w ≤ T.width}
  move_mem m g := ⟨v.move_mem m.1 g, m.2⟩
  f T _ _ A := T.width * v.deficit T A
  copy {T} _ _ A g _ _ := by rw [deficit, v.Γ_move]; simp [deficit]
  const m c o := by rw [v.deficit_const m.1 c o, mul_zero]
  inf {T} _ _ _ _ m a b := by nlinarith [v.deficit_sup_inf m.1 a b, v.deficit_nonneg m.1 (Class.sup _ a b), T.width_pos]
  map {T} _ _ _ _ A f m a := by
    nlinarith [v.deficit_exact m.1 a f, v.deficit_nonneg m.1 (A := A ⊓ ker f) (by in_class), T.width_pos]
  comap {T} _ _ _ _ _ f m a := mul_le_mul_of_nonneg_left (v.deficit_comap_le m.1 a f) T.width_pos.le
  cut {T Z κ _ A C} m a z c o := by
    have k : On T.sitesᶜ (C.pow κ) := by sites
    rw [deficit, v.Γ_inf m.1 a ⟨v.const_le (v.const.pow c), k⟩, v.Γ_const m.1 (v.const.pow c) k, inf_comm (C.pow κ), ← inf_assoc, inf_eq_left.2 (v.Γ_le T A),
      rk_inf_pow (On.indep_compl (v.on_Γ T z) o), rk_inf_pow (On.indep_compl z (by sites)), deficit]
    exact le_of_eq (by ring)

private theorem mark_inf (x α) (a : On T.sitesᶜ A) (b : On T.sitesᶜ B) : T.mark x α (A ⊓ B) = T.mark x α A ⊓ T.mark x α B := by
  have := T.on_space; have := T.on_K x α
  exact layer_pow_inf (by sites) (by sites) (by sites) (by sites) (T.K_le ..)

def jetGauge (w : ℝ) (β : Profile G) : v.Gauge :=
  have p (T : Frame Ω G P) : 0 ≤ T.unit * β.area := mul_nonneg T.unit_pos.le β.area_nonneg
  { frames := {T | T ∈ v.frames ∧ S.Fits T β ∧ w ≤ T.width}
    move_mem m g := ⟨v.move_mem m.1 g, m.2.1.move g, m.2.2⟩
    f T _ _ A := dist (v.jets T β A) (T.mark v.pt β A) / (T.unit * β.area)
    copy {T} _ _ A g m a := by
      rw [v.jets_move m.1 m.2.1 a, show (T.move g).mark v.pt β (perm g A) = perm g (T.mark v.pt β A) by simp [Frame.mark]]; simp
    const m c o := by simp [v.jets_const m.1 m.2.1 c o]
    inf m a b := by
      rw [← add_div, v.jets_inf m.1 m.2.1 a b, mark_inf _ _ a.2 b.2]
      exact div_le_div_of_nonneg_right (dist_inf_inf ..) (p _)
    map {T} _ _ _ _ A f m a := by
      refine div_le_div_of_nonneg_right ?_ (p _)
      rw [v.jets_map m.1 m.2.1 a, Frame.mark, ← layer_pow_map (On.indep_compl T.on_space a.2).symm, sup_comm]
      exact (dist_sup_sup ..).trans (by simpa [Frame.mark] using dist_map_le f (v.jets T β A) (T.mark v.pt β A))
    comap {T} _ _ _ _ A f m a := by
      refine div_le_div_of_nonneg_right ?_ (p _)
      rw [v.jets_comap m.1 m.2.1 a, Frame.mark, ← layer_pow_comap (On.indep_compl (T.on_K ..) a.2).symm (T.K_le ..)]
      exact (dist_inf_inf ..).trans (by simpa [Frame.mark] using dist_comap_le f (v.jets T β A) (T.mark v.pt β A))
    cut {T Z κ _ A C} m a z c o := by
      have k : On T.sitesᶜ (C.pow κ) := by sites
      have e {X} (l : (T.K v.pt β).pow κ ≤ X) (u : X ≤ T.space.pow κ) : X ⊓ T.mark v.pt β (C.pow κ) = (T.K v.pt β).pow κ ⊔ X ⊓ C.pow κ := by
        rw [Frame.mark, inf_comm, sup_inf_assoc_of_le _ l, inf_assoc, inf_eq_right.2 u, inf_comm]
      rw [← mul_div_assoc, v.jets_inf m.1 m.2.1 a ⟨v.const_le (v.const.pow c), k⟩, v.jets_const m.1 m.2.1 (v.const.pow c) k, mark_inf _ _ a.2 k,
        e (v.K_le_jets ..) (v.jets_le ..), e (X := T.mark v.pt β A) le_sup_left (sup_le (by gcongr; simp) inf_le_right)]
      refine div_le_div_of_nonneg_right ((dist_sup_sup ..).trans ?_) (p _)
      have := T.on_space; have := T.on_K v.pt β
      rw [dist_self, zero_add, mul_comm, dist_inf_pow (On.indep_compl (v.on_jets m.1 m.2.1 a z) o) (On.indep_compl (by unfold Frame.mark; sites) o)] }

theorem degreeGauge_K (m : T ∈ v.frames) (f : S.Fits T α) : (v.degreeGauge T.width).IsBoundedOnFrames (T.K v.pt α) (8 * T.width * (T.unit * α.area)) := by
  refine .of_off (v.field_K m α) T.countable fun T' ⟨m', l⟩ d o => ?_
  have p := mul_nonneg T.unit_pos.le α.area_nonneg
  have w := T.width_pos; have w' := T'.width_pos; have u := T'.unit_pos
  show T'.width * _ ≤ _
  have f' := f.of_width_le (v.subset m') l
  have b := mul_nonneg S.bound_pos.le α.peak_nonneg
  have h : (T'.width + T.width + S.bound * α.peak) ^ 2 ≤ T'.width ^ 2 + 8 * T.width * T'.width := by nlinarith [f.wide]
  have e := (S.excess_diagonal_le₅ f' f d).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h u.le) p)
  rw [excess_of_ge₂ (T'.D_le ..), (On.indep T'.on_space T.on_space d).rk_inf, T.rk_space, T'.rk_space] at e
  rw [deficit, v.Γ_K m' m d f' f, S.rk_K f, T'.rk_space]
  field_simp; linarith

theorem jetGauge_K (m : T ∈ v.frames) (f : S.Fits T α) (i : InGraphs α β φ) (l : φ ≤ α) :
    (v.jetGauge T.width β).IsBoundedOnFrames (T.K v.pt α) (2 * (T.unit * (α.area - φ.area))) := by
  refine .of_off (v.field_K m α) T.countable fun T' ⟨m', b, w⟩ d o => ?_
  have f' := f.of_width_le b.mem w
  have r := T.exc_le v.pt l
  have := T'.on_space; have := T'.on_K v.pt β; have := T.on_K v.pt φ
  have e : exc (v.jets T' β (T.K v.pt α)) (T'.mark v.pt β (T.K v.pt α)) ≤ exc (T.K v.pt φ) (T.K v.pt α) * (rk T'.space - rk (T'.K v.pt β)) := by
    rw [← exc_pow_sup_inf_pow (by sites) (by sites) (by sites) (by sites) (T'.K_le ..), v.jets_K m' b m d f' f]
    refine excess_mono₃ (sup_le ((T'.D_le_box T v.pt i).trans ?_) (by simp)) le_rfl
    simpa [Frame.box, inf_comm] using le_sup_of_le_left inf_le_right
  have k : rk (v.jets T' β (T.K v.pt α)) = rk (T'.mark v.pt β (T.K v.pt α)) := by
    rw [v.rk_jets m' b ⟨v.field_K m α, o⟩, Frame.mark, rk_layer_pow (by sites) (by sites) (T'.K_le ..)]
    simp [S.rk_K b, T'.rk_space]; ring
  have p := mul_nonneg T'.unit_pos.le β.area_nonneg
  refine div_le_of_le_mul₀ p (by linarith [exc_nonneg (T.K v.pt φ) (T.K v.pt α)]) ?_
  rw [S.rk_K b, T'.rk_space] at e
  rw [dist_eq_two_mul_excess, k]
  nlinarith

end SteinbergRankThree.Surface.Var
