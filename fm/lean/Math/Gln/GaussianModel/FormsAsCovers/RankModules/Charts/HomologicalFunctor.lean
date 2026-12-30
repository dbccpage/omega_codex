import Gln.GaussianModel.FormsAsCovers.RankModules.Charts.Basic

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Hall.Angles Filter Topology

@[simps sub] def Chart.comap {D C : Type*} [Category D] [Preadditive D] [Category C] [Preadditive C] {N : D} {X : C} {L : Lin} (Φ : Chart X L)
    (H : D ⥤ C) [H.Additive] (e : H.obj N ≅ X) : Chart N L where
  op := Φ.op.comp (.mk' (e.conj.toMonoidHom.comp (H.mapEnd N)) fun (u v : N ⟶ N) =>
    show e.inv ≫ H.map (u + v) ≫ e.hom = e.inv ≫ H.map u ≫ e.hom + e.inv ≫ H.map v ≫ e.hom by simp)
  sub f := Φ.sub (H.map f ≫ e.hom)
  sub_id := top_unique (by simpa [Φ.sub_id] using Φ.sub_comp_le e.inv e.hom)
  sub_comp f u := Eq.trans (by simp) (Φ.sub_comp (H.map f ≫ e.hom) (e.inv ≫ H.map u ≫ e.hom))
  sub_comp_le g f := by simpa using Φ.sub_comp_le ..
  sub_add_le f g := by simpa using Φ.sub_add_le ..

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {F : RankFn D} {η : ℝ} {A B N : D}

theorem r_le_of_dim (p : 0 ≤ η) (h : ∀ E, F.dim E ≤ σ.rk 0 E + η * σ.mass E) (f : A ⟶ B) :
    F.r f ≤ (σ.rankFn 0).r f + 3 * η * (σ.mass A + σ.mass B) := by
  obtain ⟨a, a', s⟩ := σ.isExt (π / 2) A
  obtain ⟨b', b, t⟩ := σ.isExt (-(π / 2)) B
  obtain ⟨C, g, c⟩ := IsTri.cone (a ≫ f ≫ b)
  obtain ⟨I, u, v, e, -, x, _, y⟩ := exists_image (θ := -(π / 2)) c (σ.below_lo ..).mono (σ.above_hi ..)
  have r : σ.rk 0 I ≤ (σ.rankFn 0).r f := by
    rw [← dim_rankFn, ← rank_of_below y (σ.below_lo ..), ← RankFn.comp_inj _ u (rank_of_above x (σ.above_hi ..)), e]
    exact (RankFn.right ..).trans (RankFn.left ..)
  have m : σ.mass I ≤ σ.mass A + 2 * σ.mass B := by
    linarith [σ.isNorm.le₁ x.isExt, σ.isNorm.le₃ c.isExt, σ.mass_hi_le (-(π / 2)) C, σ.mass_hi_le (-(π / 2)) B, σ.mass_lo_le (π / 2) A]
  have i := ((F.left u v).trans (F.le_tgt u)).trans (h I)
  have top := (F.le_tgt a').trans (h _)
  have bot := (F.le_src b').trans (h _)
  grw [e, m] at i
  grw [σ.rk_of_above (σ.above_hi (π / 2) A), σ.mass_hi_le] at top
  grw [σ.rk_of_below (σ.below_lo (-(π / 2)) B), σ.mass_lo_le] at bot
  linarith [F.sylvester a (f ≫ b), F.sylvester f b, F.exact s, F.exact t, mul_nonneg p (σ.mass_nonneg A)]

theorem abs_r_sub_le (p : 0 ≤ η) (h : ∀ E, |F.dim E - σ.rk 0 E| ≤ η * σ.mass E) (f : A ⟶ B) :
    |F.r f - (σ.rankFn 0).r f| ≤ η * (3 * σ.mass A + 7 * σ.mass B) := by
  have u E : F.dim E ≤ σ.rk 0 E + η * σ.mass E := by linarith [(abs_le.1 (h E)).2]
  obtain ⟨C, g, t⟩ := IsTri.cone f
  have e := (σ.rankFn 0).exact t
  have b := r_le_of_dim p u g
  rw [dim_rankFn] at e; grw [σ.isNorm.le₃ t.isExt] at b
  exact abs_le.2 ⟨by linarith [F.exact t, (abs_le.1 (h B)).1], by linarith [r_le_of_dim p u f, mul_nonneg p (σ.mass_nonneg B)]⟩

theorem accurate_of_dim {L : Lin} [Ranked L] {Φ : ℕ → Chart N L} {F : ℕ → RankFn D} (pos : 0 < σ.rk 0 N)
    (dim : ∀ η > 0, ∀ᶠ i in atTop, ∀ E, |(F i).dim E - σ.rk 0 E| ≤ η * σ.mass E)
    (chart : ∀ i {B} (f : B ⟶ N), (F i).r f = rk ((Φ i).sub f) * (F i).dim N) : Accurate σ Φ := fun m ε p => by
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt (mul_pos p pos) (3 * m + 8 * σ.mass N)
  filter_upwards [dim η q] with i h B f b
  have a := abs_r_sub_le q.le h f
  have c := mul_le_mul ((abs_of_nonneg (rk_nonneg _)).trans_le (rk_le_one ((Φ i).sub f))) (h N) (abs_nonneg _) zero_le_one
  grw [b, chart] at a
  rw [← abs_mul] at c
  rw [sub_div' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos]
  rw [abs_le] at a c ⊢
  constructor <;> linarith [a.1, a.2, c.1, c.2]

end FormsAsCovers.Labels
