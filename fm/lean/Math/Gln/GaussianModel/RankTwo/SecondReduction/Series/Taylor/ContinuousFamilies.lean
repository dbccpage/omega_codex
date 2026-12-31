import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.DistantValues

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology MeasureTheory Real ValuedField Square

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W) {ι κ : Type} [Finite ι] [Finite κ] {ε : ℝ} {S S' : Set Site} {ψ ψ' d : Posn → ℝ}

def extent (ψ : Posn → ℝ) : ℝ := volume.real (tsupport ψ)

theorem extent_nonneg (ψ) : 0 ≤ extent ψ := measureReal_nonneg

theorem extent_le {a b : ℝ} (l : a ≤ b) (h : ∀ u, ψ u ≠ 0 → u.1 ∈ Set.Icc a b) : extent ψ ≤ b - a :=
  have v := Posn.measurePreserving_fst.measure_preimage (nullMeasurableSet_Icc (a := a) (b := b))
  (measureReal_mono (closure_minimal (t := Prod.fst ⁻¹' .Icc a b) h (isClosed_Icc.preimage continuous_fst)) (by simp [v])).trans (by simp [Measure.real, v, l])

theorem _root_.RankTwoForms.Square.Gentle.extent_le {M} (g : Gentle 1 M ψ) : extent ψ ≤ 2 :=
  (Integers.extent_le (by simp) fun _ h => abs_le.1 (g.near h)).trans (by norm_num)

theorem extent_mono (p : Profile ψ) (q : Profile ψ') (l : ψ ≤ ψ') : extent ψ ≤ extent ψ' :=
  measureReal_mono (closure_mono fun u h => (((p.nonneg u).lt_of_ne' h).trans_le (l u)).ne') q.compact.measure_lt_top.ne

theorem Taylor.exists_majorant (p : Profile ψ) (e : 0 ≤ ε) : ∃ g : Posn → ℝ, Integrable g ∧ ∫ u, g u = extent ψ * ε ∧ ∀ u x, (ψ u = 0 → x ≤ 0) → (ψ u ≠ 0 → x ≤ ε) → x ≤ g u := by
  refine ⟨(tsupport ψ).indicator fun _ => ε, (integrableOn_const p.compact.measure_lt_top.ne).integrable_indicator p.compact.measurableSet,
    integral_indicator_const _ p.compact.measurableSet, fun u x a b => ?_⟩
  by_cases h : ψ u = 0
  · exact (a h).trans (Set.indicator_nonneg (fun _ _ => e) u)
  · rw [Set.indicator_of_mem (subset_tsupport ψ h)]; exact b h

theorem Taylor.len_lat_lat {K : Lin} [Tensor K] [ValuedField K] (X Y : K.Sub ι) {θ} (p : 0 < θ) : len (lat X) (lat Y ⊔ ball θ) = θ * excMod θ X Y := by
  rw [mul_excMod, sup_comm, ValuedField.lat.eq_1 Y, ← sup_inf_assoc_of_le _ (ball_le_ball p.le), len_inf_of_le (lat_le_ball X), sup_comm]

namespace HugePrime

structure Family (S : Set Site) (R : Posn → Φ.K.Mod ι) : Prop where
  lies (u) : Lies S (R u)
  le (u) : R u ≤ ball 0
  continuous (θ : ℝ) : Continuous fun u => R u ⊔ ball θ

def totalMod (ψ : Posn → ℝ) (R R' : Posn → Φ.K.Mod ι) : ℝ := ∫ u : Posn, len (R u) (R' u ⊔ ball (Φ.depth ψ u)) / (Φ.unit * exp u.1)

variable {Φ} {R R' X : Posn → Φ.K.Mod ι} {T : Posn → Φ.K.Mod κ}

theorem Analytic.family (a : Φ.Analytic S R) : Φ.Family S R := ⟨a.lies, a.le, a.continuous⟩

@[fun_prop] theorem continuous_ball : Continuous (ball : ℝ → Φ.K.Mod ι) := continuous_twist continuous_id continuous_const

namespace Family

theorem const {Y : Φ.K.Mod ι} (o : Lies S Y) (l : Y ≤ ball 0) : Φ.Family S fun _ => Y := ⟨fun _ => o, fun _ => l, by fun_prop⟩

theorem bot : Φ.Family S fun _ => (⊥ : Φ.K.Mod ι) := const (Class.bot _) bot_le

protected theorem ball (c : Continuous d) (n : ∀ u, 0 ≤ d u) : Φ.Family S fun u => (ball (d u) : Φ.K.Mod ι) :=
  ⟨by simp, fun u => ball_le_ball (n u), by fun_prop⟩

protected theorem far {P} {A : Posn → L.Sub ι} (a : Q.IsFn P A) (o : ∀ t, On S (A t)) : Φ.Family S fun u => lat (Φ.far A u) := by
  refine ⟨fun u => lies_lat.2 (Φ.on_far a o u), by simp, fun θ => ?_⟩
  rcases le_or_gt θ 0 with p | p
  · simp only [fun u => sup_eq_right.2 ((lat_le_ball (Φ.far A u)).trans (ball_le_ball p)), continuous_const]
  have c := Φ.continuous_far a
  refine continuous_iff_continuousAt.2 fun u => (tendsto_iff_len (.of_forall fun _ => ⟨by within, by within⟩)).2 ?_
  simp only [Taylor.len_sup_sup_right, Taylor.len_lat_lat _ _ p]; exact Continuous.tendsto' (by fun_prop (disch := exact p)) _ _ (by simp)

variable (r : Φ.Family S R)
include r

theorem mono (l : S ⊆ S') : Φ.Family S' R := ⟨fun u => Lies.mono (r.lies u) l, r.le, r.continuous⟩

theorem continuous_sup {A : Type*} [TopologicalSpace A] {f : A → Posn} {g : A → ℝ} (c : Continuous f) (k : Continuous g) : Continuous fun x => R (f x) ⊔ ball (g x) := by
  refine continuous_iff_continuousAt.2 fun x => (((r.continuous (g x + 1)).comp c).sup (continuous_ball.comp k)).continuousAt.congr ?_
  filter_upwards [(k.tendsto x).eventually_le_const (lt_add_one _)] with y h
  simp [sup_assoc, h]

theorem comp {d : Posn → Posn} (c : Continuous d) : Φ.Family S fun u => R (d u) := ⟨fun _ => r.lies _, fun _ => r.le _, fun θ => (r.continuous θ).comp c⟩

theorem sup (r' : Φ.Family S R') : Φ.Family S fun u => R u ⊔ R' u :=
  ⟨fun u => Class.sup _ (r.lies u) (r'.lies u), fun u => sup_le (r.le u) (r'.le u), fun θ => ((r.continuous θ).sup (r'.continuous θ)).congr fun _ => (sup_sup_distrib_right ..).symm⟩

theorem map (f : Mat ι κ) : Φ.Family S fun u => (R u).map f :=
  ⟨fun u => Class.map _ (r.lies u), fun u => map_le_ball f (r.le u), fun θ =>
    (((continuous_mod_map f).comp (r.continuous θ)).sup (continuous_const (y := ball θ))).congr fun _ => by simp [Lin.Sub.map_sup, sup_assoc]⟩

theorem prod (t : Φ.Family S T) : Φ.Family S fun u => (R u).prod (T u) :=
  ⟨fun u => Class.prod _ (r.lies u) (t.lies u), fun u => by grw [r.le, t.le, ball_prod], fun θ =>
    (continuous_mod_prod (r.continuous θ) (t.continuous θ)).congr fun _ => by rw [← ball_prod, Lin.Sub.prod_sup]⟩

protected theorem move (g : Equiv.Perm Site) : Φ.Family (g '' S) fun u => move g (R u) :=
  ⟨fun u => Lies.image (r.lies u) g, by simp [r.le], fun θ => ((continuous_move g).comp (r.continuous θ)).congr (by simp)⟩

theorem inf_of_ball_le (o : ∀ u, Lies S (X u)) (x : Continuous X) (c : Continuous d) (l : ∀ u, ball (d u) ≤ X u) : Φ.Family S fun u => R u ⊓ X u :=
  ⟨fun u => Class.inf _ (r.lies u) (o u), fun u => inf_le_left.trans (r.le u), fun θ =>
    (((r.continuous_sup continuous_id (c.max (continuous_const (y := θ)))).inf x).sup (continuous_const (y := ball θ))).congr fun u => by
      rw [sup_comm (R _), sup_inf_assoc_of_le _ ((ball_le_ball (le_max_left ..)).trans (l u)), sup_comm (ball _), sup_assoc]; simp⟩

theorem inf (r' : Φ.Family S R') (c : Continuous d) : Φ.Family S fun u => R u ⊓ (R' u ⊔ ball (d u)) :=
  r.inf_of_ball_le (fun u => by sites [r'.lies u]) (r'.continuous_sup continuous_id c) c fun _ => le_sup_right

theorem inf_comap (t : Φ.Family S T) (c : Continuous d) (f : Mat ι κ) : Φ.Family S fun u => R u ⊓ (T u ⊔ ball (d u)).comap f :=
  r.inf_of_ball_le (fun u => by sites [t.lies u]) ((continuous_mod_comap f).comp (t.continuous_sup continuous_id c)) c
    fun _ => (ball_le_comap f _).trans (comap_mono f le_sup_right)

theorem len_le (Y : Φ.K.Mod ι) {u} (p : 0 ≤ ψ u) : len (R u) (Y ⊔ ball (Φ.depth ψ u)) / (Φ.unit * exp u.1) ≤ Nat.card ι * ψ u := by
  grw [div_le_iff₀ (Φ.scale_pos u), len_mono (r.le u) (le_sup_right (a := Y)) (by within), len_ball_ball (Φ.depth_nonneg p), depth]; linarith

theorem integrable_mod (r' : Φ.Family S' R') (p : Profile ψ) : Integrable fun u => len (R u) (R' u ⊔ ball (Φ.depth ψ u)) / (Φ.unit * exp u.1) := by
  have k : Continuous fun x : Posn × ℝ => Φ.unit * exp x.1.1 * x.2 := by fun_prop
  have c := (continuous_len (r.continuous_sup continuous_fst k) (r'.continuous_sup continuous_fst k) fun x => by within [r.le x.1]).div₀
    (g := fun x => Φ.unit * exp x.1.1) (by fun_prop) fun _ => (Φ.scale_pos _).ne'
  simp only [Taylor.len_sup_sup_right] at c
  refine (p.integrable.const_mul (Nat.card ι)).mono' (c.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk p.integrable.1) :) (.of_forall fun u => ?_)
  rw [norm_of_nonneg (div_nonneg (len_nonneg ..) (Φ.scale_pos u).le)]; exact r.len_le _ (p.nonneg u)

theorem integrable (p : Profile ψ) : Integrable fun u => len (R u) (ball (Φ.depth ψ u)) / (Φ.unit * exp u.1) := by simpa using r.integrable_mod (bot (S := S)) p

theorem total_sup (r' : Φ.Family S R') (p : Profile ψ) : Φ.total ψ (fun u => R u ⊔ R' u) = Φ.totalMod ψ R R' + Φ.total ψ R' := by
  rw [total, total, totalMod, ← integral_add (r.integrable_mod r' p) (r'.integrable p)]; congr with u
  rw [len_sup_eq _ _ _ (by within [r.le u, r'.le u]), add_div]

theorem total_prod (t : Φ.Family S T) (p : Profile ψ) : Φ.total ψ (fun u => (R u).prod (T u)) = Φ.total ψ R + Φ.total ψ T := by
  rw [total, total, total, ← integral_add (r.integrable p) (t.integrable p)]; congr with u
  rw [← ball_prod, len_prod _ _ _ _ (by within [r.le u]) (by within [t.le u]), add_div]

theorem total_exact (t : Φ.Family S T) (p : Profile ψ) (c : Continuous ψ) (f : Mat ι κ) :
    Φ.total ψ R = Φ.totalMod ψ (fun u => (R u).map f) T + Φ.total ψ fun u => R u ⊓ (T u ⊔ ball (Φ.depth ψ u)).comap f := by
  rw [total, total, totalMod, ← integral_add ((r.map f).integrable_mod t p) ((r.inf_comap t (Φ.continuous_depth c) f).integrable p)]; congr with u
  rw [len_map _ _ _ (by within [r.le u]), ← add_div, ← len_eq_of_le_right _ ((ball_le_comap f _).trans (comap_mono f le_sup_right)) (by within [r.le u])]

theorem totalMod_le (r' : Φ.Family S' R') (p : Profile ψ) (e : 0 ≤ ε) (h : ∀ u, ψ u ≠ 0 → len (R u) (R' u ⊔ ball (Φ.depth ψ u)) ≤ ε * (Φ.unit * exp u.1)) :
    Φ.totalMod ψ R R' ≤ extent ψ * ε := by
  obtain ⟨g, i, k, m⟩ := Taylor.exists_majorant p e
  exact (integral_mono (r.integrable_mod r' p) i fun u => m u _ (fun z => by simpa [z] using r.len_le (R' u) (p.nonneg u))
    fun n => (div_le_iff₀ (Φ.scale_pos u)).2 (h u n)).trans_eq k

theorem total_mono (r' : Φ.Family S' R') (p : Profile ψ) (q : Profile ψ') (l : ψ ≤ ψ') (k : ∀ u, R u ≤ R' u) : Φ.total ψ R ≤ Φ.total ψ' R' :=
  integral_mono (r.integrable p) (r'.integrable q) fun u =>
    div_le_div_of_nonneg_right (len_mono (k u) (ball_le_ball (Φ.depth_mono (l u))) (by within [r'.le u])) (Φ.scale_pos u).le

theorem total_le_add (p : Profile ψ) (q : Profile ψ') : Φ.total ψ' R ≤ Φ.total ψ R + Nat.card ι * ∫ u, |ψ' u - ψ u| := by
  have j : Integrable fun u => Nat.card ι * |ψ' u - ψ u| := (q.integrable.sub p.integrable).abs.const_mul _
  rw [total, total, ← integral_const_mul, ← integral_add (r.integrable p) j]
  refine integral_mono (r.integrable q) ((r.integrable p).add j) fun u => ?_
  have := Φ.scale_pos u; have := Φ.unit_pos; have := r.le u
  have l : Φ.depth ψ u ≤ Φ.unit * exp u.1 * (ψ u + |ψ' u - ψ u|) := by unfold depth; gcongr; simp
  dsimp only
  grw [len_mono_right (R u) (ball_le_ball (show Φ.depth ψ' u ≤ Φ.unit * exp u.1 * (ψ u + |ψ' u - ψ u|) by unfold depth; gcongr; grind)),
    len_triangle (R u) (ball (Φ.depth ψ u)) _ (by within) (by within), len_ball_ball l, add_div]
  exact le_of_eq (by unfold depth; field)

end Family

theorem total_ball (p : 0 ≤ ψ) : Φ.total ψ (fun _ => (ball 0 : Φ.K.Mod ι)) = Nat.card ι * mass ψ := by
  rw [total, mass, ← integral_const_mul]; congr with u
  rw [len_ball_ball (Φ.depth_nonneg (p u)), depth]; field [Φ.unit_pos.ne']

theorem total_lat {A : Posn → Φ.K.Sub ι} {r : ℝ} (h : ∀ u, rk (A u) = r) (p : 0 ≤ ψ) : Φ.total ψ (fun u => lat (A u)) = r * mass ψ := by
  rw [total, mass, ← integral_const_mul]; congr with u
  rw [len_lat_ball _ (Φ.depth_nonneg (p u)), depth, h]; field [Φ.unit_pos.ne']

end HugePrime
end RankTwoForms.Integers
