import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.Heights
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.LeadingTerms
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.Calculus
import Gln.GaussianModel.RankTwo.SecondReduction.Series.BoundedFunctions

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology MeasureTheory ValuedField Square Planes Set
open Real (exp)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  {Φ : HugePrime Q W} {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {ε : ℝ}

namespace HugePrime
variable {R : Posn → Φ.K.Mod ι} (T : Tile) (f : Mat ι κ)

theorem Family.tile (r : Φ.Family S R) : Φ.Family S fun u => R u ⊓ ball (Φ.depth T.lo u) := by
  simpa using r.inf .bot (Φ.continuous_depth T.lo_mem.1.continuous)

theorem IsTaylor.tile {F : Q.Factor} {Z} (z : Φ.IsTaylor F tileProfile ε R Z) (r : Φ.Family F.sitesᶜ R) (m : mass tileProfile ≤ F.width) (e : 0 < ε) :
    |F.width * exc ((Z ⊓ (F.K T.lo).pow ι).map f) ((F.K T.hi).pow κ) - Φ.total T.hi fun u => (R u ⊓ ball (Φ.depth T.lo u)).map f| ≤ 63 * ε := by
  have p := gentle_tileProfile.profile; have c := gentle_tileProfile.continuous; have x := gentle_tileProfile.extent_le; have ⟨g, l⟩ := T.lo_mem
  have h := z.inf (isTaylor_K g.profile g.continuous p (by rwa [sup_eq_right.2 l]) e) r
    (.ball (Φ.continuous_depth g.continuous) fun u => Φ.depth_nonneg (g.nonneg u)) p c (η := 7 * ε) (by nlinarith)
  simp only [← Lin.Sub.pow_sup, sup_eq_left.2 (F.K_anti g.profile p l), ball_sup_ball, min_eq_left (Φ.depth_mono (l _))] at h
  grw [(h.map (r.tile T) p c f).abs_le ((r.tile T).map f) p c T.hi_mem.1.profile T.hi_mem.2]
  have := extent_nonneg tileProfile
  grw [x, x]; linarith

variable (Φ) in
def spot (z : Posn × ℝ) : Posn × ℝ := (z.1, Φ.unit * exp z.1.1 * z.2)

theorem Family.abs_total_sub_le (r : Φ.Family S R) {c η} (h : ∀ u s t, s ≤ t → (∀ y ∈ Ico s t, (u, y) ∈ Φ.spot '' T.region) →
    |len ((R u ⊓ ball s).map f) (ball t) - (t - s) * c| ≤ ε * (t - s) + η * (Φ.unit * exp (-1))) (e : 0 ≤ η) :
    |(Φ.total T.hi fun u => (R u ⊓ ball (Φ.depth T.lo u)).map f) - c * T.area| ≤ ε * T.area + 2 * η := by
  have i : Integrable fun u : Posn => (Icc (-1 : ℝ) 1).indicator (fun _ => η) u.1 :=
    Posn.measurePreserving_fst.integrable_comp_of_integrable ((integrable_indicator_iff measurableSet_Icc).2 (by simp))
  rw [total, T.area_eq, ← integral_const_mul, ← integral_sub (((r.tile T).map f).integrable T.hi_mem.1.profile) (T.integrable.const_mul c)]
  refine (norm_integral_le_of_norm_le (G := ℝ) ((T.integrable.const_mul ε).add i) (.of_forall fun u => ?_)).trans_eq ?_
  · have p := Φ.scale_pos u
    rcases le_or_gt |u.1| 1 with l | l
    · have := h u _ _ (Φ.depth_mono (T.le u)) fun y m =>
        ⟨(u, y / (Φ.unit * exp u.1)), ⟨(le_div_iff₀' p).2 m.1, (div_lt_iff₀' p).2 m.2⟩, Prod.ext rfl (mul_div_cancel₀ _ p.ne')⟩
      have o := Φ.unit_pos
      rw [Pi.add_apply, indicator_of_mem (s := Icc _ _) (abs_le.1 l), div_sub' p.ne', Real.norm_eq_abs, abs_div, abs_of_pos p, div_le_iff₀ p]
      grw [(abs_le.1 l).1] at this
      convert this using 1 <;> simp only [depth] <;> ring_nf
    · simpa [depth, T.lo_mem.1.eq_zero l, T.hi_mem.1.eq_zero l, len_of_le (map_le_ball f inf_le_right)] using indicator_nonneg (fun _ _ => e) u.1
  · rw [integral_add' (T.integrable.const_mul ε) i, integral_const_mul, Posn.integral_fst]; norm_num

end HugePrime

def twice : Ultrafilter (ℕ × ℕ) := (hyperfilter ℕ).bind fun n => (hyperfilter ℕ).map (n, ·)

theorem eventually_twice {P : ℕ × ℕ → Prop} : (∀ᶠ i in twice, P i) ↔ ∀ᶠ n in hyperfilter ℕ, ∀ᶠ m in hyperfilter ℕ, P (n, m) := .rfl

attribute [irreducible] twice

theorem tendsto_twice : Tendsto Prod.fst (twice : Filter (ℕ × ℕ)) (hyperfilter ℕ) := fun _ h =>
  eventually_twice.2 (mem_of_superset h fun _ m => Eventually.of_forall fun _ => m)

instance : Unbounded (twice : Filter (ℕ × ℕ)) := .of_tendsto tendsto_twice

variable (Q) in
structure Stage extends Room Q where
  F : ℕ → Q.Factor
  le (m) : w ≤ (F m).width
  large (m : ℕ) : m ≤ (F m).width

namespace Stage
variable (s : Stage Q) {A : ℕ → Posn → Φ.K.Mod ι} {B : ℕ → Posn → Φ.K.Mod κ} {Z : ℕ × ℕ → L.Sub ι} {Z' : ℕ × ℕ → L.Sub κ}

def sites : Set Site := ⋃ m, (s.F m).sites

theorem sites_le (m) : (s.F m).sites ⊆ s.sites := subset_iUnion (fun m => (s.F m).sites) m

theorem countable : s.sites.Countable := countable_iUnion fun m => (s.F m).countable

variable (Q) in
theorem exists_off [Q.Margins] (c : S.Countable) : ∃ s : Stage Q, S ⊆ s.sitesᶜ := by
  obtain ⟨r⟩ : Nonempty (Room Q) := inferInstance
  choose F l d using fun m : ℕ => Q.exists_factor c (max r.w m)
  exact ⟨⟨r, F, fun m => le_of_max_le_left (l m), fun m => le_of_max_le_right (l m)⟩, (disjoint_iUnion_right.2 d).subset_compl_right⟩

theorem tendsto (o : S ⊆ s.sitesᶜ) : Tendsto s.F (hyperfilter ℕ) (wide Q S) :=
  tendsto_inf.2 ⟨tendsto_comap_iff.2 ((tendsto_atTop_mono s.large tendsto_natCast_atTop_atTop).mono_left Nat.hyperfilter_le_atTop),
    tendsto_principal.2 (.of_forall fun m => disjoint_right.2 fun _ h k => o h (s.sites_le m k))⟩

theorem mass_le (m) : mass tileProfile ≤ (s.F m).width := s.mass_lt.le.trans (s.le m)

structure Series (A : ℕ → Posn → Φ.K.Mod ι) (Z : ℕ × ℕ → L.Sub ι) : Prop where
  family (n) : Φ.Family s.sitesᶜ (A n)
  le (i) : ((s.F i.2).K tileProfile).pow ι ≤ Z i
  taylor : ∀ ε > 0, ∀ᶠ i in twice, Φ.IsTaylor (s.F i.2) tileProfile ε (A i.1) (Z i)

namespace Series
variable {s}

theorem off (h : s.Series A Z) (n m) : Φ.Family (s.F m).sitesᶜ (A n) := (h.family n).mono (compl_subset_compl.2 (s.sites_le m))

theorem of_sup (a : ∀ n, Φ.Family s.sitesᶜ (A n)) (h : ∀ ε > 0, ∀ᶠ i in twice, Φ.IsTaylor (s.F i.2) tileProfile ε (A i.1) (Z i)) :
    s.Series A fun i => Z i ⊔ ((s.F i.2).K tileProfile).pow ι :=
  ⟨a, fun _ => le_sup_right, fun _ e => (h _ (half_pos e)).mono fun _ h => h.sup_K gentle_tileProfile.profile gentle_tileProfile.continuous (half_lt_self e)⟩

variable (Φ) in
theorem old {X : ℕ → L.Sub ι} (o : ∀ n, On s.sitesᶜ (X n)) : s.Series (fun n _ => lat (Φ.old (X n))) fun i => X i.1 ⊔ ((s.F i.2).K tileProfile).pow ι :=
  of_sup (fun n => .const (by have := Φ.on_baseSubspace (o n); sites) (lat_le_ball _)) fun _ e => .of_forall fun i =>
    (HugePrime.isTaylor_baseSubspace (On.mono (o _) (compl_subset_compl.2 (s.sites_le _))) gentle_tileProfile.profile (s.mass_le _)).mono e.le

theorem prod (h : s.Series A Z) (k : s.Series B Z') : s.Series (fun n u => (A n u).prod (B n u)) fun i => (Z i).prod (Z' i) := by
  refine ⟨fun n => (h.family n).prod (k.family n), fun i => by grw [pow_sum, h.le, k.le], fun ε e => ?_⟩
  filter_upwards [h.taylor _ (half_pos e), k.taylor _ (half_pos e)] with i a b
  exact add_halves ε ▸ a.prod b (h.off ..) (k.off ..) gentle_tileProfile.profile

theorem copy (h : s.Series A Z) {g : Equiv.Perm Site} (e : ∀ x ∈ s.sites, g x = x) : s.Series (fun n u => move g (A n u)) fun i => perm g (Z i) := by
  have k (m φ) : perm g ((s.F m).K φ) = (s.F m).K φ := On.fixed ((s.F m).on_K φ) fun x i => e x (s.sites_le m i)
  refine ⟨fun n => ((h.family n).move g).mono (by rw [g.image_compl, Site.image_of_fix e]), fun i => by grw [← h.le, Lax.map_pow, k],
    fun ε p => (h.taylor ε p).mono fun i h => ⟨?_, ?_⟩⟩
  · simpa only [HugePrime.outside, Factor.copy_K, Factor.copy_width, k] using (h.copy g).into
  · simpa only [Factor.copy_K, Factor.copy_width, k] using (h.copy g).full

end Series

structure Zoom (z : Posn × ℝ) where
  T : ℕ → Tile
  pos (k) : 0 < (T k).area
  tendsto : Tendsto (fun k => (T k).region) atTop (𝓝 z).smallSets
  degree : ∃ C, ∀ k, ∀ᶠ i : ℕ × ℕ in twice, -C ≤ (s.layer (s.F i.2) (s.le _) (T k) (pos k)).height (⊤ : L.Sub Unit)

namespace Zoom
variable {s} {z : Posn × ℝ} (o : s.Zoom z)

@[reducible] def layers : Layers L where
  I := ℕ × ℕ × ℕ
  l := atTop.curry twice
  neBot := ⟨fun h => have ⟨_, h⟩ := (eventually_curry_iff.1 (eventually_false_iff_eq_bot.2 h)).exists; h.exists.choose_spec⟩
  sites := s.sites
  countable := s.countable
  layer i := s.layer (s.F i.2.2) (s.le _) (o.T i.1) (o.pos _)
  on_M _ := On.mono (Class.inf _ (Factor.on_K ..) (Factor.on_T ..)) (s.sites_le _)
  on_N _ := On.mono (Class.inf _ (Factor.on_K ..) (Factor.on_T ..)) (s.sites_le _)
  slopes := have ⟨C, h⟩ := o.degree; ⟨max s.w C, eventually_curry_iff.2 (.of_forall fun k => (h k).mono fun _ h =>
    ⟨(s.slopes_layer _ _ _ _).mono (by simp), h.trans' (by simp)⟩)⟩

theorem tendsto_image {Y} (h : s.Series A Z) (a : Leads Φ.pow (Φ.spot z) A Y) (f : Mat ι κ) :
    Tendsto (fun i => (o.layers.layer i).image (Z i.2) f) o.layers.l (𝓝 (rk (Y.map f))) := by
  refine Metric.tendsto_nhds.2 fun ε e => eventually_curry_iff.2 ?_
  have c : Continuous Φ.spot := by unfold HugePrime.spot; fun_prop
  filter_upwards [((c.tendsto z).image_smallSets.comp o.tendsto).eventually (a.test f (half_pos e))] with k a
  have p := o.pos k
  have q : 0 < ε * (o.T k).area / 200 := by positivity
  have a := tendsto_twice.eventually (a _ (mul_pos q (Φ.scale_pos (-1, 0))))
  filter_upwards [a, h.taylor _ q] with i a t
  have a := (h.family i.1).abs_total_sub_le (o.T k) f (c := rk (Y.map f)) (ε := ε / 2) (η := ε * (o.T k).area / 200) a q.le
  have b := t.tile (o.T k) f (h.off i.1 i.2) (s.mass_le i.2) q
  rw [s.image_layer (s.F i.2) (s.le i.2) (o.T k) p (h.le i), Real.dist_eq, div_sub' p.ne', abs_div, abs_of_pos p, div_lt_iff₀ p, mul_comm _ (rk _)]
  exact ((abs_sub_le ..).trans (add_le_add b a)).trans_lt (by linarith only [q])

variable (Φ) (p : 0 < z.2)

@[reducible] def leadingTermTests : o.layers.Tests Φ.Star.Res where
  Rel Y Z := ∃ A B, s.Series A B ∧ Leads Φ.pow (Φ.spot z) A Y ∧ Z = fun i => B i.2
  top {ι} _ := by
    refine ⟨_, _, .old Φ (X := fun _ => ⊤) fun _ => Class.top _, ?_, by simp⟩
    simpa using Leads.const (V := Φ.pow) (z := Φ.spot z) (ι := ι) (mul_pos (Φ.scale_pos z.1) p) fun _ => ⊤
  prod := by rintro _ _ _ _ _ _ _ _ ⟨A, B, h, a, rfl⟩ ⟨A', B', h', a', rfl⟩; exact ⟨_, _, h.prod h', a.prod a', rfl⟩
  perm := by rintro _ _ _ _ g e ⟨A, B, h, a, rfl⟩; exact ⟨_, _, h.copy e, a.perm g, rfl⟩
  tendsto := by rintro _ _ _ _ _ _ f ⟨A, B, h, a, rfl⟩; exact o.tendsto_image h a f

end Zoom
end Stage
end RankTwoForms.Integers
