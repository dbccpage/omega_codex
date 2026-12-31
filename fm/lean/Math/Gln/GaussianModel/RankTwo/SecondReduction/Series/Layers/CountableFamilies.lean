import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.BoundedSubspaceField
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.ExtensionToSubmodules

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations hiding red
open GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Square Planes Set

variable {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {θ : ℝ} {S : Set Site}

section
variable {K : Lin} [Tensor K] [ValuedField K]

theorem continuousAt_lead (X : K.Sub ι) (p : 0 < θ) {t} (o : 2 * θ < t) : Tendsto (fun M : K.Mod ι => lead θ M) (𝓝 (lat X ⊔ ball t)) (𝓝 (red X)) := by
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  filter_upwards [eventually_within _, eventually_len_lt _ (half_pos (mul_pos p e))] with M w l
  have a := mul_excess_lead_le _ _ (show θ ≤ 2 * θ by linarith) w.1
  have b := mul_excess_lead_le _ _ p.le w.2
  rw [lead_sup_ball _ (by linarith), lead_lat _ (by linarith)] at a b
  rw [dist_eq_excess_add_excess]; nlinarith

theorem submoduleClass_of_lies {M : K.Mod ι} (c : S.Countable) (o : Lies Sᶜ M) : (On Sᶜ).mods M := by
  obtain ⟨R, e⟩ := exists_image M
  obtain ⟨T, l, t, h⟩ := o
  obtain ⟨g, f, o⟩ := exists_freshPerm t (eventually_on_off T c R)
  have : ballImage (fun _ => 0) (perm g R) = M := by rw [← h g f, ← e]; simp [ballImage, move_sub]
  exact ⟨ι, ‹_›, _, _, union_eq_right.2 l ▸ o, this, this⟩

theorem ModOver.mem_mods_of_modOver {P : SubField K} {M : K.Mod ι} : ModOver P M → P.mods M := by
  rintro ⟨κ, _, R, r, rfl⟩; exact P.mods.relImage (Class.submoduleClass_sub r) (Class.submoduleClass_ball 0)

end

abbrev Ratios := {u : Posn // |u.1| ≤ 1}

namespace HugePrime
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L} [Q.Crossings]
  (Φ : HugePrime Q W) (P : Ratios → Class Φ.Star)

def Approached (M : Ratios → Φ.Star.Mod ι) : Prop := ∃ 𝓡 : Set (Posn → Φ.Star.Mod ι), 𝓡.Countable ∧ (∀ R ∈ 𝓡, Φ.Exact R) ∧
  ∀ u, M u ∈ closure {N | ((P u).mods ⊓ (Maass.old Φ.consts).mods) N ∧ ∃ R ∈ 𝓡, R u = N}

def Reached (X : Ratios → Φ.Star.Sub ι) : Prop := ∀ θ > 0, Φ.Approached P fun u => lat (X u) ⊔ ball θ

variable {Φ P} {M : Ratios → Φ.Star.Mod ι} {N : Ratios → Φ.Star.Mod κ} {X : Ratios → Φ.Star.Sub ι} {Y : Ratios → Φ.Star.Sub κ}

theorem Exact.continuous_sup {R : Posn → Φ.Star.Mod ι} (r : Φ.Exact R) (p : 0 < θ) : Continuous fun u : Ratios => R u ⊔ ball θ := by
  refine continuous_iff_continuousAt.2 fun u => (tendsto_iff_len (.of_forall fun v => have := r.le u.2; have := r.le v.2; ⟨by within, by within⟩)).2
    (Metric.tendsto_nhds_nhds.2 fun ε e => ?_)
  obtain ⟨S, A, -, b, r⟩ := r
  obtain ⟨d, q, h⟩ := b.equicontinuous θ (show 0 < ε / 3 by positivity)
  have k (u v : Ratios) (l : dist u v < d) : len (R u) (R v ⊔ ball θ) ≤ ε / 3 := by
    rw [← r _ u.2, ← r _ v.2]
    exact le_of_tendsto (Φ.pow.tendsto_len_limMod scale_one _ _ p) ((h.filter_mono Nat.hyperfilter_le_atTop).mono fun n h => by
      simpa [(b.analytic n).le] using h u v u.2 v.2 ((dist_eq_norm u.1 v.1).ge.trans l.le))
  refine ⟨d, q, fun v l => ?_⟩
  rw [len_sup_of_le le_sup_right, len_sup_of_le le_sup_right, dist_zero_right, Real.norm_of_nonneg (add_nonneg (len_nonneg ..) (len_nonneg ..))]
  linarith [k v u l, k u v (dist_comm u v ▸ l)]

namespace Approached

theorem of_exact {R : Posn → Φ.Star.Mod ι} (r : Φ.Exact R) (e : ∀ u : Ratios, R u = M u) (p : ∀ u, (P u).mods (M u)) (o : ∀ u, (Maass.old Φ.consts).mods (M u)) :
    Φ.Approached P M := ⟨{R}, by simp, by simpa, fun u => subset_closure ⟨⟨p u, o u⟩, R, rfl, e u⟩⟩

theorem map₂ (m : Φ.Approached P M) (n : Φ.Approached P N) (f : Φ.Star.Mod ι → Φ.Star.Mod κ → Φ.Star.Mod μ)
    (e : ∀ ⦃R T⦄, Φ.Exact R → Φ.Exact T → Φ.Exact fun u => f (R u) (T u)) (c : Continuous fun x : _ × _ => f x.1 x.2)
    (h : ∀ (P : Class Φ.Star) M N, P.mods M → P.mods N → P.mods (f M N)) : Φ.Approached P fun u => f (M u) (N u) := by
  obtain ⟨A, a, x, m⟩ := m
  obtain ⟨B, b, y, n⟩ := n
  refine ⟨image2 (fun R T u => f (R u) (T u)) A B, a.image2 b _, forall_mem_image2.2 fun R r T t => @e R T (x R r) (y T t), fun u => map_mem_closure₂ c (m u) (n u) ?_⟩
  rintro _ ⟨m, R, r, rfl⟩ _ ⟨n, T, t, rfl⟩
  exact ⟨⟨h _ _ _ m.1 n.1, h _ _ _ m.2 n.2⟩, _, mem_image2_of_mem r t, rfl⟩

theorem of_tendsto {A : ℕ → Ratios → Φ.Star.Mod ι} (h : ∀ n, Φ.Approached P (A n)) (t : ∀ u, Tendsto (A · u) atTop (𝓝 (M u))) : Φ.Approached P M := by
  choose B c e h using h
  exact ⟨_, countable_iUnion c, fun R m => (mem_iUnion.1 m).elim (e · R), fun u => isClosed_closure.mem_of_tendsto (t u)
    (.of_forall fun n => closure_mono (fun _ => And.imp_right (.imp fun _ => .imp_left (mem_iUnion_of_mem n))) (h n u))⟩

end Approached

namespace Reached

theorem const {X : Φ.Star.Sub ι} (b : Φ.IsBounded X) (c : S.Countable) (o : On Sᶜ X) (l : ∀ u, On Sᶜ ≤ P u) : Φ.Reached P fun _ => X := fun θ p => by
  have (n : ℕ) (u : Ratios) : ∃ R, Φ.Exact R ∧ (∀ v, ((P v).mods ⊓ (Maass.old Φ.consts).mods) (R v.1)) ∧
      {v : Ratios | edist (lat X ⊔ ball θ) (R v ⊔ ball θ) < (n : ENNReal)⁻¹} ∈ 𝓝 u := by
    obtain ⟨ε, -, e, e'⟩ := ENNReal.lt_iff_exists_real_btwn.1 (show 0 < (n : ENNReal)⁻¹ by simp)
    obtain ⟨R, r, m, d⟩ := b.near θ u.2 ε (by simpa using e)
    obtain ⟨T, t, i⟩ := r.exists_lies
    obtain ⟨U, j, k, o⟩ := On.exists_countable o
    obtain ⟨g, f, h⟩ := exists_copy k (t.mono sdiff_le) c (disjoint_sdiff_right (t := T))
    refine ⟨_, r.move g, fun v => ⟨Class.submoduleClass_mono (l v) (submoduleClass_of_lies c (Lies.mono (Lies.image (i _ v.2) g) (by grind))), SubField.subField_modules_move g (ModOver.mem_mods_of_modOver (m _ v.2))⟩,
      ((continuous_const.edist ((r.move g).continuous_sup p)).tendsto u).eventually_lt_const (e'.trans_le' ?_)⟩
    have := (r.move g).le u.2
    rw [← len_move g, ← len_move g (lat X), add_comm] at d
    simp only [Hom.map_sup, move_ball, move_lat, move_sub, On.fixed o f] at d
    rw [edist_eq_len (by within) (by within), len_sup_of_le le_sup_right, len_sup_of_le le_sup_right]
    rw [← len_inf_of_le this, sup_comm (sub X), sup_inf_assoc_of_le _ (ball_le_ball p.le), sup_comm (ball θ)] at d
    exact ENNReal.ofReal_le_ofReal d
  choose R r m h using this
  choose A c h using fun n => TopologicalSpace.countable_cover_nhds (h n)
  refine ⟨⋃ n, (fun v u => R n v u ⊔ ball θ) '' A n, countable_iUnion fun n => (c n).image _, fun _ i => (mem_iUnion.1 i).elim fun n ⟨u, _, e⟩ => e ▸ (r n u).sup (.ball p.le),
    fun u => EMetric.mem_closure_iff.2 fun ε e => ?_⟩
  obtain ⟨n, e⟩ := ENNReal.exists_inv_nat_lt e.ne'
  obtain ⟨v, i, d⟩ := mem_iUnion₂.1 ((h n).ge (mem_univ u))
  exact ⟨_, ⟨Class.sup _ (m n v u) ⟨Class.submoduleClass_ball θ, Class.submoduleClass_ball θ⟩, _, mem_iUnion_of_mem n ⟨v, i, rfl⟩, rfl⟩, d.out.trans e⟩

theorem prod (x : Φ.Reached P X) (y : Φ.Reached P Y) : Φ.Reached P fun u => (X u).prod (Y u) := fun θ p => by
  simpa [Lin.Sub.prod_sup] using (x θ p).map₂ (y θ p) .prod (fun _ _ => .prod) (by fun_prop) fun P _ _ => P.mods.prod

theorem copy (x : Φ.Reached P X) {g} (h : ∀ u ⦃ι : Type⦄ [Finite ι] ⦃X : Φ.Star.Sub ι⦄, P u X → P u (perm g X)) : Φ.Reached P fun u => perm g (X u) := fun θ p => by
  obtain ⟨A, c, e, m⟩ := x θ p
  refine ⟨(fun R u => move g (R u)) '' A, c.image _, forall_mem_image.2 fun R r => (e R r).move g, fun u => ?_⟩
  dsimp only; rw [← move_lat, ← move_ball g, ← Hom.map_sup]
  refine map_mem_closure (continuous_move g) (m u) ?_
  rintro _ ⟨m, R, r, rfl⟩; exact ⟨⟨Class.modules_move_of_perm_invariant (h u) m.1, SubField.subField_modules_move g m.2⟩, _, ⟨R, r, rfl⟩, rfl⟩

theorem inf_ker (x : Φ.Reached P X) (f : Mat ι κ) : Φ.Reached P fun u => X u ⊓ Lin.Sub.ker f := fun θ p => by
  refine .of_tendsto (A := fun n u => lat (X u) ⊓ (ball (n + θ)).comap f ⊔ ball θ) (fun n => ?_) fun u => by
    simpa [← lat_inf_ker] using! (tendsto_inf_comap (lat_le_ball (X u)) ⊥ f θ).comp (tendsto_atTop_add_const_right _ θ tendsto_natCast_atTop_atTop)
  have q : 0 < n + θ := by positivity
  convert (x _ q).map₂ (x _ q) (fun M _ => M ⊓ (ball (n + θ)).comap f ⊔ ball θ)
    (fun _ _ r _ => by simpa using (r.inf_comap (.ball q.le) f q.le).sup (.ball p.le)) (by fun_prop) (fun P M _ m _ => by in_class <;> simp) using 2 with u
  rw [sup_comm (lat _), sup_inf_assoc_of_le _ (ball_le_comap ..), sup_comm (ball _), sup_assoc]; simp

theorem map [Φ.Generates] (x : Φ.Reached P X) (f : Mat ι κ) : Φ.Reached P fun u => (X u).map f := fun θ p => by
  refine .of_tendsto (A := fun n u => twist (-n) ((lat (X u)).map f) ⊓ ball 0 ⊔ ball θ) (fun n => ?_) fun u => by
    simpa using! (tendsto_saturate ((lat (X u)).map f) p.le).comp tendsto_natCast_atTop_atTop
  have q : 0 < n + θ := by positivity
  convert (x _ q).map₂ (x _ q) (fun M _ => twist (-n) (M.map f ⊔ ball (n + θ)) ⊓ ball 0 ⊔ ball θ)
    (fun _ _ r _ => ((r.map f).sup (.ball q.le)).twist_neg n.cast_nonneg p.le) (by fun_prop) (fun P M _ m _ => P.mods.sup (P.mods.inf (Class.submoduleClass_twist _ (by in_class; simp)) (by simp)) (by simp)) using 2 with u
  rw [Lin.Sub.map_sup, sup_assoc, sup_eq_right.2 (map_ball_le f _), Hom.map_sup, twist_ball, neg_add_cancel_left, sup_comm (twist _ _),
    sup_inf_assoc_of_le _ (ball_le_ball p.le), sup_comm (ball θ), sup_right_idem]

theorem inf_comap [Φ.Generates] (x : Φ.Reached P X) (y : Φ.Reached P Y) (f : Mat ι κ) : Φ.Reached P fun u => X u ⊓ (Y u).comap f := by
  convert ((x.prod y).inf_ker (f.comp .fst - .snd)).map .fst using 2 with u
  ext x; rw [mem_map_fst]; simp [Lin.Sub.Rel, sub_eq_zero]

theorem of_tendsto {A : ℕ → Ratios → Φ.Star.Sub ι} (h : ∀ n, Φ.Reached P (A n)) (t : ∀ u, Tendsto (A · u) atTop (𝓝 (X u))) : Φ.Reached P X := fun θ p =>
  .of_tendsto (h · θ p) fun u => ((continuous_lat_sup_ball p).tendsto _).comp (t u)

theorem exists_leads (x : Φ.Reached P X) : ∃ 𝓡 : Set (Posn → Φ.Star.Mod ι), 𝓡.Countable ∧ (∀ R ∈ 𝓡, Φ.Exact R) ∧ ∀ u, ∀ θ > 0,
    red (X u) ∈ closure {B | ∃ R ∈ 𝓡, ((P u).mods ⊓ (Maass.old Φ.consts).mods) (R u) ∧ lead θ (R u) = B} := by
  choose B c e h using fun n : ℕ => x (n + 1) n.cast_add_one_pos
  refine ⟨_, countable_iUnion c, fun R m => (mem_iUnion.1 m).elim (e · R), fun u θ p => mem_closure_of_frequently_of_tendsto
    ((mem_closure_iff_frequently.1 (h _ u)).mono ?_) (continuousAt_lead (X u) p (Nat.lt_floor_add_one _))⟩
  rintro _ ⟨m, R, r, rfl⟩; exact ⟨R, mem_iUnion_of_mem _ r, m, rfl⟩

end Reached
end HugePrime
end RankTwoForms.Integers
