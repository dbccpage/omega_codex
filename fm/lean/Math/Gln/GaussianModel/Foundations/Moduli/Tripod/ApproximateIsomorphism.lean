import Gln.GaussianModel.Foundations.Moduli.Tripod.NearlyEqualRanks
import Gln.GaussianModel.Foundations.Galois.Roots.AbsorbingFactor

noncomputable section
namespace GaussianFoundations.Moduli.Tripod
open Lin.Sub Set Filter Topology Galois
variable {Ω : Lin} {β β' μ ι κ : Type} [Finite β] [Finite β'] [Finite μ] [Finite ι] [Finite κ] {V : Rough Ω β} {V' : Rough Ω β'}
  {R R' S : Set Site} {t e u ε : ℝ} {n : ℕ}

section
variable (σ : β × β' ≃ μ) (z B : Ω.Sub β') (K : Ω.Sub μ)

def times (X : Ω.Sub (κ × β)) : Ω.Sub (κ × μ) := (X.tens B).reindex ((Equiv.prodAssoc ..).trans (.prodCongr (.refl _) σ))

theorem times_tens (b : Ω.Sub κ) (a : Ω.Sub β) : times σ B (b.tens a) = b.tens ((a.tens B).reindex σ) := by
  rw [times, ← reindex_reindex, tens_assoc]; generalize a.tens B = D; ext; simp [σ.surjective.forall]

theorem times_right (a : Ω.Sub β) : times σ B (a.right κ) = ((a.tens B).reindex σ).right κ := by simpa using times_tens σ B (⊤ : Ω.Sub κ) a

variable [Tensor Ω]

variable (V R t e u) in
structure Half : Prop where
  valid : V.Valid
  pos : 0 < u
  sites : V.In (On Rᶜ)
  on_z : On R z
  on_B : On R B
  le : z ≤ B
  null : (V.zero.left β' ⊔ z.right β).reindex σ ≤ K
  unit : exc B z * V.unit ≤ u
  top : size V t - e ≤ exc (((V.A t).tens B).reindex σ) K / u

variable (V R t) in
def Good (X : Ω.Sub (κ × β)) : Prop := On Rᶜ X ∧ V.zero.right κ ≤ X ∧ X ≤ (V.A t).right κ

namespace Half
variable {σ z B K} (h : Half V R t e u σ z B K) {X Y : Ω.Sub (κ × β)}
include h

theorem indep {X : Ω.Sub κ} (x : On Rᶜ X) : Indep X B := (On.indep_compl h.on_B x).symm
theorem zero : (V.zero.tens B).reindex σ ≤ K := (reindex_mono (inf_le_left.trans le_sup_left)).trans h.null

theorem zero_sup : times σ B (V.zero.right κ) ⊔ K.right κ = K.right κ := sup_eq_right.2 ((times_right ..).trans_le (right_mono h.zero))

theorem sup (x : On Rᶜ X) (y : On Rᶜ Y) : times σ B (X ⊔ Y) = times σ B X ⊔ times σ B Y := by
  rw [times, sup_tens (h.indep x) (h.indep y), reindex_sup]; rfl

theorem sup_zero (x : On Rᶜ X) : times σ B (X ⊔ V.zero.right κ) ⊔ K.right κ = times σ B X ⊔ K.right κ := by
  rw [h.sup x (Class.right _ h.sites.1), sup_assoc, h.zero_sup]

theorem exc_times_le₂ (x : On Rᶜ X) (y : On Rᶜ Y) : exc (times σ B X) (times σ B Y ⊔ K.right κ) ≤ exc B z * exc X Y := by
  rw [excess_of_ge₂ h.le, mul_comm, ← exc_right_sup_tens (h.indep x) (On.indep_compl h.on_z x).symm (h.indep y) (On.indep_compl h.on_z y).symm h.le,
    ← excess_reindex (_ ⊔ X.tens B) _ ((Equiv.prodAssoc ..).trans (.prodCongr (.refl _) σ)), reindex_sup, reindex_sup]
  refine excess_mono₃ le_sup_right (sup_le (le_sup_of_le_right ?_) le_sup_left)
  grw [← h.null, ← le_sup_right]; intro x; simp

theorem map (f : Mat κ ι) (x : On Rᶜ X) :
    times σ B (X.map (f.left β) ⊔ V.zero.right ι) ⊔ K.right ι = (times σ B X ⊔ K.right κ).map (f.left μ) ⊔ K.right ι := by
  rw [h.sup_zero (Class.map _ x), Lin.Sub.map_sup, sup_assoc, sup_eq_right.2 (map_le_iff.2 (right_le_comap K f)), times, times, map_tens (h.indep x)]
  simp only [reindex_eq_map, Lin.Sub.map_map]; congr 2; ext; simp

theorem good_map (f : Mat κ ι) (x : Good V R t X) : Good V R t (X.map (f.left β) ⊔ V.zero.right ι) :=
  ⟨Class.sup _ (Class.map _ x.1) (Class.right _ h.sites.1), le_sup_right,
    sup_le (map_le_iff.2 (x.2.2.trans (right_le_comap _ f))) (right_mono (h.valid.le_A t))⟩

theorem good_comap (f : Mat ι κ) (x : Good V R t X) : Good V R t (X.comap (f.left β) ⊓ (V.A t).right ι) :=
  ⟨Class.inf _ (Class.comap _ x.1) (Class.right _ (h.sites.2 t).1),
    le_inf ((right_le_comap _ f).trans (Lin.Sub.comap_mono _ x.2.1)) (right_mono (h.valid.le_A t)), inf_le_right⟩

theorem good_const {C : Ω.Sub κ} (o : On Rᶜ C) : Good V R t (C.tens (V.A t) ⊔ V.zero.right κ) :=
  ⟨Class.sup _ (Class.tens _ o (h.sites.2 t).1) (Class.right _ h.sites.1), le_sup_right, sup_le inf_le_right (right_mono (h.valid.le_A t))⟩

theorem good_step {Y a} (m : Y ∈ [V.A a, V.x a, V.m a]) : Good V R t ((Y ⊓ V.A t).right Unit) := by
  have : On Rᶜ Y ∧ V.zero ≤ Y := by have := h.sites.2 a; have := h.valid.zero_le a; clear h; aesop
  exact ⟨Class.right _ (Class.inf _ this.1 (h.sites.2 t).1), right_mono (le_inf this.2 (h.valid.le_A t)), right_mono inf_le_right⟩

variable (κ) in
theorem injects : Injects (Good V R t) (fun X => times σ B X ⊔ K.right κ) (V.zero.right κ) ((V.A t).right κ) V.unit u (Nat.card κ * e) := by
  have l := right_mono (κ := κ) (h.valid.le_A t); have p := h.valid.unit_pos
  refine ⟨h.pos, ⟨Class.right _ h.sites.1, le_rfl, l⟩, ⟨Class.right _ (h.sites.2 t).1, l, le_rfl⟩,
    fun x y => ⟨⟨Class.sup _ x.1 y.1, le_sup_of_le_left x.2.1, sup_le x.2.2 y.2.2⟩, Class.inf _ x.1 y.1, le_inf x.2.1 y.2.1, inf_le_of_left_le x.2.2⟩,
    And.right, fun x y => by rw [h.sup x.1 y.1, sup_sup_distrib_right], fun {X Y} x y => ?_, ?_⟩
  · rw [div_le_div_iff₀ h.pos p]; grw [excess_sup_le₂, (excess_eq_zero₂ (a := K.right κ)).2 le_sup_right, h.exc_times_le₂ x.1 y.1]
    linarith [mul_le_mul_of_nonneg_left h.unit (exc_nonneg X Y)]
  rw [h.zero_sup, times_right, excess_sup_self₃, excess_right₃, excess_right₃]
  have := h.top; unfold size at this; linear_combination (Nat.card κ : ℝ) * this

theorem abs_excess_sub_le₃ (x : Good V R t X) {Y d} (l : dist (times σ B X ⊔ K.right κ) Y ≤ d * u) :
    |exc X (V.zero.right κ) / V.unit - exc Y (K.right κ) / u| ≤ d + Nat.card κ * e := by
  simpa only [h.zero_sup] using (h.injects κ).abs_excess_sub_le₃ x l

theorem comap (f : Mat ι κ) (x : Good V R t X) : dist (times σ B (X.comap (f.left β) ⊓ (V.A t).right ι) ⊔ K.right ι)
    ((times σ B X ⊔ K.right κ).comap (f.left μ) ⊓ (((V.A t).tens B).reindex σ ⊔ K).right ι) ≤ Nat.card κ * e * u := by
  have key {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (A : Ω.Sub ι) {Z X} (l : Z ≤ X) : exc (A.map f ⊔ Z) X = rk A - rk (X.comap f ⊓ A) := by
    have := rk_exact f (A ⊓ X.comap f); rw [Lin.Sub.map_inf_comap, inf_assoc, inf_eq_right.2 (Lin.Sub.comap_mono f bot_le), inf_comm A (X.comap f)] at this
    rw [exc, sup_assoc, sup_eq_right.2 l, ← exc, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f A]
  have I := h.injects ι; have J := h.injects κ; have y := h.good_comap f x; have l := I.mono y I.top inf_le_right
  have a := I.exc_le I.top y; have b := J.sub_le_excess_div (h.good_map f I.top) x; have m := J.mono (h.good_map f y) x (sup_le (map_le_iff.2 inf_le_left) x.2.1)
  rw [h.map f y.1] at m; rw [h.map f I.top.1, key _ _ x.2.1, key _ _ le_sup_right] at b; rw [excess_of_ge₂ l, excess_of_ge₂ inf_le_right] at a
  rw [right_sup, ← times_right, dist_of_le (le_inf (map_le_iff.1 (le_sup_left.trans m)) l), ← div_le_iff₀ h.pos]; linear_combination a + b

theorem const {C : Ω.Sub κ} (l : R ⊆ S) (v : V.In (On S)) (k : On S K) (o : On Sᶜ C) :
    times σ B (C.tens (V.A t) ⊔ V.zero.right κ) ⊔ K.right κ = C.tens (((V.A t).tens B).reindex σ ⊔ K) ⊔ K.right κ := by
  rw [h.sup_zero (Class.tens _ (On.mono o (compl_subset_compl.2 l)) (h.sites.2 t).1), times_tens,
    tens_sup (On.indep_compl (Class.reindex _ (Class.tens _ (v.2 t).1 (On.mono h.on_B l))) o).symm (On.indep_compl k o).symm,
    sup_assoc, (sup_eq_right (a := C.tens K)).2 inf_le_right]

theorem dist_inf {X Y : Ω.Sub β} (x : Good V R t (X.right Unit)) (y : Good V R t (Y.right Unit)) {X' Y' a b}
    (l : dist ((X.tens B).reindex σ ⊔ K) X' ≤ a) (l' : dist ((Y.tens B).reindex σ ⊔ K) Y' ≤ b) :
    Good V R t ((X ⊓ Y).right Unit) ∧ dist (((X ⊓ Y).tens B).reindex σ ⊔ K) (X' ⊓ Y') ≤ e * u + (a + b) := by
  have := (h.injects Unit).dist_inf x y
  simp only [← right_inf, times_right, ← right_sup, dist_right, Nat.card_unique, Nat.cast_one, one_mul] at this
  exact ⟨right_inf (κ := Unit) X Y ▸ ((h.injects Unit).lat x y).2, (dist_triangle ..).trans (add_le_add this ((dist_inf_inf ..).trans (add_le_add l l')))⟩

theorem like {W : Rough Ω μ} (c : R.Countable) (w : W.Valid) (a : W.zero = K) (b : W.unit = u)
    (s : ∀ a, let near Y Z := dist (((Y ⊓ V.A t).tens B).reindex σ ⊔ K) Z ≤ e * u; near (V.A a) (W.A a) ∧ near (V.x a) (W.x a) ∧ near (V.m a) (W.m a)) :
    Like V W t (5 * e) := by
  obtain ⟨S, c, r, ov, ow⟩ := Site.exists_large ((Site.eventually_subset c).and (h.valid.eventually_on.and w.eventually_on)); subst a b
  have : 0 ≤ e := by simpa using (h.injects Unit).nonneg
  refine like_of_map (fun a => (a.tens B).reindex σ) c h.valid w ov ow h.sites (fun _ _ _ o => On.mono o (compl_subset_compl.2 r))
    (fun _ o => Class.reindex _ (Class.tens _ o (On.mono h.on_B r)))
    (fun _ _ => ⟨times σ B, fun x y _ => h.sup x y, h.exc_times_le₂, fun _ _ _ _ => times_tens ..⟩) h.unit h.zero (by linarith [h.top]) fun p l => ?_
  obtain ⟨x, d⟩ := h.dist_inf (h.good_step (a := p.1) (by simp)) (h.good_step (a := p.2.1) (by simp)) (s p.1).1 (s p.2.1).2.1
  convert (h.dist_inf x (h.good_step (a := p.2.2) (by simp)) d (s p.2.2).2.2).2.trans (le_of_eq ?_) using 5
  · have := h.valid.mono l; unfold Rough.step; clear * - this; order
  · rfl
  · ring

end Half
end

variable [Tensor Ω]

variable (V V' R R' t e u) in
structure NearIso (B : Ω.Sub β) (B' : Ω.Sub β') (K : Ω.Sub (β × β')) : Prop where
  left : Half V R' t e u (.refl _) V'.zero B' K
  right : Half V' R t e u (.prodComm ..) V.zero B K
  step {Y : Ω.Sub β} {Y' : Ω.Sub β'} {a : ℝ} : (Y, Y') ∈ [(V.A a, V'.A a), (V.x a, V'.x a), (V.m a, V'.m a)] →
    dist ((Y ⊓ V.A t).tens B' ⊔ K) (B.tens (Y' ⊓ V'.A t) ⊔ K) ≤ e * u

theorem NearIso.built {B B' K X X'} (h : NearIso V V' R R' t e u B B' K) (l : R ⊆ S) (l' : R' ⊆ S) (v : V.In (On S)) (v' : V'.In (On S))
    (k : On S K) (b : V.Built₂ V' (On Sᶜ) t n ι X X') : Good V R' t X ∧ Good V' R t X' ∧
      dist (times (.refl _) B' X ⊔ K.right ι) (times (.prodComm ..) B X' ⊔ K.right ι) ≤ (3 * n - 2 * Nat.card ι) * e * u := by
  have top : dist ((V.A t).tens B' ⊔ K) (B.tens (V'.A t) ⊔ K) ≤ e * u := by simpa using h.step (a := t) List.mem_cons_self
  have p (ι : Type) : 0 ≤ Nat.card ι * (e * u) := mul_nonneg (by simp) (dist_nonneg.trans top)
  induction b with
  | @step Y Y' a m =>
    refine ⟨h.1.good_step (List.mem_map_of_mem (f := Prod.fst) m), h.2.good_step (List.mem_map_of_mem (f := Prod.snd) m), ?_⟩
    norm_num [times_right, ← right_sup, tens_comm]; exact h.step m
  | @const ι _ C o =>
    refine ⟨h.1.good_const (On.mono o (compl_subset_compl.2 l')), h.2.good_const (On.mono o (compl_subset_compl.2 l)), ?_⟩
    grw [h.1.const l' v k o, h.2.const l v' k o, dist_sup_sup, dist_tens_le_card, reindex_refl, tens_comm, top, dist_self, dist_self]; linarith
  | @inf ι _ _ _ _ _ _ _ _ _ x y =>
    refine ⟨((h.1.injects ι).lat x.1 y.1).2, ((h.2.injects ι).lat x.2.1 y.2.1).2, (dist_triangle4_right ..).trans <| (add_le_add_three
      ((h.1.injects ι).dist_inf x.1 y.1) ((h.2.injects ι).dist_inf x.2.1 y.2.1) (dist_inf_inf ..)).trans (by push_cast; linarith [x.2.2, y.2.2])⟩
  | @map ι κ _ _ f _ _ _ _ x =>
    refine ⟨h.1.good_map f x.1, h.2.good_map f x.2.1, ?_⟩
    grw [h.1.map f x.1.1, h.2.map f x.2.1.1, dist_sup_sup, dist_map_le, dist_self, x.2.2]; push_cast; linarith [p ι, p κ]
  | @comap ι κ _ _ f _ _ _ _ x =>
    refine ⟨h.1.good_comap f x.1, h.2.good_comap f x.2.1,
      (dist_triangle4_right ..).trans ((add_le_add_three (h.1.comap f x.1) (h.2.comap f x.2.1) (dist_inf_inf ..)).trans ?_)⟩
    grw [dist_comap_le, x.2.2, dist_right, reindex_refl, tens_comm, top]; push_cast; linarith

theorem exists_iso (t : ℝ) (p : 0 < ε) : ∃ δ > 0, ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] ⦃β β' : Type⦄ [Finite β] [Finite β'] ⦃V : Rough Ω β⦄
    ⦃V' : Rough Ω β'⦄ ⦃R R'⦄, V.In (On R) → V'.In (On R') → Disjoint R R' → V.Close δ V' → ∃ u B B' K, NearIso V V' R R' t ε u B B' K := by
  obtain ⟨T, hT, t, ht, rfl⟩ : ∃ T : ℝ, 0 < T ∧ ∃ s ≤ 1 / 2, T * s = t :=
    ⟨2 * |t| + 1, by positivity, t / _, (div_le_iff₀ (by positivity)).2 (by linarith [le_abs_self t]), mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨c, c0, c1, ce⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ c * (48 * T) ≤ ε :=
    ⟨min (1 / 2) (ε / (48 * T)), by positivity, min_le_left .., (le_div_iff₀ (by positivity)).1 (min_le_right ..)⟩
  obtain ⟨k, q, hk⟩ := Real.exists_nat_pos_inv_lt (pow_pos c0 2)
  refine ⟨_, tolerance_pos₂ hT q, fun Ω _ _ β β' _ _ V V' R R' o o' d h => ?_⟩
  have u : Cut R V T k := ⟨hT, q, o, h.left⟩; have v : Cut Rᶜ V' T k := ⟨hT, q, o'.on d.subset_compl_left, h.right⟩
  have m : c ∈ Icc 0 1 := ⟨c0.le, by linarith⟩; have tc : t + c ≤ 1 := by linarith
  obtain ⟨G, g⟩ := h.exists_graph ⟨R, o, v.sites⟩; replace g := u.isStep v g m; generalize u.ind v (G (T * c)) = G at g
  have pu := h.left.unit_pos; have pv := h.right.unit_pos; have t1 : t ≤ 1 := by linarith
  have f := (Leg.sq_le (n := 12 * k ^ 2)).trans (b := _) (c := c ^ 2) (by linarith [mesh (k := k), Leg.sq_le (n := k), sq_nonneg c])
  have a := abs_le.1 ((u.leg.scale_A.near c m).trans f); have b := abs_le.1 ((v.leg.scale_A.near c m).trans f)
  have unit {β : Type} [Finite β] {V : Rough Ω β} {R t} (u : Cut R V T k) (l : t ≤ 1) : exc (V.A (T * t)) V.zero = rk (u.leg.A t) * (V.unit * T) := by
    rw [RankedSubquotient.rk_eq, u.val_A' l, div_mul_cancel₀ _ u.toRankedSubquotient.pos.ne']
  have val (a b) : a.val.tens b.val ⊔ G.1 = ((u.plane v).l a ⊓ (u.plane v).r b ⊔ G).1 := by rw [RankedSubquotient.val_sup, Cut.val_l_r, sup_assoc, sup_eq_right.2 G.3]
  have ex (X Y : (u.prod v).Sub) := (div_eq_iff (mul_pos pu pv).ne').1 (u.excess_val_div_unit v X Y)
  have top (a b) {x y} (e : rk a * rk b = x * y) (x0 : 0 ≤ x) (x2 : x ≤ 2) (l : -c ^ 2 ≤ y - c)
      (r : rk ((u.plane v).l a ⊓ (u.plane v).r b ⊓ G) ≤ 17 * (k : ℝ)⁻¹) :
      x * T - ε ≤ exc (a.val.tens b.val) G.1 / (T * (c + c ^ 2) * (V.unit * V'.unit)) := by
    rw [← excess_sup_self₃, val, ex, excess_sup_self₃, excess_eq_rank_sub_rank_inf₂, Plane.rk_inf, e, mul_div_mul_right _ _ (mul_pos pu pv).ne', le_div_iff₀ (by positivity)]
    grw [← ce]; linear_combination T ^ 2 * (r + 17 * hk.le + x * l + 2 * c ^ 2 * x2 + 27 * sq_nonneg c + 48 * (pow_pos c0 3).le)
  refine ⟨T * (c + c ^ 2) * (V.unit * V'.unit), (u.leg.A c).1, (v.leg.A c).1, G.1,
    ⟨h.left.1, by positivity, o.on d.subset_compl_right, o'.1, v.val_A' m.2 ▸ (o'.2 _).1, (v.leg.A c).3, by rw [reindex_refl]; exact G.3, ?_, ?_⟩,
    ⟨h.right.1, by positivity, v.sites, o.1, (u.leg.A c).2, (u.leg.A c).3, le_trans (by rw [← flip]; simp [Rough.null]) G.3, ?_, ?_⟩, fun {Y Y' a} m => ?_⟩
  · rw [v.val_A' m.2, unit v m.2]; linear_combination T * V.unit * V'.unit * b.2
  · rw [size, unit u t1, ← u.val_A' t1, reindex_refl]
    exact le_of_eq_of_le (by field_simp) (top (u.leg.A t) _ rfl (rk_nonneg _) (u.leg.rk_le _) b.1 (g.rk_inf_le tc le_rfl))
  · rw [u.val_A' m.2, unit u m.2]; linear_combination T * V.unit * V'.unit * a.2
  · rw [size, unit v t1, ← v.val_A' t1, tens_comm]
    exact le_of_eq_of_le (by field_simp) (top _ (v.leg.A t) (mul_comm ..) (rk_nonneg _) (v.leg.rk_le _) a.1
      (by rw [inf_comm ((u.plane v).l _)]; exact g.flip.rk_inf_le tc le_rfl))
  have key {y y'} (l : dist ((u.plane v).l y ⊓ (u.plane v).r (v.leg.A c) ⊔ G) ((u.plane v).l (u.leg.A c) ⊓ (u.plane v).r y' ⊔ G) ≤ 2 * c ^ 2 + 46 * (k : ℝ)⁻¹) :
      dist (y.1.tens (v.leg.A c).1 ⊔ G.1) ((u.leg.A c).1.tens y'.1 ⊔ G.1) ≤ ε * (T * (c + c ^ 2) * (V.unit * V'.unit)) := by
    rw [val, val, dist_eq_excess_add_excess, ex, ex]; rw [dist_eq_excess_add_excess] at l; grw [← ce]
    linear_combination T ^ 2 * V.unit * V'.unit * (l + 46 * hk.le + 48 * (pow_pos c0 3).le)
  have x := h.left.mono (mul_le_of_le_one_right hT.le t1); have y := h.right.mono (mul_le_of_le_one_right hT.le t1)
  have k₀ := key (g.dist_step (t := min t (a / T)) (by grw [min_le_left, tc]) 0)
  have k₁ := key (g.dist_step tc (a / T)); have k₂ := key (g.swap.dist_step tc (a / T))
  simp only [Cut.plane_U, Cut.plane_V, Leg.x_zero, inf_top_eq, u.leg.mono.map_inf, v.leg.mono.map_inf, RankedSubquotient.val_inf, u.val_A' t1, v.val_A' t1,
    Cut.val_x, Cut.val_m, u.val_A (a / T), v.val_A (a / T), mul_div_cancel₀ a hT.ne', ← inf_assoc, inf_eq_left.2 x, inf_eq_left.2 y] at k₀ k₁ k₂
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m; rw [inf_comm Y, inf_comm Y']
  rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption

theorem exists_like (t : ℝ) (p : 0 < ε) : ∃ δ > 0, ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] ⦃β β' : Type⦄ [Finite β] [Finite β'] ⦃V : Rough Ω β⦄
    ⦃V' : Rough Ω β'⦄, V.Apart V' → V.Close δ V' → Like V V' t ε := by
  obtain ⟨δ, d, H⟩ := exists_iso t (ε := ε / 10) (by positivity)
  refine ⟨δ, d, fun Ω _ _ β β' _ _ V V' ⟨S, o, o'⟩ h => ?_⟩
  obtain ⟨R, l, c, o⟩ := h.left.exists_subset o; obtain ⟨R', l', c', o'⟩ := h.right.exists_subset o'
  obtain ⟨u, B, B', K, i⟩ := H o o' (disjoint_compl_right.mono l l') h
  let f Y := B.tens (Y ⊓ V'.A t) ⊔ K; let W : Rough Ω (β × β') := ⟨K, u, fun a => f (V'.A a), fun a => f (V'.x a), fun a => f (V'.m a)⟩
  have m : Monotone f := fun _ _ _ => by unfold f; gcongr
  have w : W.Valid := ⟨i.1.pos, m.comp h.right.mono, m.comp_antitone h.right.anti_x, m.comp_antitone h.right.anti_m, by simp [W, f],
    fun a => (m (h.right.le a)).trans (m.map_inf_le ..)⟩
  have z : 0 ≤ ε / 10 * u := mul_nonneg (by positivity) i.1.pos.le
  have x : Like V W t _ := i.1.like c' w rfl rfl fun a => by
    simp only [reindex_refl]; exact ⟨i.step (a := a) (.head _), i.step (a := a) (.tail _ (.head _)), i.step (a := a) (.tail _ (.tail _ (.head _)))⟩
  have y : Like V' W t _ := i.2.like c w rfl rfl fun a => by simpa only [tens_comm, W, f, dist_self, and_self] using z
  exact (x.trans y.symm).mono le_rfl (by linarith)

theorem size_le {δ} (h : V.Near δ) (p : 0 < δ) (l : t ≤ δ⁻¹) : size V t ≤ δ⁻¹ + δ := by
  have := (abs_le.1 (h.rk_step p l 0 0)).2; simp only [h.step_A, max_self, sub_zero] at this
  unfold size; linarith [max_le l (inv_pos.2 p).le]

theorem close_trans [ByRanks] (p : 0 < ε) : ∃ δ > 0, ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] ⦃ι κ μ : Type⦄ [Finite ι] [Finite κ] [Finite μ]
    ⦃U : Rough Ω ι⦄ ⦃V : Rough Ω κ⦄ ⦃W : Rough Ω μ⦄, U.Close δ V → V.Close δ W → U.Close ε W := by
  obtain ⟨η, e, s, H⟩ := close_of_ranks p
  obtain ⟨t, q, b⟩ := ((eventually_gt_atTop 0).and (s.eventually_all.2 fun τ _ => (eventually_ge_atTop τ.deg).and (eventually_ge_atTop τ.size))).exists
  obtain ⟨δ, d, H'⟩ := exists_like t (ε := η / (t * (t + t⁻¹))) (by positivity)
  have m : 0 < min δ (min η t⁻¹) := by positivity
  refine ⟨_, m, fun Ω _ _ ι κ μ _ _ _ U V W h h' => ?_⟩
  obtain ⟨g, a⟩ := h'.left.exists_apart h'.right.toValid; rw [← Rough.close_perm_right (g := g)] at h' ⊢
  refine H (h.mono m (by simp)) (h.left.of_le m (by simp)) (h'.right.of_le m (by simp)) fun τ k =>
    (H' a (h'.mono m (by simp)) h.left.toValid τ (b τ k).1).trans ?_
  have := size_le (t := τ.deg) (h.left.of_le m (by simp)) (inv_pos.2 q) (by simpa using (b τ k).1)
  grw [mul_le_mul_of_nonneg_left this τ.size_nonneg, inv_inv, (b τ k).2, div_mul_cancel₀ _ (by positivity)]

theorem transitive [ByRanks] : Transitive :=
  ⟨fun _ p => let ⟨δ, d, H⟩ := close_trans p; ⟨δ, d, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h' => H h h'⟩⟩

theorem built_map {k k' : Class Ω} {X X'} (j j' : Emb Ω Ω) (e : ∀ {ι : Type} [Finite ι] {C : Ω.Sub ι}, k C → j' C = j C ∧ k' (j C))
    (b : V.Built₂ V' k t n ι X X') : (V.map (j ·)).Built₂ (V'.map (j' ·)) k' t n ι (j X) (j' X') := by
  induction b <;> simp only [tens, Hom.map_inf, Hom.map_sup, Lax.map_right, Lax.map_left, Hom.map_map, Hom.map_comap]
  case step a m => exact .step (a := a) (List.mem_map_of_mem (f := Prod.map (j ·) (j' ·)) m)
  case const o => rw [(e o).1]; exact .const (e o).2
  case inf x y => exact x.inf y
  case map x => exact x.map _
  case comap x => exact x.comap _

instance alike : Alike := ⟨fun t n ε p => by
  classical
  obtain ⟨δ, d, H⟩ := exists_iso t (ε := ε / (3 * n + 1)) (by positivity)
  refine ⟨δ, d, fun Ω _ _ β β' ι _ _ _ V V' R Y Y' c o o' h b => ?_⟩
  obtain ⟨g, d⟩ := Site.exists_disjoint c c; have og : (V'.map (perm g ·)).In (On (g '' R)) := o'.map fun _ o => On.image o g
  obtain ⟨u, B, B', K, i⟩ := H o og d (by simpa)
  obtain ⟨S, s, l, l', k⟩ := Site.exists_large ((Site.eventually_subset c).and ((Site.eventually_subset (c.image g)).and (eventually_on K)))
  obtain ⟨f⟩ : Nonempty (Site ≃ ↑Sᶜ) := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite S (s.le_aleph0.trans_lt Cardinal.aleph0_lt_mk)).symm
  have ex (g : Equiv.Perm Site) (l : g '' R ⊆ S) := exists_shift Ω (j := R.piecewise g fun x => f x) <| (injective_piecewise_iff R).2
    ⟨g.injective.injOn, (Subtype.val_injective.comp f.injective).injOn, fun x m y _ e => (f y).2 (l ⟨x, m, e⟩)⟩
  obtain ⟨j, a⟩ := ex 1 (by simpa); obtain ⟨j', a'⟩ := ex g l'
  replace b := built_map (k' := On Sᶜ) j j' (fun o => ⟨a'.congr a o (by simp +contextual), by
    obtain ⟨T, m, c, o⟩ := On.exists_countable o; obtain ⟨g, e⟩ := Site.exists_extend c a.injective.injOn
    rw [a.eq o e, on_perm]; exact On.mono o fun x h => by rw [mem_preimage, e x h, piecewise_eq_of_notMem _ _ _ (m h)]; exact (f x).2⟩) b
  have e : V.map (j ·) = V := o.map_congr (g := id) fun _ o => (a.eq (g := 1) o (by simp +contextual)).trans (perm_one _)
  have e' : V'.map (j' ·) = V'.map (perm g ·) := o'.map_congr fun _ o => a'.eq o (by simp +contextual)
  rw [e, e'] at b; obtain ⟨x, x', r⟩ := i.built l l' (o.on l) (og.on l') k b
  have v := i.1.abs_excess_sub_le₃ x r; have v' := i.2.abs_excess_sub_le₃ (d := 0) x' ((dist_self _).trans_le (by simp))
  rw [← e] at v; rw [← e', abs_sub_comm] at v'; simp only [Rough.map, ← Lax.map_right, Emb.excess_hom_eq] at v v'
  grw [abs_sub_le _ (exc (times (.prodComm ..) B (j' Y') ⊔ K.right ι) (K.right ι) / u), v, v']; field_simp; linarith⟩

end GaussianFoundations.Moduli.Tripod
