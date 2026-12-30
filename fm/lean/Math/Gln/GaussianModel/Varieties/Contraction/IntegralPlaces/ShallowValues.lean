import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.PascalLines
import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.GenericRanks
import Gln.GaussianModel.Varieties.Transfer.RankLimits

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Integral
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Laurent Filter Setting Ground Matrix Topology GaussianCohomology MulOpposite RamanujanBound
open Pascal (Lossless Alike line Mark)
open Maass.Reduction.ValuationRanks.Valuations (pol pol_eq rk_poles)
open RankTwoForms.Planes (Width Short)
variable [Ground] {α β Λ I N : Type} [Fintype α] [Fintype β] [Fintype Λ] [DecidableEq Λ] [Ring N] [Norm N] [Neumann N] {ε : ℝ} {D : ℕ}

open Lin.Sub in
theorem rankAt_le {v} (φ : (integralOperators₂ v)ᵐᵒᵖ →+* N) {m : Matrix α β (integralOperators₂ v)ᵐᵒᵖ} {X : Matrix α β Ops} (h : ∀ p q, ‖up (m p q) - X p q‖ ≤ ε) :
    rankAt v X ≤ mrank (m.map φ) + Fintype.card α * Fintype.card β * (2 * ε) := by
  let J {Ω : Lin} (A : α → β → Ω.Sub (Unit ⊕ Unit)) : Ω.Sub (α ⊕ (α × β)) := inter fun p : α × β => (A p.1 p.2).comap (.pull (Sum.map (fun _ => p.1) fun _ => p))
  let f : GaussianFoundations.Mat (α ⊕ (α × β)) β := (Mat.sumFst α).comp .snd; let Y := J fun p q => (toMap (up (m p q))).graph
  have mem (u) : u ∈ Y ↔ ∀ p q, (m p q).unop.1 (u (.inl p)) = u (.inr (p, q)) := by simp [Y, J, Lin.Map.mem_graph, funext_iff, Unique.forall_iff]; rfl
  have b : Bdl Y := Class.inter _ fun _ => Class.comap _ (m ..).unop.2.bdl
  have r : Fintype.card α ≤ rk Y := (rk_map_le .fst Y).trans_eq' <| by
    rw [top_unique (a := Y.map .fst) fun u _ => Lin.Sub.mem_map.2 ⟨Sum.elim u fun p => (m p.1 p.2).unop.1 (u p.1), (mem _).2 fun _ _ => rfl, show Mat.fst.app _ = u by simp⟩]; simp
  have x := le_mrank (mirrored φ) (mᵀ.map unop)
  grw [← mrank_unop, im, tail_anti (Lin.Sub.map_mono _ (map_sheaf_le (X := Y) (.pair .fst f) (isWhole_ofMatrix _).bdl (by simp +contextual [mem, Lin.Map.mem_graph, f]))),
    map_map_eq _ _ _ f, tail_le_share, share, Places.image_map, image_sheaf v b] at x
  have y : exc (val v Y) (J fun p q => value v (X p q)) ≤ Fintype.card α * Fintype.card β * (2 * ε) := by
    grw [show val v Y ≤ J fun p q => value v (up (m p q)) from fun u k => mem_inter.2 fun p => (val v).le_comap (fun _ k => mem_inter.1 k p) k, excess_le_dist₂, dist_inter]
    exact (Finset.sum_le_card_nsmul _ _ (2 * ε) fun p _ => by unfold value; grw [dist_comap_le, Spec.dist_le, dist_graph, h]).trans (by simp)
  change _ - rk (J (fun p q => value v (X p q)) ⊓ ker f) ≤ _
  linarith [show exc (val v Y ⊓ ker f) (J (fun p q => value v (X p q)) ⊓ ker f) ≤ exc (val v Y) (J fun p q => value v (X p q)) by
    grw [excess_inf_le₂, excess_eq_zero₂.2 inf_le_right, add_zero, inf_le_left], rk_exact f (val v Y), (val v).rk_eq Y,
    excess_eq_rank_sub_rank_inf₂ (val v Y ⊓ ker f) (J (fun p q => value v (X p q)) ⊓ ker f), rk_mono (inf_le_right (a := val v Y ⊓ ker f) (b := J (fun p q => value v (X p q)) ⊓ ker f))]

structure GenericOnShallowValues (l : Filter I) (v : I → L.Place) : Prop where
  lossless : Lossless l (fun i => val (v i)) Kbar.toClass
  alike (b : ℕ) {J : Type} [Finite J] (m : J → Mark) : ∀ ε > 0, ∃ M : J → _, (∀ j, Kbar (M j)) ∧ Alike ε M (line matrices (Real.log b) <| m ·) ∧
    ∀ᶠ i in l, Alike ε (val (v i) <| M ·) fun j => val (v i) (line matrices (Real.log b) (m j))

theorem ratio_mul (b : ℕ) : (Width.N τ).Ratio (b * τ.N ·) b := by simpa using (Width.N τ).ratio_mul b (Width.N τ).ratio_self

open Pascal Galois Integers in
theorem GenericOnShallowValues.tendsto {l : Filter I} {v} (h : GenericOnShallowValues l v) (A : Matrix α β (Λ × Qbar × ℝ ⊕ F)) {b : ℕ} (pos : 0 < b) (P : I → Legs fun i (_ : Λ) => b * τ.N i)
    (off : ∀ i p q y, A p q = .inr y → Lies (P i).frame.sitesᶜ y) : Tendsto (fun i => rankAt (v i) (A.map (Sum.elim (P i).jet toOps))) l (𝓝 (germs.lineRank b A)) := by
  replace pos := Nat.cast_pos (α := ℝ).2 pos
  obtain ⟨J, _, s, A, rfl⟩ := exists_finite A
  rw [show germs = germsOf by with_unfolding_all rfl, lineRank_eq A s id pos]
  refine (tendsto_iff_ultrafilter ..).2 fun 𝒰 le => ?_
  obtain ⟨σ, e⟩ := h.lossless.exists_limit le
  rw [← formRank_map A _ _ _ σ (fun _ => graphIn_mem _) (Y := fun j => Maass.ulim 𝒰 fun i => val (v i) (line matrices (Real.log b) (markOf s j))) fun K k => eq_of_forall_dist_le fun ε pos => ?_]
  · simp only [e]
    refine (Pascal.tendsto_formRank A _ 𝒰 _ _).congr fun i => .trans (by simp only [point_apply, graph_toOps, id]) ((relRank_legs A s (point (v i)) (exact_val _) (toMap <| toOps ·) (P i)
      (fun _ => Real.log b) (fun _ => (Real.exp_log pos).symm ▸ ratio_mul b) fun p q c e => by rw [graph_toOps, ← Ground.lies_iff]; exact off i p q c (by simp [e])).symm.trans ?_)
    unfold rankAt; congr! 3 with p q; simp only [Matrix.map_apply]; cases A p q <;> rfl
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos pos) (Nat.card ((α × β) × J × Bool))
  obtain ⟨M, mem, self, near⟩ := h.alike b (markOf s) δ d
  have a := ((Alike.ulim 𝒰 (A := fun i j => val (v i) (M j)) (le near)).comp (Prod.snd (α := α × β))).dist_meet (fun p => name (s p.2.1).1) (σ K)
  simp only [← e (M _)] at a; rw [meet_map σ (fun _ => mem _) k] at a
  exact (dist_triangle_left ..).trans ((add_le_add a ((self.comp Prod.snd).dist_meet _ K)).trans (by linarith))

theorem tendsto_pol {l : Filter I} {v : I → L.Place} (h : Lossless l (fun i => val (v i)) Kbar.toClass) (x : F) : Tendsto (fun i => pol (val (v i)) (toMap (toOps x))) l (𝓝 0) := by
  have key {Ω : Lin} [Ranked Ω] (X : Ω.Sub (Unit ⊕ Unit)) : dist X (.ker .fst) = 2 * rk (X.map .fst) - rk X + 1 := by
    rw [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, show rk (Lin.Sub.ker .fst : Ω.Sub (Unit ⊕ Unit)) = 1 by rw [← inf_top_eq (Lin.Sub.ker _)]; exact (rk_prod ⊥ ⊤).trans (by simp)]
    linarith [rk_exact .fst X]
  have top {Ω : Lin} : (⊥ : Ω.Sub Unit).prod (⊤ : Ω.Sub Unit) = .ker .fst := inf_top_eq _
  convert ((h (graphIn_mem x) (Kbar.prod Kbar.bot Kbar.top)).div_const 2).const_sub 1 using 2
  · rw [Lax.map_prod, Lax.map_top, Lax.map_bot, top, key, pol_eq, ← graph_toOps]; simp [-graph_toOps]
  · rw [top, key, ← graph_toOps]; simp [-graph_toOps]

theorem exists_near {v} (x : Ops) (pos : 0 < ε) : ∃ y : (integralOperators₂ v)ᵐᵒᵖ, ‖up y - x‖ ≤ pol (val v) (toMap x) + ε := (exists_integral x pos).imp fun _ h => by grw [h, tailOf_le_val, pol_eq]

def embed : F →+* Ops := (copyAlong coefSites).comp toOps.toRingHom

omit [Ground] in
theorem map_copy {R R' : Type} [OpField R] [OpField R'] (φ : R →ₒ R') (e x) : φ (copyAlong e x) = copyAlong e (φ x) := by
  obtain ⟨S, c, l⟩ := Laurent.exists_lies x
  obtain ⟨g, h⟩ := Site.exists_extend c e.injective.injOn
  rw [copyAlong_eq l h, copyAlong_eq (φ.lies_iff.2 l) h]; exact φ.map_smul' ..

theorem mrank_embed (A : Matrix α β (Λ × Qbar × ℝ ⊕ F)) {b : ℝ} (pos : 0 < b) {n} (P : Legs n) (r : ∀ k : Λ, (Width.N τ).Ratio (n · k) b) (off : Set.range coefSites ⊆ P.frame.sitesᶜ) :
    mrank (A.map (Sum.elim P.jet embed)) = germs.lineRank b A := by
  obtain ⟨S, c, l⟩ := Laurent.exists_lies fun p q => (A p q).elim (fun _ => (0 : Ops)) toOps
  obtain ⟨g, h⟩ := Site.exists_extend c coefSites.injective.injOn
  replace l {p q y} (e : A p q = .inr y) : Lies S (toOps y) := by simpa [e] using lies_pi.1 (lies_pi.1 l p) q
  rw [← Ground.mrank_legs A pos { P with frame := P.frame.move g⁻¹ } r fun p q y e => (toOps.lies_iff.1 (l e)).mono fun s m k => off ⟨s, (h s m).symm⟩ (by
    obtain ⟨_, k, rfl⟩ := Finset.mem_image.1 k; simpa using! k), eq_comm, ← mrank_map _ (MulSemiringAction.toRingHom _ Ops g)]
  refine congrArg _ (Matrix.ext fun p q => ?_)
  obtain e | e : (∃ s, A p q = .inl s) ∨ ∃ y, A p q = .inr y := by cases A p q <;> simp
  all_goals obtain ⟨y, e⟩ := e; simp only [Matrix.map_apply, e]
  exacts [toMap.injective (Lin.Map.graph_injective ((graph_smul g).trans (by
      change perm g ((perm g⁻¹).onMap (toMap (P.jet y))).graph = _; simp [← Hom.map_graph, ← perm_mul]))),
    (copyAlong_eq (l e) h).symm]

theorem norm_embed {v} (y : (integralOperators₂ v)ᵐᵒᵖ) (x) : ‖up ((copy coefSites).op y) - embed x‖ = ‖up y - toOps x‖ := by rw [up_copy, embed, RingHom.comp_apply, ← map_sub, Neumann.norm_map]; rfl

variable (A : Type) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [IsLocalization.Away (D : ℤ) A] [Algebra A Qbar] {v : ℕ → L.Place} (ρ : ∀ t, Root D (v t))

def lifts : Subalgebra Qbar (F × ∀ t, ((ρ t).toLocal A).Coef) where
  carrier := {x | ∃ y : ∀ t, (integralOperators₂ (v t))ᵐᵒᵖ, Tendsto (up <| y ·) atTop (𝓝 (toOps x.1)) ∧ ∀ t, Hat.of (ρ t).π ^ 1 ∣ (x.2 t).unop.1 - ((ρ t).coef A (y t)).unop.1}
  mul_mem' := fun ⟨y, a, b⟩ ⟨z, c, d⟩ => ⟨y * z, by simpa using a.mul c, fun t => by rw [Pi.mul_apply, map_mul]; exact dvd_mul_sub Hat.comm (d t) (b t)⟩
  add_mem' := fun ⟨y, a, b⟩ ⟨z, c, d⟩ => ⟨y + z, by simpa using a.add c, fun t => by rw [Pi.add_apply, map_add]; exact ((b t).add (d t)).trans (add_sub_add_comm ..).symm.dvd⟩
  algebraMap_mem' c := ⟨fun _ => algebraMap _ _ c, tendsto_const_nhds, fun t => by rw [AlgHom.commutes]; exact ⟨0, (sub_self (algebraMap Qbar (ρ t).O c)).trans (mul_zero _).symm⟩⟩

omit [IsDomain A] [IsPrincipalIdealRing A] in
theorem Root.exists_legs [Transfer.Rational A] {v} (ρ : Root D v) {b : ℕ} (pos : 0 < b) (c : Λ → ℕ) (c0 : ∀ k, 0 < c k) {n} (e : n = fun i k => b * τ.N i * c k) :
    ∃ (P' : Transfer.Legs (ρ.toLocal A) n) (P : Legs fun i (_ : Λ) => b * τ.N i), Set.range coefSites ⊆ P.frame.sitesᶜ ∧ ∀ s a, IsIntegral A a → ∀ η ≥ 0,
      ρ.Congruent (c s.1) η s.2.1 a → ∃ y u : (integralOperators₂ v)ᵐᵒᵖ, ‖up (y - u * op ρ.π) - P.jet s‖ ≤ η ∧ ∀ 𝔣, P'.jet 𝔣 (s.1, a, s.2.2) = op (𝔣.shift (Hat.of y.unop)) := by
  subst e
  have short (n) : Short (b * τ.N · * n) := ⟨b * n, .of_forall fun _ => (mul_right_comm ..).le⟩
  have le (i) := Nat.le_mul_of_pos_left (τ.N i) pos
  obtain ⟨P, o, h⟩ := Legs.exists_fits D A (fun k => short (c k)) fun i k => (le i).trans (Nat.le_mul_of_pos_right _ (c0 k))
  refine (h ρ).imp fun P' h => ⟨P.coarse, o, fun ⟨k, _, t⟩ a int η p c => ?_⟩
  obtain ⟨⟨y, e⟩, u, l⟩ := And.intro (P.exists_up (k := k) ρ.acts (short _) (mem_away int) t) (P.lucas (by simpa using short 1) le (c0 k) p c t)
  exact ⟨y, u, by rwa [map_sub, e, sub_right_comm], h _ y int e⟩

theorem shallowLines (q : ℕ → ℕ+) (σ : ℕ → Qbar ≃+* Qbar) (calm : GenericOnShallowValues atTop v) (h : ∀ a ∈ away D, ∀ η > 0, ∀ᶠ t in atTop, (ρ t).Congruent (q t) η a (σ t a)) {l : Ultrafilter ℕ}
    (le : (l : Filter ℕ) ≤ atTop) : Transfer.ShallowLines germs l (fun t => (ρ t).place A (q t) (σ t)) (lifts A ρ) := by
  rintro Λ _ _ side _ pos ⟨b, rfl⟩
  have := Transfer.Rational.of_away (A := A) D; have b0 := Nat.cast_pos.1 pos
  choose P' P off near using fun t => (ρ t).exists_legs A b0 (fun k => if side k then q t else 1) (fun _ => by split <;> simp)
    (n := fun i k => ⌈(b : ℝ) * Transfer.unitOn ((ρ t).place A (q t) (σ t)) (side k) i⌉₊) (by ext; rw [← Nat.cast_mul, Nat.ceil_natCast, Transfer.unitOn, mul_right_comm, mul_assoc])
  refine ⟨P', fun {α β} _ _ M int ε e0 => le ?_⟩
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (show 0 < ε / 4 by positivity) (Fintype.card α * Fintype.card β)
  let X (t) := (M.map (Sum.map id (·.1.1))).map (Sum.elim (P t).jet embed)
  have rank (t) := mrank_embed (M.map (Sum.map id (·.1.1))) pos (P t) (fun _ => ratio_mul b) (off t)
  have lim : Tendsto (fun t => rankAt (v t) (X t)) atTop (𝓝 (mrank (X 0))) := by
    have e (t) : X t = (M.map (Sum.map id (copyAlong coefSites ·.1.1))).map (Sum.elim (P t).jet toOps) := Matrix.ext fun p q => by
      simp only [X, Matrix.map_apply]; cases M p q; exacts [rfl, (map_copy toOps.toOpHom ..).symm]
    have o (t p q y) : M.map (Sum.map id (copyAlong coefSites ·.1.1)) p q = .inr y → Lies (P t).frame.sitesᶜ y := by
      rw [Matrix.map_apply]; cases M p q <;> rintro ⟨⟩; exact (lies_copyAlong ..).mono (off t)
    simp only [e]; rw [Ground.mrank_legs _ pos _ (fun _ => ratio_mul b) (o 0)]; exact calm.tendsto _ b0 P o
  have entry (i j) : ∀ᶠ t in atTop, ∃ y, ‖up y - X t i j‖ ≤ η ∧ ∀ W, Hat.of (ρ t).π ∣ ((M i j).elim (fun s => (P' t).jet ((ρ t).frame W)
      (s.1, Transfer.conjOn ((ρ t).place A (q t) (σ t)) (side s.1) s.2.1, s.2.2)) fun x => Transfer.coef (x.1.2 t)).unop - ((ρ t).frame W).shift (Hat.of y.unop) := by
    simp only [X, Matrix.map_apply]; rcases e : M i j with s | ⟨x, y, lim, d⟩
    · filter_upwards [h _ (mem_away (int i j s e)) η η0] with t c
      obtain ⟨y, u, l, k⟩ := near t s (Transfer.conjOn ((ρ t).place A (q t) (σ t)) (side s.1) s.2.1) ((int i j s e).map_of_comp_eq (.id A) _ (Transfer.Rational.eq _).symm) η η0.le
        (by cases side s.1; exacts [(ρ t).congruent_self η0 (mem_away (int i j s e)), c])
      exact ⟨_, l, fun W => by simp [k]⟩
    filter_upwards [Metric.tendsto_nhds.1 lim η η0] with t l
    exact ⟨_, (norm_embed (y t) x.1).trans_le ((dist_eq_norm ..).ge.trans l.le), fun W => by simpa [Root.shift_coef] using! d t⟩
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (entry i), lim.eventually_const_le (sub_lt_self _ (half_pos e0))] with t entry low
  rintro _ ⟨W, rfl⟩ K _ _ Q N kill whole fin
  choose y l d using entry
  obtain o | p := eq_or_ne (moduleLength K N) 0
  · have z (m : Matrix α β _) : Transfer.rankOn Q N m = 0 := by
      have l := moduleLength_le_of_injective (M := Submodule.pi .univ fun _ : α => N) (N := α → N) (R := K) (f := ⟨⟨fun x a => ⟨x.1 a, x.2 a trivial⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
        fun _ _ e => Subtype.ext (funext fun a => congr(($e a).1))
      rw [Transfer.rankOn, Jets.rlen, nonpos_iff_eq_zero.1 ((moduleLength_map_le (Transfer.rows Q m) _).trans (l.trans ((moduleLength_pi_le ..).trans (ENNReal.tsum_eq_zero.2 fun _ => o).le)))]; rfl
    beta_reduce; rw [z]; simp [Jets.rlen, o]
  replace p : 0 < Jets.rlen K N := ENNReal.toReal_pos p fin
  obtain ⟨R, φ, e⟩ := Transfer.exists_rank whole p
  have z : φ (op (Hat.of (ρ t).π)) = 0 := by
    have := e (of fun _ _ : Unit => op (Hat.of (ρ t).π))
    rw [Transfer.rankOn, LinearMap.le_ker_iff_map.1 fun x m => funext fun _ => by simpa [Transfer.rows_apply] using kill _ (m () trivial), mrank_unique] at this
    exact Neumann.eq_zero (this.symm.trans (by simp [Jets.rlen]))
  let θ := φ.comp (((ρ t).frame W).shift.comp Hat.of).op.toRingHom
  have up := mrank_le_up θ (of y); have lo := rankAt_le θ (m := of y) l; have hi := (abs_le.1 (abs_mrank_le (X := (of y).map Integral.up) l)).2
  beta_reduce
  rw [(div_eq_iff p.ne').1 (e _), ← sub_mul, abs_mul, show (M.map _).map φ = (of y).map θ from Matrix.ext fun i j => sub_eq_zero.1 ?_]; swap
  · exact (d i j W).elim fun u k => (map_sub φ ..).symm.trans ((congrArg (φ <| op ·) k).trans (by rw [op_mul, map_mul, z, mul_zero]))
  exact mul_le_mul (abs_le.2 ⟨by linarith only [lo, low, small, rank 0], by linarith only [up, hi, small, rank t, e0]⟩) (abs_of_pos p).le (abs_nonneg _) e0.le

end GaussianVarieties.Integral
