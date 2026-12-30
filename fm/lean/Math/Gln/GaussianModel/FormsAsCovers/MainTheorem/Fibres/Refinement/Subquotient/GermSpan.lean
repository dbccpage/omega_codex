import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.SubquotientModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.ColumnSpan

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda
open Grand.Limit (Divisors IsConvex)
open Free (act)
open NearSectionPair (Preserves)
open Model.Over (Flat AreUniformlyThick steady_mem)

variable {P F Ω : Type} [OpField F] [OpField Ω] [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {J J₀ : Site ↪ Site} {a b g o Φ z z' : Deg H} {e ε : ℝ}
  {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {N : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)}

scoped instance sheafLat (a) : IsLat Y.C (E.M.obj a) := E.plain.space a

def IsInside (a : Deg H) : Prop := ∃ c > (0 : ℝ), IsConvex (a - c • Tests.Space.polar H).1

theorem IsInside.add (h : IsInside a) (c : IsConvex g.1) : IsInside (a + g) := h.imp fun _ k => ⟨k.1, add_sub_right_comm a g _ ▸ Divisors.add_mem k.2 c⟩

theorem IsInside.eventually (h : IsInside a) (g : Deg H) : ∀ᶠ t : ℝ in 𝓝 0, IsConvex (a - t • g).1 := by
  obtain ⟨⟨c, pos, k⟩, n, p, q⟩ := And.intro h ((Tests.Space.eventually_convex g).and (Tests.Space.eventually_convex (-g))).exists
  filter_upwards [((by fun_prop : Continuous fun t : ℝ => |t| * n).tendsto 0).eventually_le_const (u := c) (by simpa)] with t l
  have rest := Divisors.add_mem k (Divisors.smul_mem (sub_nonneg.2 l) H.2)
  obtain e | e := abs_choice t
  exacts [Lat.conv (Divisors.add_mem rest (Divisors.smul_mem (abs_nonneg t) q)) (by ext; simp [e, Tests.Space.polar]; ring),
    Lat.conv (Divisors.add_mem rest (Divisors.smul_mem (abs_nonneg t) p)) (by ext; simp [e, Tests.Space.polar]; ring)]

theorem IsInside.above (h : IsInside (b - a)) : T.Above a b := ((h.eventually (T.deg (2, 0))).prod_nhds (h.eventually (T.deg (0, 2)))).mono fun v k => by
  rw [show T.deg v = (2⁻¹ : ℝ) • (v.1 • T.deg (2, 0) + v.2 • T.deg (0, 2)) by simp only [← map_smul, ← map_add]; exact congrArg _ (by ext <;> dsimp <;> ring)]
  exact Lat.conv (Divisors.smul_mem (inv_nonneg.2 zero_le_two) (Divisors.add_mem k.1 k.2)) (by ext; simp; ring)

theorem IsInside.isConvex (h : IsInside a) : IsConvex a.1 := by simpa using (h.eventually 0).self_of_nhds

variable (T) in
theorem deg_diag (n : ℕ) : T.deg (n, n) = n • T.deg 1 := by rw [← map_nsmul]; exact congrArg _ (by ext <;> simp)

variable (T) in
theorem deg_sum : T.deg (1, 0) + T.deg (0, 1) = T.deg 1 := by rw [← map_add]; exact congrArg _ (by ext <;> simp)

theorem diagonal {f : Deg H → ℝ} {r} (h : Grows (f <| T.deg ·) r) : Tendsto (fun n : ℕ => f (n • T.deg 1) / n ^ 2) atTop (𝓝 r) := by simpa only [deg_diag] using h.diag

theorem isShut_generic_of_tendsto (c : IsConvex a.1) {r} (rate : Grows (fun v => dm (T.generic N (a + T.deg v))) r)
    (near : Tendsto (fun n : ℕ => xs (T.generic N (a + T.deg (n, n))) (N _) / n ^ 2) atTop (𝓝 0)) : IsGenericallyClosed (T.generic N) (T.deg 1) a := by
  refine ⟨c, ⟨r, diagonal (f := fun g => dm (T.generic N (a + g))) rate⟩, fun V kept small => NearSectionPair.Small.le (tendsto_order.2
    ⟨fun _ l => .of_forall fun _ => l.trans_le (div_nonneg (relLength_nonneg ..) (sq_nonneg _)), fun ε pos => ?_⟩)⟩
  filter_upwards [small _ (half_pos pos), near.eventually_lt_const (half_pos pos), eventually_gt_atTop 0] with n x y _
  rw [div_lt_iff₀ (by positivity), deg_diag] at y ⊢
  exact ((ex_mono (NearSectionPair.swell_le kept) le_rfl).trans (ex_triangle ..)).trans_lt ((add_lt_add_of_le_of_lt x y).trans_eq (by ring))

variable (T L) in
structure IsFit : Prop where
  legs : IsLeg X (T.deg (1, 0)).1 ∧ IsLeg X (T.deg (0, 1)).1
  thick : AreUniformlyThick tripleUltrafilter.1 fun _ => E.M
  big : X.IsBig H
  null ⦃a : Deg H⦄ : IsConvex a.1 → Grows (fun v => dm (T.generic (L := L) ⊥ (a + T.deg v))) 0

theorem preserves_torsion {s} (m : s ∈ Y.wideSec g) : Preserves (T.generic (L := L) ⊥) g s := .generic ⟨m, fun _ _ _ => bot_le⟩

variable (T z z') in
def AreLegs : Prop := ∀ i j : ℕ, ∃ n φ, (X.val n · φ) = (T.deg (i, j) - (i • z + j • z')).1

theorem IsFit.socle (h : IsFit L T) {x : Fin (d + 1) → _} (p : IsConvex a.1) (c : IsConvex g.1) (div : Lat.Divides Y x g (d • g.1)) (v)
    (m : ∀ j, act L a (a + g) (Y.steady (x j)) v ∈ T.generic ⊥ _) : v ∈ T.generic ⊥ a :=
  (isTorsion (.refl _) L T (Φ := 0) (z := T.deg (1, 0)) (z' := T.deg (0, 1)) (e := 0) E.regular h.thick h.big
    ⟨Grand.Limit.IsConvex.zero, le_rfl, List.forall_mem_cons.2 ⟨h.legs.1, List.forall_mem_singleton.2 h.legs.2⟩, fun w m l =>
      ⟨0, fun t z => .of_nonneg (smul_nonneg z.le (by simpa using smul_nonneg l.le (T.nonneg (v := (0, 1)) ⟨le_rfl, zero_le_one⟩)))⟩⟩
    (fun i j => ⟨0, 0, by simp only [← map_nsmul, ← map_add]; ext; simp⟩) (K := subs (T.generic ⊥) fun _ _ _ m => (preserves_torsion (steady_mem (mover_mem _ m))).2 rfl)
      (fun _ _ => rfl) h.null).socle p c div v fun j => 
    (congrArg (fun f : L.mod.obj a →ₗ[Y.flat.Cᵐᵒᵖ] L.mod.obj (a + g) => f v ∈ T.generic ⊥ _) ((moved_act (.refl _) L (div.mem j) rfl).trans (congrArg _ (left_central ..)))).mpr (m j)

theorem IsFit.isRight (h : IsFit L T) (shut : IsGenericallyClosed (T.generic N) (T.deg 1) a) (kept : Scalars (T.generic N)) {ρ : Deg H → ℝ}
    (rate : ∀ ⦃g : Deg H⦄, IsConvex g.1 → Grows (fun v => dm (T.generic N (a + g + T.deg v))) (ρ g))
    (slow : ∀ ⦃g : Deg H⦄, IsConvex g.1 → ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ρ (θ • g) - ρ 0 < ε) : IsRight (T.generic N) a := fun g c g0 _ =>
  (deg_sum T ▸ shut).tendsto h.legs.1 h.legs.2 kept (fun _ => saturated_closure _) c g0 fun ε pos => by
    filter_upwards [slow c ε pos, self_mem_nhdsWithin] with θ l (o : 0 < θ)
    refine (le_square (diagonal (f := fun e => dm (T.generic N (a + θ • g + e)) - dm (T.generic N (a + 0 + e)))
      ((rate (g := θ • g) (Divisors.smul_mem o.le c)).sub (rate (g := 0) Grand.Limit.IsConvex.zero))) l).mono fun n l => ?_
    rwa [add_zero, add_right_comm, ← deg_sum] at l

section
variable {B : Prime.Ground} {A : B.Tame tripleUltrafilter} (R : Prime.Inner Y H A) (U : Set Site) (x : Fin (R.n a) → Op A.L)

variable (T N J J₀ o) in
structure HasSpanGenericRank : Prop where
  round : IsConvex a.1 ∧ IsConvex o.1
  off : .range J₀ ⊆ Uᶜ
  fresh ⦃g : Deg H⦄ ⦃s : Y.Ring⦄ : s ∈ Y.all.sec g → Preserves N g (left Y J s)
  grows ⦃b c : Deg H⦄ ⦃s : Y.Ring⦄ : IsInside (b - a) → IsConvex (c - b).1 → s ∈ Y.all.sec ↑(c - b) →
    Grows (fun v => dm ((N (b + o + T.deg v)).map (act L _ (c + o + T.deg v) (left Y J s)))) (mass ((R.swept U x b).map (Mx.lin (R.act b c fun _ => mover Y J₀ s))))

namespace HasSpanGenericRank
variable {R U x} (h : HasSpanGenericRank J J₀ o T N R U x) (inside : IsInside (b - a))
include h inside

theorem row (c : IsConvex g.1) : IsConvex (b + g).1 := Lat.conv (Divisors.add_mem (Divisors.add_mem inside.isConvex h.round.1) c) (by simp)

theorem rate (c : IsConvex g.1) : Grows (fun v => dm (N (b + o + g + T.deg v))) (mass (R.swept U x (b + g))) := by
  have := h.grows (b := b + g) (c := b + g) (add_sub_right_comm b g a ▸ inside.add c) (by rw [sub_self]; exact Grand.Limit.IsConvex.zero) (Y.all.one_mem_sub _)
  rw [add_right_comm b g, map_one, map_one, show R.act _ _ (fun _ => 1) = _ from rfl, R.map_swept x ⟨h.row inside c, h.row inside c, fun _ => Y.all.one_mem_sub _⟩] at this
  simpa only [show ∀ a, act L a a 1 = .id from fun _ => LinearMap.ext (Free.act_one L), Submodule.map_id, ← Pi.one_def, one_mul] using! this

theorem slow (c : IsConvex g.1) (pos : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, mass (R.swept U x (b + θ • g)) - mass (R.swept U x (b + 0)) < ε := by
  obtain ⟨n, lt⟩ := exists_nat_gt (d * mass (R.swept U x b) / ε)
  filter_upwards [nhdsWithin_le_nhds (inside.eventually ((n + d) • g)), self_mem_nhdsWithin] with θ k (o : 0 < θ)
  have := R.swept_le (g := θ • g) x h.off h.round.1 (Divisors.smul_mem o.le c) (smul_comm θ (n + d) g ▸ k)
  rw [div_lt_iff₀ pos] at lt
  rw [add_zero, ← mul_lt_mul_iff_right₀ n.cast_add_one_pos]; linarith

set_option maxHeartbeats 800000 in
theorem twist_le (fit : IsFit L T) (c : IsConvex g.1) {k : ℕ} (eff : X.Effective (k • T.deg 1 - g).1) : mass (R.swept U x (b + g)) ≤ mass (R.swept U x (b + 0)) := by
  obtain ⟨⟨t, unit, wide⟩, y, m, inv⟩ := And.intro (eff Y) (Y.exists_central c)
  have legs : IsConvex (k • T.deg 1).1 := nsmul_mem (S := cone H) (T.isConvex zero_le_one) k
  have mem : y * t ∈ Y.all.sec ↑(k • T.deg 1) := wide.mem legs (by simp) m
  have top : IsConvex (b + g + k • T.deg 1).1 := Divisors.add_mem (h.row inside c) legs
  obtain ⟨⟨γ, move⟩, γ', fixed⟩ := And.intro (exists_mover J₀ t) (exists_mover J₀ y.1)
  have same : mover Y J₀ (y * t) = y * mover Y J₀ t := by rw [map_mul, fixed, smul_center]
  have image := h.grows (b := b + g) (c := b + g + k • T.deg 1) (add_sub_right_comm b g a ▸ inside.add c) (by rwa [add_sub_cancel_left]) (sec_step mem _)
  rw [same] at image
  refine le_trans (le_of_forall_pos_le_add fun ε pos => sub_le_iff_le_add'.1 ?_) ((R.broad_le x (b := b + g) (c := b + k • T.deg 1) (g := b + g + k • T.deg 1) (y := y) (t := mover Y J₀ t)
    (by
      obtain ⟨A, B, p, q, l, k⟩ := wide
      exact ⟨A, B, p, q, by rwa [add_sub_add_left_eq_sub], fun s m => by simpa [move, smul_mul'] using Y.hasSwaps.copy γ (k _ (Y.hasSwaps.copy γ⁻¹ m))⟩)
    ((lies_mover J₀ t).mono h.off) (add_sub_right_comm b _ a ▸ (inside.add legs).isConvex) ⟨h.row inside c, top, fun _ => sec_step (same ▸ mover_mem J₀ mem) _⟩
      ⟨h.row inside legs, top, fun _ => by rw [add_sub_add_right_eq_sub]; exact sec_step m _⟩).trans_eq
        (tendsto_nhds_unique (h.rate inside legs) (((h.rate (g := 0) inside Grand.Limit.IsConvex.zero).shift (k, k)).congr fun v => ?_)))
  · refine le_of_tendsto (diagonal (f := fun e => dm (N (b + o + g + e)) - dm ((N (b + g + o + e)).map (act L _ (b + g + k • T.deg 1 + o + e) (left Y J (y * t)))))
      ((h.rate inside c).sub image)) ?_
    filter_upwards [deg_sum T ▸ eventually_kernels (a := b + g + o) E.regular fit.legs.1 fit.legs.2 (Divisors.add_mem (h.row inside c) h.round.2) fit.thick fit.big k pos,
      eventually_gt_atTop 0] with n l _
    rw [div_le_iff₀ (by positivity), add_right_comm b o, show b + g + k • T.deg 1 + o + n • T.deg 1 = b + g + o + n • T.deg 1 + k • T.deg 1 by abel, dim_map_eq_sub_dim_inf_ker, sub_sub_cancel]
    exact (dim_submodule_mono inf_le_right).trans (((congrArg (fun f => dm (LinearMap.ker f)) (moved_act J L mem rfl)).symm.trans (dim_ker_act_moved J L legs mem _)).trans_le
      (sub_le_iff_le_add'.2 (l _ (mover_mem J mem) ((inv.mul unit).map _))))
  exact congrArg (fun e => dm (N e) / _) (by rw [map_add, whole_apply (k, k), deg_diag]; abel)

theorem hasRank (fit : IsFit L T) (slant : Slant X Φ.1 z.1 z'.1 e) (legs : AreLegs z z' T) {K V : GradedSubmodules (moved J L)} (t : IsTorsion Φ z z' K)
    (eq : ∀ ⦃g : Deg H⦄, IsConvex g.1 → V.1 (b + o + g) = N _) : HasRank (mass (R.swept U x (b + 0))) (twists Φ z z') (b + o) V := fun u pos => by
  have whole (v : ℕ × ℕ) := slant.isConvex (u := (0, v.1, v.2)) (by simp [Prod.le_def])
  have rate {g : Deg H} (c : IsConvex g.1) : Rate (fun u => dm (V.1 (b + o + twists Φ z z' u + g))) (mass (R.swept U x (b + g))) := (h.rate inside c).congr fun v => by
    obtain ⟨n, φ, k⟩ := legs v.1 v.2
    refine congrArg (· / _) (.trans ?_ (dim_eq_of_unit_twist (b := b + o + g + T.deg (v.1, v.2)) V (k.trans (by ext; simp [twists]; ring))).symm)
    dsimp only; rw [add_assoc _ g, add_assoc _ g]
    exact congrArg dm (eq (g := g + T.deg (v.1, v.2)) (Divisors.add_mem c (T.isConvex (by simp [Prod.le_def])))).symm
  have c := slant.isConvex pos
  obtain ⟨⟨p, eff⟩, y, m, unit⟩ := And.intro (slant.siu_theorem (-u.1) (e * u.1 + 1) (by linarith)) (Y.exists_central c)
  obtain ⟨k, l⟩ := exists_nat_ge (max (u.2.1 + p) (u.2.2 + (e * u.1 + 1)))
  obtain ⟨n, φ, same⟩ := legs k k
  refine le_antisymm (h.twist_le (k := k) inside fit c (((eff.add (.of_convex (slant.isConvex (u := (0, k - _, k - _)) ⟨le_rfl, sub_nonneg.2 (le_of_max_le_left l),
    sub_nonneg.2 (le_of_max_le_right l)⟩))).add (.of_convex (Divisors.unit_mem (X.unit n φ)))).mono fun _ => le_of_eq (by rw [same, deg_diag]; simp [twists]; ring))) ?_ ▸ rate c
  have start : IsConvex (b + o).1 := h.row inside h.round.2
  refine (le_of_tendsto_of_tendsto' (rate (g := 0) Grand.Limit.IsConvex.zero) ((rate c).add (t.null start)) fun v => ?_).trans_eq (add_zero _)
  rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
  have inj := (t.injects slant pos m unit).inj (a := b + o + twists Φ z z' (0, v.1, v.2)) (Divisors.add_mem start (whole v)) rfl
  dsimp only; rw [add_zero]
  generalize b + o + twists Φ z z' _ = a, twists Φ z z' u = g at inj
  exact (ex_triangle ..).trans (add_le_add ((ex_map ((moved J L).act a (a + g) (Y.all.of g y)).hom _ ⊥).ge.trans (dim_submodule_mono (Submodule.map_le_iff_le_comap.2 fun _ m => GradedSubmodules.act_mem V m ..)))
    (dim_submodule_mono fun v m => (Submodule.Quotient.mk_eq_zero _).1 (inj ((congrArg (K.1 _).mkQ m).trans (map_zero _).symm))))

end HasSpanGenericRank
end

variable [Serves Y.C F] {φ : F →ₒ Ω} {W : Plane S φ T.reserved}

theorem isFit [NeZero d] (h : T.HasPencils) (pencils : W.HasPencils) (𝒪 : Order Y.C F) (legs : IsLeg X (T.deg (1, 0)).1 ∧ IsLeg X (T.deg (0, 1)).1)
    (tidy : E.IsTidy (CategoryTheory.CategoryStruct.id E.M)) (big : X.IsBig H) : IsFit L T := by
  refine ⟨legs, tidy.thick, big, fun a c => ?_⟩
  have ample := h.ample (a := a + T.deg 1) tidy big L (by rwa [add_sub_cancel_right])
  obtain ⟨l, ⟨B⟩⟩ : ∃ l, Nonempty (T.Sited L 𝒪 (a + T.deg 1) l) := by simpa using ample.exists_sited 𝒪 le_rfl
  have size := ample.self.tendsto_dim B.1
  have far := (pencils.spans fun _ : Unit => ample).grows_of (fun _ => size) (N := fun v => .pi .univ fun _ => T.generic ⊥ (a + T.deg 1 + T.deg v)) (r := 0)
    (by rintro v w z m _ ⟨x, k, rfl⟩ r -; rw [NearSectionPair.on_scalar]; exact (preserves_torsion (steady_mem m)).2 (by simp) (k r trivial))
    ((NearSectionPair.tendsto_generic (N := ⊥) (fun _ _ m => ⟨steady_mem m, fun _ _ _ => bot_le⟩) (pencils.doubling ample)
      (size.congr fun _ => congrArg (· / _) (dm_top_moved_eq_dim (.refl _) L _).symm)).congr fun _ => by rw [mass_pi, Fintype.sum_unique]; rfl)
  refine squeeze_zero (fun _ => div_nonneg (ex_nonneg ..) (by positivity)) (fun v => ?_) (mul_zero (d + 1 : ℝ) ▸ Tendsto.const_mul _ far)
  rw [mul_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
  dsimp only; rw [mass_pi, Fintype.sum_unique, add_right_comm]
  obtain ⟨x, div⟩ := Lat.exists_divides Y (T.isConvex zero_le_one)
  refine (ex_mono (A' := ⨅ j, (act L _ (a + T.deg (whole v) + T.deg 1) (left Y (.refl _) (x j))).ker) le_rfl fun w m => ?_).trans ((ex_iInf_le ..).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun j _ => (ex_map _ _ ⊥).ge.trans (dim_submodule_mono (Submodule.map_le_iff_le_comap.2
      ((preserves_torsion (steady_mem (mover_mem _ (div.mem j)))).2 (add_sub_cancel_left ..))))).trans_eq (by rw [Finset.card_fin, nsmul_eq_mul, Nat.cast_succ]; rfl)))
  exact sees_of_exact (z := fun j => Y.all.cen (T.deg 1) (x j)) (fun _ => Tests.Filtration.of_mem ..) (moved_exact (a := a + T.deg (whole v)) (δ := d • T.deg 1) (.refl _) L E.regular div
    (T.isConvex zero_le_one) (Divisors.add_mem c (T.isConvex (by simp [whole_apply, Prod.le_def])))) rfl
      fun j => congr($(moved_act _ L (div.mem j) rfl) w).trans ((Submodule.mem_iInf _).1 m j)

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
