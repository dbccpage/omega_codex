import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.Slopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.GermModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.UniformModulus

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open NearSectionPair (Preserves)
open Model.Over (Flat)

variable {P F : Type} [OpField F] [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {J : Site ↪ Site} {a b c g h o w Φ z z' : Deg H} {e ε : ℝ}
  {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} (N B : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)) {s t y : Y.flat.Fn} {k : ℕ}

def modulo (g : Deg H) (s : Y.flat.Fn) (c : Deg H) := (N (c - g)).map (act L _ c s) ⊔ B c

variable {N B}

theorem ex_sup_le {U V W : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)} : ex (U ⊔ V) W ≤ ex U W + ex V W := relLength_sup_le₂ ..

theorem mem_modulo {v} (m : v ∈ N b) (eq : b + g = c) : act L b c s v ∈ modulo N B g s c := by
  obtain rfl := eq_sub_of_add_eq eq; exact Submodule.mem_sup_left ⟨v, m, rfl⟩

theorem preserves_modulo (p : Preserves N g s) (q : Preserves B g s) (m : t ∈ Y.wideSec h) (c : Commute s t) : Preserves (modulo N B h t) g s :=
  ⟨p.1, fun a b e => sup_le (Submodule.map_le_iff_le_comap.2 fun v k => by
    obtain rfl := eq_add_of_sub_eq' e
    rw [Submodule.mem_comap, Submodule.mem_comap, act_swap p.1 (by rwa [sub_sub_cancel]) c]
    exact mem_modulo (p.2 (add_sub_cancel_left ..) k) (by abel)) fun _ k => Submodule.mem_sup_right (q.2 e k)⟩

theorem modulo_pow (p : Preserves B g s) (c) : ∀ n : ℕ, s ^ n ∈ Y.wideSec ↑(n • g) ∧
    ex (N _) (modulo N B (n • g) (s ^ n) (c + n • g)) ≤ ∑ i ∈ range n, ex (N _) (modulo N B g s (c + (i + 1) • g))
  | 0 => by
    rw [pow_zero, zero_nsmul]
    exact ⟨Y.wide.one le_rfl, (Rk.real_eq_zero fun v m => Set.mem_of_eq_of_mem (Free.act_one L v).symm (mem_modulo m (add_zero _))).le⟩
  | n + 1 => by
    obtain ⟨m, l⟩ := modulo_pow p c n
    have step : c + (n + 1) • g - (c + n • g) = g := by module
    rw [sum_range_succ_comm, pow_succ']
    refine ⟨succ_nsmul' g n ▸ Y.wide.mul p.1 m, (ex_triangle ..).trans (add_le_add le_rfl (le_trans ?_ l))⟩
    rw [modulo, show c + (n + 1) • g - g = c + n • g by module]
    refine (ex_sup_le ..).trans ((add_le_of_nonpos_right (Rk.real_eq_zero le_sup_right).le).trans ((ex_map ..).trans_le (ex_mono le_rfl
      (sup_le (Submodule.map_le_iff_le_comap.2 fun v k => ?_) fun _ k => Submodule.mem_sup_right (p.2 step k)))))
    rw [Submodule.mem_comap, Submodule.mem_comap, Free.act_act L (by rwa [sub_sub_cancel]) (step.symm ▸ p.1)]; exact mem_modulo k (by module)

theorem pencil_le (leg : IsLeg X g.1) (p : IsConvex a.1) (pure : ∀ s ∈ Y.all.sec g, IsUnit s → (N (a + g)).comap (act L a _ (left Y J s)) ≤ N a) {B}
    (le : ∀ s ∈ Y.all.sec g, N (a + g) ≤ Submodule.comap (act L _ (a + g + g) (left Y J s)) B) : ex ⊤ B ≤ 2 * ex ⊤ (N (a + g)) - ex ⊤ (N a) := by
  have c := leg.isConvex
  obtain ⟨n, φ, eq⟩ := leg
  have div := Products.Lat.divides_units Y (φ := ![φ, 0]) (v := g) fun p => by
    rw [← eq]; exact ⟨(max_choice (X.val n p φ) 0).elim (⟨0, ·.symm⟩) fun k => ⟨1, (map_zero _).trans k.symm⟩, Set.forall_mem_range.2 (by simp)⟩
  replace pure := pure _ (div.mem 0) ((IsUnit.of_mul_eq_one (Products.Lat.unit Y (-φ)) ((Products.Lat.unit_add Y φ _).symm.trans (by simp))).map (Subring.subtype _))
  let f (j) (a : Deg H) := act L a (a + g) (left Y J (Products.Lat.unit Y (![φ, 0] j)))
  have onto : ⊤ ≤ (f 0 (a + g)).range ⊔ (f 1 _).range := (iSup_range (b := a + g) (c := a + g + g) (fun _ => Tests.Filtration.of_mem ..)
    (moved_exact (δ := (_ : ℝ) • g) J L E.regular div c p) (by simp) (by module)).ge.trans (iSup_le fun j => (congrArg LinearMap.range (moved_act J L (div.mem j) rfl)).trans_le
      (by fin_cases j; exacts [le_sup_left, le_sup_right]))
  have wide (j) := Model.Over.steady_mem (mover_mem J (div.mem j))
  have one : ex ((f 0 (a + g)).range ⊔ B) B ≤ ex ⊤ (N (a + g)) := by
    rw [← Submodule.map_top]; exact (congrArg _ (Rk.sup_self ..)).trans_le ((ex_map ..).trans_le (ex_mono le_rfl (le _ (div.mem 0))))
  have two : ex ⊤ ((f 0 (a + g)).range ⊔ B) ≤ ex ⊤ ((f 0 a).range ⊔ N _) := by
    refine (ex_mono onto le_rfl).trans ((ex_sup_le ..).trans ((add_le_of_nonpos_left (Rk.real_eq_zero le_sup_left).le).trans ?_))
    rw [← Submodule.map_top (f 1 _), ex_map]
    exact ex_mono le_rfl (sup_le (Set.forall_mem_range.2 fun v => Submodule.mem_sup_left ⟨_, (act_swap (wide 1) (wide_step (wide 0) a)
      (Commute.map (Subring.mem_center_iff.1 (Subtype.prop _) _) (left Y J)) v).symm⟩) fun _ m => Submodule.mem_sup_right (le _ (div.mem 1) m))
  have three := (ex_mono (le_refl ⊤) pure).trans (ex_map (f 0 a) ⊤ _).ge
  rw [ex_eq' (Submodule.map _ _), Submodule.map_top] at three
  linarith [ex_triangle ⊤ ((f 0 (a + g)).range ⊔ B) B, ex_of_le (le_top (a := (f 0 a).range ⊔ N _)), ex_of_le (le_top (a := N (a + g)))]

namespace Subquotient
variable {near} (Q : Subquotient L J near) {Z ρ} {u v W : ℝ × ℝ × ℝ}

def joint (g : Deg H) (y : Y.flat.Fn) (h c : Deg H) : ℝ := ex (Q.gen c) (modulo Q.gen (modulo Q.gen Q.tors h 1) g y c)

variable (J near) in
def Crosses (g : Deg H) (y : Y.flat.Fn) (h w : Deg H) (k : ℕ) : Prop := y ∈ near g ∧ ∀ s ∈ Y.all.sec ↑(k • h), ∃ a ∈ near ↑(w + k • h - g), left Y J s - y * a ∈ near ↑(w + k • h - h)

theorem preserves (m : y ∈ near g) : Preserves Q.gen g y ∧ Preserves Q.tors g y :=
  ⟨⟨Q.wide m, fun _ _ e => Q.gen_le (e ▸ m)⟩, Q.wide m, fun _ _ e => Q.tors_le (e ▸ Q.wide m)⟩

theorem joint_pow (m : y ∈ near g) (pos : 0 ≤ h.1) (c) (n : ℕ) : Q.joint (n • g) (y ^ n) h (c + n • g) ≤ ∑ i ∈ range n, Q.joint g y h (c + (i + 1) • g) :=
  (modulo_pow (preserves_modulo (Q.preserves m).1 (Q.preserves m).2 (Q.wide (Q.one pos)) (.one_right _)) c n).2

theorem joint_nsmul (m : y ∈ near g) (pos : 0 ≤ h.1) (c) (n : ℕ) : Q.joint g y (n • h) (c + n • h) ≤ ∑ i ∈ range n, Q.joint g y h (c + (i + 1) • h) := by
  have := (modulo_pow (N := Q.gen) (preserves_modulo (Q.preserves (Q.one pos)).1 (Q.preserves (Q.one pos)).2 (Q.wide m) (.one_left _)) c n).2
  rw [one_pow] at this
  exact (congrArg _ (sup_left_comm ..)).trans_le (this.trans_eq (sum_congr rfl fun _ _ => congrArg _ (sup_left_comm ..)))

local notation "𝐭" => twists Φ z z'

variable (Φ z z') in
abbrev colength (N : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)) (b : Deg H) (u : ℝ × ℝ × ℝ) : ℝ := ex ⊤ (N (b + 𝐭 u))

namespace IsTrue
variable {Q} (real : Q.IsTrue a o T Z ρ) (slant : Slant X Φ.1 z.1 z'.1 e) (legs : AreLegs z z' T) (good : b ∈ Q.good)
include slant

theorem nonneg (p : 0 ≤ v) (flat : v.1 = 0) : 0 ≤ (𝐭 v).1 := by
  have k (f) (m : f ∈ [z.1, z'.1]) : 0 ≤ f := let ⟨_, _, e⟩ := slant.legs f m; e ▸ le_sup_right
  simpa [twists, flat] using add_nonneg (smul_nonneg p.2.1 (k z (by simp))) (smul_nonneg p.2.2 (k z' (by simp)))

include real legs good

theorem comap_le (p : 0 ≤ v) (flat : v.1 = 0) (m : N ∈ [Q.tors, Q.gen]) : ∀ s ∈ Y.all.sec (𝐭 v), IsUnit s → (N (b + 𝐭 v)).comap (act L b _ (left Y J s)) ≤ N b := fun s sec unit => by
  obtain ⟨j, l⟩ := exists_nat_ge (max v.2.1 v.2.2)
  obtain ⟨n, φ, eq⟩ := legs j j
  have := real.pure (j := j) good (Products.Lat.conv (Divisors.add_mem (Divisors.unit_mem (X.unit n φ)) (slant.isConvex (u := (0, j - _, j - _))
    ⟨le_rfl, sub_nonneg.2 (le_of_max_le_left l), sub_nonneg.2 (le_of_max_le_right l)⟩)) (by rw [eq, deg_diag]; ext; simp [twists, flat]; ring)) sec unit
  have up := Q.up good (slant.isConvex p)
  obtain rfl | rfl := List.mem_pair.1 m
  exacts [by rw [Q.tors_eq (Q.round up), Q.tors_eq (Q.round good)]; exact this _ (by simp), by rw [Q.gen_eq up, Q.gen_eq good]; exact this _ (by simp)]

theorem rises (m : N ∈ [Q.tors, Q.gen]) : Rises (colength Φ z z' N b) := fun u v p l eq => by
  obtain ⟨v, q, rfl⟩ := exists_nonneg_add_of_le l
  refine le_of_le_of_eq ?_ (congrArg (fun c => ex ⊤ (N c)) (by rw [map_add, add_assoc] : b + 𝐭 u + 𝐭 v = b + 𝐭 (u + v)))
  exact (ex_mono le_rfl (real.comap_le slant legs (Q.up good (slant.isConvex p)) q (left_eq_add.1 eq) m 1 (Y.all.one (nonneg slant q (left_eq_add.1 eq))) isUnit_one)).trans
    ((ex_map ..).ge.trans (ex_mono le_top le_rfl))

omit real legs good in
theorem leg (m : v ∈ [(0, 1, 0), (0, 0, 1)]) : 0 ≤ v ∧ v.1 = 0 ∧ IsLeg X (𝐭 v).1 := by
  obtain rfl | rfl := List.mem_pair.1 m <;> exact ⟨by simp [Prod.le_def], rfl, slant.legs _ (by simp [twists])⟩

theorem bends (m : N ∈ [Q.tors, Q.gen]) (k : v ∈ [(0, 1, 0), (0, 0, 1)]) : Bends (colength Φ z z' N b) v := fun u p => by
  obtain ⟨q, flat, leg⟩ := leg slant k
  have up := Q.up good (slant.isConvex p)
  have := pencil_le (B := N _) leg (Q.round up) (real.comap_le slant legs up q flat m) fun s k => by
    obtain rfl | rfl := List.mem_pair.1 m; exacts [(Q.preserves (Q.mem k)).2.2 (add_sub_cancel_left ..), (Q.preserves (Q.mem k)).1.2 (add_sub_cancel_left ..)]
  rw [add_assoc b, ← map_add, add_assoc b, ← map_add] at this; linarith

theorem joint_le (dir : v ∈ [(0, 1, 0), (0, 0, 1)]) (p : 0 ≤ W) (zero : W.1 = 0) (cross : Crosses J near g y (𝐭 v) (𝐭 W) k) : letI e := 𝐭 (k • v)
    Q.joint g y (𝐭 v) (b + e + e + 𝐭 W) ≤ 2 * ex ⊤ (Q.gen (b + e)) - ex ⊤ (Q.gen b) - ex ⊤ (Q.gen (b + e + e + 𝐭 W)) +
      (ex ⊤ (Q.tors (b + e + e + 𝐭 W)) - ex ⊤ (Q.tors (b + e + e))) := by
  obtain ⟨q, flat, leg⟩ := leg slant dir
  have pure := real.comap_le (N := Q.gen) slant legs good (nsmul_nonneg q k) (by simp [flat]) (by simp)
  have row := Q.up (Q.up good (slant.isConvex (nsmul_nonneg q k))) (slant.isConvex (nsmul_nonneg q k))
  have top := Q.up row (slant.isConvex p)
  have inj := real.comap_le (N := Q.tors) slant legs row p zero (by simp) 1 (Y.all.one (nonneg slant p zero)) isUnit_one
  have one := Q.one (nonneg slant p zero); have step := Q.one (nonneg slant q flat)
  rw [map_nsmul] at pure top inj ⊢; rw [map_one] at inj
  clear row
  generalize 𝐭 v = h, 𝐭 W = w at *
  set c := b + k • h + k • h
  let U := modulo Q.gen (modulo Q.gen Q.tors h 1) g y (c + w)
  have low : Q.tors _ ≤ U := le_sup_right.trans le_sup_right
  have high : U ≤ Q.gen _ := sup_le (Submodule.map_le_iff_le_comap.2 ((Q.preserves cross.1).1.2 (sub_sub_cancel ..)))
    (sup_le (Submodule.map_le_iff_le_comap.2 ((Q.preserves step).1.2 (sub_sub_cancel ..))) (by rw [Q.tors_eq (Q.round top), Q.gen_eq top]; exact real.le _))
  have key := pencil_le (B := U.comap (act L c _ 1)) (leg.nsmul k) (Q.round good) pure fun s m x o => by
    obtain ⟨a, i, j⟩ := cross.2 s m
    have part {g : Deg H} {y a} (m : y ∈ near g) (n : a ∈ near ↑(w + k • h - g)) (B) : y * a ∈ Y.wideSec ↑(c + w - (b + k • h)) ∧ act L _ (c + w) (y * a) x ∈ modulo Q.gen B g y _ := by
      rw [show w + k • h - g = c + w - g - (b + k • h) by unfold c; abel] at n
      rw [← sub_sub_cancel (c + w) g] at m
      exact ⟨Q.wide (Q.comp n m), Submodule.mem_sup_left ⟨_, Q.gen_le n o, Free.act_act L (Q.wide n) (Q.wide m) x⟩⟩
    rw [Submodule.mem_comap, Submodule.mem_comap, Free.act_act L (wide_step (Q.wide (Q.mem m)) _) (wide_step (Q.wide one) _),
      show 1 * left Y J s = y * a + 1 * (left Y J s - y * a) by simp only [one_mul, add_sub_cancel], act_add (part cross.1 i ⊥).1 (part step j ⊥).1]
    exact add_mem (part cross.1 i _).2 (Submodule.mem_sup_right (part step j _).2)
  have := (ex_mono (le_refl (U.comap (act L c _ 1))) inj).trans ((ex_map ..).ge.trans (ex_mono (Submodule.map_comap_le ..) le_rfl))
  rw [ex_of_le low, ex_of_le (((Q.preserves one).2.2 (add_sub_cancel_left ..)).trans (Submodule.comap_mono low))] at this
  refine (ex_of_le high).trans_le ?_
  linarith [ex_of_le (le_top (a := U.comap (act L c _ 1))), ex_of_le (le_top (a := Q.gen (c + w))), ex_of_le (le_top (a := Q.tors (c + w))), ex_of_le (le_top (a := Q.tors c))]

theorem joint_sum (dir : v ∈ [(0, 1, 0), (0, 0, 1)]) (p : 0 ≤ W) (zero : W.1 = 0) (cross : Crosses J near g y (𝐭 v) (𝐭 W) k) (u0 : 0 ≤ u) (n : ℕ) :
    letI Δ (j : ℕ) := colength Φ z z' Q.gen b (u + j • v + k • v) - colength Φ z z' Q.gen b (u + j • v)
    ∑ j ∈ range n, Q.joint g y (𝐭 v) (b + 𝐭 (u + j • v + k • v + k • v + W)) ≤ ∑ j ∈ range k, (Δ j - Δ (n + j)) +
      ∑ j ∈ range n, (colength Φ z z' Q.tors b (u + j • v + k • v + k • v + W) - colength Φ z z' Q.tors b (u + j • v + k • v + k • v)) := by
  have swap (f : ℕ → ℝ) : ∑ j ∈ range k, (f j - f (n + j)) = ∑ j ∈ range n, (f j - f (k + j)) := by
    rw [sum_sub_distrib, sum_sub_distrib, sub_eq_sub_iff_add_eq_add, ← sum_range_add, ← sum_range_add, add_comm]
  have q := nsmul_nonneg (leg slant dir).1
  rw [swap fun j => colength Φ z z' Q.gen b (u + j • v + k • v) - colength Φ z z' Q.gen b (u + j • v), ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have := real.joint_le slant legs (Q.up good (slant.isConvex (add_nonneg u0 (q j)))) dir p zero cross
  rw [add_assoc b, ← map_add, add_assoc b, ← map_add, add_assoc b, ← map_add] at this
  rw [add_comm k, add_nsmul, ← add_assoc u]
  linarith [real.rises (N := Q.gen) slant legs good (by simp) (add_nonneg (add_nonneg (add_nonneg u0 (q j)) (q k)) (q k)) (le_add_of_nonneg_right p) (left_eq_add.2 zero)]

end IsTrue
end Subquotient
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
