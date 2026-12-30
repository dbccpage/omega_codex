import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.NearlyRegularInterior
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.PolytopeToPolarisation

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Split

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Submodule Filter Products Products.Rough
open Grand.Limit (Divisors IsConvex)
open Transport (Same IsAmple)

variable {P K : Type} [Divisors P] [OpField K] {d k : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {U : GradedSubmodules M} {a b c e h u x z w : Deg H} {δ η : ℝ} {s t : Y.Ring}

theorem onto_iff : Onto U w a δ ↔ row (outer U w) a ≤ δ := by
  rw [Onto, row, row, bar, outer_apply, ex_of_le le_top, ex_of_le le_top, ex_eq' _ (U.1 a)]; constructor <;> intro <;> linarith

theorem into_iff : Into U w a δ ↔ dm ((inner U w).1 a) ≤ dm (U.1 a) + δ := by
  rw [Into, ← row_inner, row, row, ex_of_le le_top, ex_of_le le_top]; constructor <;> intro <;> linarith

variable (M) in
abbrev mulBy (a b : Deg H) (s : Y.Ring) : M.obj a →ₗ[Kᵐᵒᵖ] M.obj b := (M.act a b (Y.all.of (b - a) s)).hom

theorem mulBy_comp (m : s ∈ Y.all.sec ↑(b - a)) (n : t ∈ Y.all.sec ↑(c - b)) (v) : mulBy M b c t (mulBy M a b s v) = mulBy M a c (t * s) v :=
  (act_act (Tests.Filtration.of_mem (b - a) _) (add_sub_cancel ..) _ v).trans (by rw [← Tests.Filtration.of_mul n m (sub_add_sub_cancel c b a)])

variable (M) in
def IsFirm : Prop := ∀ a, ∀ ε > 0, ∃ e : Deg H, IsConvex e.1 ∧ ∀ s ∈ Y.all.sec e, IsUnit s → dm (mulBy M a (a + e) s).ker ≤ ε

def IsLinear (u : Deg H) : Prop := IsConvex u.1 ∧ IsConvex (-u).1

theorem IsLinear.smul (l : IsLinear u) (r : ℝ) : IsLinear (r • u) := (le_total 0 r).elim (fun p => ⟨convex_smul l.1 p, convex_of (convex_smul l.2 p)⟩)
  fun p => ⟨convex_of (convex_smul l.2 (neg_nonneg.2 p)), convex_of (convex_smul l.1 (neg_nonneg.2 p))⟩

namespace IsFirm

variable (f : IsFirm M)
include f

theorem ignores {φ : Deg H → ℝ} (mono : ∀ u (z : Subring.center (Y.all.Alg H)), (∀ a b, a + u = b → dm (M.act a b z).hom.ker = 0) → ∀ a, φ a ≤ φ (a + u))
    (l : IsLinear u) (a) : φ (a + u) = φ a := by
  have le {u : Deg H} (l : IsLinear u) : ∀ a, φ a ≤ φ (a + u) := by
    obtain ⟨z, m, unit⟩ := Y.exists_central l.1
    refine mono u (Y.all.cen u z) fun a _ q => (ex_nonneg ..).antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_)
    subst q
    obtain ⟨e, c, small⟩ := f a ε p
    obtain ⟨t, n, inv⟩ := Y.exists_central (convex_add (g := e - u) c l.2)
    refine (dim_submodule_mono fun v (k : M.act a (a + u) (Y.all.of u z) v = 0) => ?_).trans (small (t * z) (by simpa using Y.all.mul n m) (inv.mul unit))
    rw [LinearMap.mem_ker, ← mulBy_comp (b := a + u) (by simpa using m) (by simpa using n), show mulBy M a (a + u) z v = 0 by rwa [mulBy, add_sub_cancel_left], map_zero]
  exact (le l a).antisymm' (by simpa using le (u := -u) ⟨l.2, convex_of l.1⟩ (a + u))

theorem dim_add_of_isLinear (Z : GradedSubmodules M) (l : IsLinear u) (a) : dm (Z.1 (a + u)) = dm (Z.1 a) := f.ignores (φ := fun a => dm (Z.1 a)) (fun u z k a => by
  linarith [dim_map_eq_sub_dim_inf_ker (M.act a (a + u) z).hom (Z.1 a), k a _ rfl, dim_submodule_mono (inf_le_right : Z.1 a ⊓ (M.act a (a + u) z).hom.ker ≤ _),
    dim_submodule_mono (Submodule.map_le_iff_le_comap.2 (Z.2 a (a + u) z))]) l a

theorem row_unit (Z : GradedSubmodules M) (l : IsLinear u) (a) : row Z (a + u) = row Z a := by
  rw [row, row, ex_of_le le_top, ex_of_le le_top, f.dim_add_of_isLinear Z l]; exact congrArg (· - _) (f.dim_add_of_isLinear ⊤ l a)

theorem onto_unit (l : IsLinear u) : Onto U w (a + u) δ ↔ Onto U w a δ := by rw [onto_iff, onto_iff, f.row_unit _ l]

theorem into_unit (l : IsLinear u) : Into U w (a + u) δ ↔ Into U w a δ := by rw [into_iff, into_iff, f.dim_add_of_isLinear _ l, f.dim_add_of_isLinear _ l]

theorem koszulLength_add_of_isLinear (s : Fin k → Subring.center (Y.all.Alg H)) (l : IsLinear u) (a) : submoduleKoszulLength s e (whole U) (a + u) = submoduleKoszulLength s e (whole U) a := by
  have eq (Z : GradedSubmodules M) : dm (chains (k := k) e Z 0 (a + u)) = dm (chains (k := k) e Z 0 a) := by
    simp only [dim_chains]; exact sum_congr rfl fun T _ => by rw [add_right_comm, f.dim_add_of_isLinear Z l]
  rw [koszulLength_whole, koszulLength_whole, eq, eq]
  refine congrArg (_ - 2 * ·) (f.ignores (φ := fun a => dm ((Whole.diff M s e a).range ⊔ chains e U 0 a)) (fun u z null a => ?_) l a)
  let g := LinearMap.piMap fun T : Finset (Fin k) => (M.act (a + #T • e) (a + u + #T • e) z).hom
  have ker : dm (((Whole.diff M s e a).range ⊔ chains e U 0 a) ⊓ g.ker) ≤ 0 :=
    (dim_submodule_mono (U' := .pi .univ fun T : Finset (Fin k) => (M.act (a + #T • e) (a + u + #T • e) z).hom.ker) (inf_le_right.trans fun v (m : g v = 0) T _ => congrFun m T)).trans_eq <| by
      rw [dm, ← pi_univ_bot, ex_pi]; exact sum_eq_zero fun _ _ => null _ _ (add_right_comm ..)
  refine le_trans (by linarith [dim_map_eq_sub_dim_inf_ker g ((Whole.diff M s e a).range ⊔ chains e U 0 a)]) (dim_submodule_mono (U := ((Whole.diff M s e a).range ⊔ chains e U 0 a).map g) ?_)
  rw [Submodule.map_sup, chains_zero, chains_zero]
  refine sup_le_sup ?_ (Submodule.map_le_iff_le_comap.2 fun _ m T o => U.2 _ _ _ (m T o))
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  refine ⟨g v, funext fun T => show _ = (M.act _ _ z).hom (Whole.diff M s e a v T) from ?_⟩
  rw [Whole.diff_apply, Whole.diff_apply, map_sum]
  exact sum_congr rfl fun i _ => .trans (congrArg _ ((Shifted.central M u z).comm (add_right_comm ..) (add_right_comm ..) ..).symm) (map_zsmul ..).symm

end IsFirm

theorem into_of_broad (pos : 0 ≤ w) (m : t ∈ Y.all.sec e) (broad : Y.IsBroad ↑(e - w) t) (reg : ∀ h, IsAmple (Y.all.rich H) h → IsFlat (⊤ : GradedSubmodules M) h (a + e) 0)
    (gen : U.1 (a + w) ≤ ⨆ (c) (_ : IsConvex (a + e - c).1) (s ∈ Y.all.sec ↑(a + w - c)), (U.1 c).map (mulBy M c (a + w) s))
    (ker : dm (mulBy M a (a + e) t).ker ≤ δ) (jump : dm (U.1 (a + e)) ≤ dm (U.1 a) + η) : Into U w a (δ + η) := by
  obtain ⟨n, cv, n0⟩ := ((Tests.Space.eventually_convex (e - w)).and (eventually_gt_atTop 0)).exists
  obtain ⟨h, am, cv⟩ : ∃ h, IsAmple (Y.all.rich H) h ∧ IsConvex (h + (e - w)).1 :=
    ⟨n • (Y.all.axes H).h, ⟨n, mod_cast n0, by rw [Nat.cast_smul_eq_nsmul, sub_self]; exact zero_mem _⟩, cv⟩
  choose x mem eq using fun i => Tests.Filtration.exists_of (show _ ∈ Y.all.deg H h from am.axes.mem i)
  have p (i) : x i ∈ Y.all.sec ↑(a + e + h - (a + e)) := by rw [add_sub_cancel_left]; exact mem i
  have q (i) : x i * t ∈ Y.all.sec ↑(a + e + h - (a + w)) := by rw [show a + e + h - (a + w) = h + (e - w) by abel]; exact broad.mem cv le_rfl (mem i)
  let A := LinearMap.pi fun i => mulBy M (a + e) (a + e + h) (x i)
  let B := LinearMap.pi fun i => mulBy M (a + w) (a + e + h) (x i * t)
  have comm {c s} (k : s ∈ Y.all.sec ↑(a + w - c)) (l : t * s ∈ Y.all.sec ↑(a + e - c)) (v) : A (mulBy M c _ (t * s) v) = B (mulBy M c _ s v) :=
    funext fun i => (mulBy_comp l (p i) v).trans (mul_assoc (x i) t s ▸ (mulBy_comp k (q i) v).symm)
  have le : U.1 (a + w) ≤ ((U.1 (a + e)).map A).comap B := gen.trans <| iSup₂_le fun c k => iSup₂_le fun s l => Submodule.map_le_iff_le_comap.2 fun v o =>
    ⟨_, U.2 _ _ _ o, comm l (FormsAsCovers.Summit.Transport.Seeds.broad_mul broad k (congrArg Subtype.val (show a + w - c + (e - w) = a + e - c by abel)).le l) v⟩
  have null : dm A.ker ≤ 0 := ((socle_le (z := am.axes.cen) (e := h) am.axes.mem (⊤ : GradedSubmodules M) (a + e)).trans (reg h am am.axes rfl)).trans' (dim_submodule_mono fun v k => ⟨trivial, (mem_iInf _).2 fun i => by
    have : mulBy M (a + e) (a + e + h) (x i) v = 0 := congrFun k i
    rwa [mulBy, add_sub_cancel_left, eq] at this⟩)
  have top := dim_submodule_mono (show ((inner U w).1 a).map (mulBy M a (a + e) t) ≤ U.1 (a + e) ⊔ A.ker from Submodule.map_le_iff_le_comap.2 fun v k => by
    rw [inner_apply] at k
    rw [← Submodule.comap_map_eq, Submodule.mem_comap, Submodule.mem_comap, ← mul_one t, comm (Y.all.one (by simpa using! pos)) (by simpa using m)]; exact le k)
  rw [dim_map_eq_sub_dim_inf_ker] at top
  rw [into_iff]
  linarith [ex_eq A.ker (U.1 (a + e)), sup_comm A.ker _ ▸ ex_eq' A.ker (U.1 (a + e)), ex_nonneg (A.ker ⊓ U.1 (a + e)) ⊥,
    dim_submodule_mono (inf_le_right : (inner U w).1 a ⊓ (mulBy M a (a + e) t).ker ≤ _)]

theorem Splits.mono (s : Splits U z w x δ) (l : δ ≤ η) : Splits U z w x η := ⟨s.1, s.2, by grw [s.3, l], by grw [s.4, l]⟩

theorem eventually_loss_inner_le (N : ℕ) {μ : ℝ} (pos : 0 < μ) : ∀ᶠ T : ℕ in atTop, ∀ {P K : Type} [Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H}
    {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] (U : GradedSubmodules M) (Γ : Finset (Deg H)) {y z w : Deg H} {m : ℝ}, #Γ ≤ N → 0 ≤ z → y ≤ z → T • (z - y) ≤ w → 0 ≤ m →
    (∀ a ∈ Γ, ∀ n ≤ T, row U (a + n • y) ≤ m ∧ Onto U (4 • w) (a + n • y) (μ * m) ∧ Into U (4 • w) (a + n • y) (μ * m)) →
      ∃ t ≤ T, ∃ l, 8 * l ≤ T ∧ ∀ a ∈ Γ, HasSmallDefect U (l • z) w (a + t • y) (3 * (μ * m)) ∧ ∀ b ∈ Set.Icc (a + t • y) (a + t • y + z + w), Onto U (4 • w) b (3 * (μ * m)) →
        loss (inner U (3 • l • z + 2 • w)) (a + t • y) b ≤ 4 * (3 * (μ * m)) := by
  filter_upwards [eventually_splits N pos] with T h P K _ _ d X Y H M _ U Γ y z w m few z0 yz big m0 good
  obtain ⟨t, l, l0, p, q, s⟩ := h U Γ few z0 yz big m0 good
  refine ⟨t, by omega, l, by omega, fun a k => ?_⟩
  replace s := (s a k).mono (η := 3 * (μ * m)) (by linarith)
  obtain ⟨-, o, i⟩ := good a k t (by omega)
  have le : μ * m ≤ 3 * (μ * m) := by linarith [mul_nonneg pos.le m0]
  have hi : a + t • y + z ≤ a + t • z + l • z := add_le_add (by gcongr) (by simpa using nsmul_le_nsmul_left z0 (Nat.succ_le_of_lt l0))
  have lo : a + t • z - l • z - w ≤ a + t • y := (sub_le_sub_right (sub_le_self _ s.pos) w).trans <|
    sub_le_comm.2 (by rw [add_sub_add_left_eq_sub, ← nsmul_sub]; exact (nsmul_le_nsmul_left (sub_nonneg.2 yz) (by omega)).trans big)
  replace o : Onto U (4 • w) (a + t • y) (3 * (μ * m)) := le_trans o (by gcongr _ + ?_)
  refine ⟨⟨o, le_trans i (by gcongr _ + ?_), _, s, lo, (le_add_of_nonneg_right z0).trans hi⟩, fun b n => ?_⟩
  have top := n.2.trans (add_le_add hi le_rfl)
  exact s.loss_le ⟨lo, n.1.trans top⟩ ⟨lo.trans n.1, top⟩ n.1 o

theorem abs_le_of_quotients {ι : Type} [Fintype ι] {c J N : ι → ℝ} {p q x b e : ℝ} (e0 : 0 ≤ e) (split : ∀ k, -e ≤ J k + N k) (rows : ∀ k, J k ≤ b ∧ N k ≤ b)
    (plus : ∑ k, c k * J k + x ≤ p + e) (minus : ∑ k, c k * J k - x ≤ q + e) (lifts : p ≤ b ∧ q ≤ b) : |x| ≤ (1 + ∑ k, |c k|) * (b + e) := by
  have := (abs_le.1 ((abs_sum_le_sum_abs (fun k => c k * J k) univ).trans (sum_le_sum fun k _ => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left
    (show |J k| ≤ b + e from abs_le.2 ⟨by linarith [split k, (rows k).2], by linarith [(rows k).1]⟩) (abs_nonneg _))))).1
  rw [← sum_mul] at this
  rw [abs_le]; constructor <;> linarith [lifts.1, lifts.2]

end FormsAsCovers.Summit.Prime.Split
