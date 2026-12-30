import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.NearlyRegular
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Polarisation.Volumes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GeneratingScalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.PolytopeToPolarisation

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Submodule Products Products.Rough Filter Topology
open Grand.Limit (Divisors IsConvex)
open Function (Exact Injective)

section
variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K]
  {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {a b c e : G} {k : ℕ} {z : Fin k → Subring.center B} (deg : ∀ j, (z j).1 ∈ 𝒜 e) (h : Exact (Whole.diff M z e a) (Whole.diff M z e a))
include deg h

theorem exists_boundary {v : Finset (Fin k) → Whole M} (m : ∀ T, v T ∈ Whole.rows M (a + #T • e)) (cycle : Koszul.d z v = 0) :
    ∃ w : Finset (Fin k) → Whole M, (∀ T, w T ∈ Whole.rows M (a + #T • e)) ∧ Koszul.d z w = v := by
  choose u eq using m
  obtain rfl := funext eq
  rw [Whole.d_of deg] at cycle
  obtain ⟨w, rfl⟩ := (h u).1 (funext fun T => by simpa using congrArg (Whole.row M (a + #T • e)) (congrFun cycle T))
  exact ⟨_, fun T => ⟨w T, rfl⟩, Whole.d_of deg ..⟩

omit deg h in
theorem d_singleton (w : Finset (Fin k) → Whole M) (j) : Koszul.d z w {j} = z j • w ∅ := by simp [Koszul.d_apply, Koszul.sign, filter_singleton]

theorem sees_of_exact : Sees M ⟨z, e, deg⟩ a := by
  rintro _ v rfl zero
  obtain ⟨w, -, eq⟩ := exists_boundary deg h (v := Pi.single ∅ (Whole.of M a v))
    (fun T => by obtain rfl | n := eq_or_ne T ∅; exacts [by rw [Pi.single_eq_same, card_empty, zero_nsmul, add_zero]; exact ⟨v, rfl⟩, by rw [Pi.single_eq_of_ne n]; exact zero_mem _])
    (funext fun T => sum_eq_zero fun j _ => smul_eq_zero_of_right _ <| by
      rw [Pi.single_apply]; split_ifs; exacts [by rw [Subring.smul_def, Whole.smul_of (deg j) rfl, zero j, map_zero], smul_zero _])
  simpa [Koszul.d_apply] using congrArg (Whole.row M a) (congrFun eq ∅).symm

theorem exists_glue (v : Fin k → M.obj (a + e)) (eq : ∀ i j, M.act _ (a + e + e) (z i) (v j) = M.act _ _ (z j) (v i)) : ∃ w, ∀ j, M.act a _ (z j) w = v j := by
  let c (T : Finset (Fin k)) : Whole M := if #T = 1 then Whole.of M _ (∑ j ∈ T, v j) else 0
  have mem (T) : c T ∈ Whole.rows M (a + #T • e) := by dsimp only [c]; split_ifs with n; exacts [by rw [n, one_nsmul]; exact ⟨_, rfl⟩, zero_mem _]
  have pair {i j} (l : i < j) : Koszul.d z c {i, j} = 0 := by
    simp [Koszul.d_apply, l.ne, l.ne', erase_insert_of_ne l.ne, c, Koszul.sign, filter_insert, filter_singleton, l, l.not_gt, Subring.smul_def, Whole.smul_of (deg _) rfl, eq i j]
  obtain ⟨w, m, k⟩ := exists_boundary deg h mem <| funext fun T => by
    by_cases two : #T = 2
    · obtain ⟨i, j, n, rfl⟩ := card_eq_two.1 two
      exact n.lt_or_gt.elim pair (pair_comm i j ▸ pair ·)
    exact sum_eq_zero fun i m => by simp only [c, if_neg (show #(T.erase i) ≠ 1 by have := card_erase_add_one m; omega), smul_zero]
  obtain ⟨x, n⟩ : w ∅ ∈ Whole.rows M a := by simpa only [card_empty, zero_nsmul, add_zero] using m ∅
  refine ⟨x, fun j => ?_⟩
  replace k := congrFun k {j}
  rw [d_singleton, ← n, Subring.smul_def, Whole.smul_of (deg j) rfl] at k
  simpa [c] using congrArg (Whole.row M (a + e)) k

theorem iSup_range (p : a + (k - 1) • e = b) (q : a + k • e = c) : ⨆ j, (M.act b c (z j)).hom.range = ⊤ := by
  obtain rfl : a + #(univ : Finset (Fin k)) • e = c := by simpa
  refine top_unique fun v _ => ?_
  obtain ⟨w, eq⟩ := (h (Pi.single univ v)).1 (funext fun T => (Whole.diff_apply ..).trans (sum_eq_zero fun i _ => by
    rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem' (mem_univ i) (notMem_erase i T)).symm]; simp))
  rw [← (congrFun eq univ).trans (Pi.single_eq_same ..), Whole.diff_apply]
  refine sum_mem_iSup fun j => zsmul_mem ?_ _
  obtain rfl : a + #(univ.erase j) • e = b := by simpa
  exact ⟨_, rfl⟩

end

variable {P K ι : Type} [Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}
  {a f g Φ z z' : Deg H} {e : ℝ}

variable (H) in
def cone : AddSubmonoid (Deg H) := ⟨⟨{a | IsConvex a.1}, Divisors.add_mem⟩, Grand.Limit.IsConvex.zero⟩

variable (z z') in
structure IsFree (N : GradedSubmodules M) : Prop where
  exact {k : ℕ} {x : Fin k → Subring.center Y.Ring} {a f δ : Deg H} : Lat.Divides Y x f δ → IsConvex f.1 → IsConvex a.1 →
    Exact (Whole.diff M (Y.all.cen f <| x ·) f a) (Whole.diff M (Y.all.cen f <| x ·) f a)
  legs ⦃a : Deg H⦄ (k : ℕ) ⦃s : Y.Ring⦄ : letI g := k • (z + z')
    IsConvex a.1 → s ∈ Y.all.sec g → IsUnit s → ∀ v, M.act a (a + g) (Y.all.of g s) v ∈ N.1 _ → v ∈ N.1 a
  socle ⦃a g : Deg H⦄ ⦃x : Fin (d + 1) → Subring.center Y.Ring⦄ : IsConvex a.1 → IsConvex g.1 → Lat.Divides Y x g (d • g.1) →
    ∀ v, (∀ j, M.act a (a + g) (Y.all.of g (x j)) v ∈ N.1 _) → v ∈ N.1 a

variable (X) in
structure Slant (Φ z z' : P → ℝ) (e : ℝ) : Prop where
  round : IsConvex Φ
  nonneg : 0 ≤ e
  legs : ∀ f ∈ [z, z'], ∃ n φ, (X.val n · φ) ⊔ 0 = f
  scaled (w m : ℝ) : 0 < m + e * w → ∃ p : ℝ, ∀ t > (0 : ℝ), X.Effective (t • (w • Φ + p • z + m • z'))

theorem Slant.siu_theorem {Φ z z'} (h : Slant X Φ z z' e) (w m : ℝ) (l : 0 < m + e * w) : ∃ p : ℝ, X.Effective (w • Φ + p • z + m • z') :=
  (h.scaled w m l).imp fun _ k => by simpa only [one_smul] using k 1 one_pos

variable (Φ z z') in
def twists : ℝ × ℝ × ℝ →+ Deg H := .mk' (fun u => u.1 • Φ + u.2.1 • z + u.2.2 • z') fun _ _ => by dsimp; module

variable {u : ℝ × ℝ × ℝ} {N : GradedSubmodules M} (h : Slant X Φ.1 z.1 z'.1 e)

include h in
theorem Slant.isConvex (p : 0 ≤ u) : IsConvex (twists Φ z z' u).1 :=
  have k (f m) : IsConvex f := let ⟨n, φ, eq⟩ := h.legs f m; eq ▸ Divisors.sup_mem (Divisors.unit_mem (X.unit n φ)) Grand.Limit.IsConvex.zero
  Divisors.add_mem (Divisors.add_mem (Divisors.smul_mem p.1 h.round) (Divisors.smul_mem p.2.1 (k z (by simp)))) (Divisors.smul_mem p.2.2 (k z' (by simp)))

namespace IsFree
open Tests.Filtration Lat
variable (F : IsFree z z' N)
include F

theorem sees {x : Fin (d + 1) → _} (p : IsConvex a.1) (c : IsConvex g.1) (h : Divides Y x g (d • g.1)) : Sees (GradedSubmodules.quot N) ⟨(Y.all.cen g <| x ·), g, fun _ => of_mem ..⟩ a := by
  rintro _ ⟨v⟩ rfl k
  exact (Quotient.mk_eq_zero _).2 (F.socle p c h v fun j => (Quotient.mk_eq_zero _).1 (k j))

theorem exists_image {t b} (wide : Y.IsBroad f.1 t) (q : IsConvex (b : Deg H).1) (r : a + f = b) (v : M.obj a) : ∃ w : M.obj b, ∀ ⦃g : Deg H⦄ ⦃s⦄, IsConvex (f + g).1 →
    IsConvex (b + g).1 → s ∈ Y.all.sec g → M.act b (b + g) (Y.all.of g s) w = M.act a _ (Y.all.of (f + g) (s * t)) v := by
  obtain ⟨e, c, k⟩ : ∃ g : Deg H, IsConvex g.1 ∧ IsConvex (f + g).1 :=
    let ⟨n, c⟩ := (Tests.Space.eventually_convex f).exists; ⟨n • Tests.Space.polar H, nsmul_mem H.2 n, add_comm _ f ▸ c⟩
  obtain ⟨x, div⟩ := exists_divides Y c
  have mem {g : Deg H} {s} (c : IsConvex (f + g).1) (m : s ∈ Y.all.sec g) : s * t ∈ Y.all.sec ↑(f + g) := wide.mem c (add_comm ..).le m
  have same {g : Deg H} {s} (c : IsConvex (f + g).1) (m : s ∈ Y.all.sec g) (j) : M.act _ (b + g + e) (Y.all.of e (x j)) (M.act a (b + g) (Y.all.of (f + g) (s * t)) v) =
      M.act _ _ (Y.all.of g s) (M.act a (b + e) (Y.all.of (f + e) (x j * t)) v) := by
    rw [act_act (of_mem ..) (by rw [← r, add_assoc]), act_act (of_mem ..) (by rw [← r, add_assoc]), ← of_mul (div.mem j) (mem c m) rfl,
      ← of_mul m (mem k (div.mem j)) (by abel : _ = e + (f + g)), ← mul_assoc s, Subring.mem_center_iff.1 (x j).2, mul_assoc]
  refine (exists_glue (fun _ => of_mem ..) (F.exact (δ := d • e) div c q) _ fun i j => same k (div.mem j) i).imp fun w eq g s p o m =>
    sub_eq_zero.1 (sees_of_exact (fun _ => of_mem ..) (F.exact (δ := d • e) div c o) rfl fun j => (map_sub ..).trans (sub_eq_zero.2 (.trans ?_ (same p m j).symm)))
  rw [← eq]; exact (act_comm (Y.all.cen e (x j)) (of_mem ..) (of_mem ..) rfl rfl w).symm

include h

theorem injects {s} (pos : 0 ≤ u) (m : s ∈ Y.all.sec (twists Φ z z' u)) (unit : IsUnit s) : Injects (GradedSubmodules.quot N) (cone H) (twists Φ z z' u) (Y.all.of (twists Φ z z' u) s) := by
  have c := h.isConvex pos
  obtain ⟨⟨p, eff⟩, x, div⟩ := And.intro (h.siu_theorem (-u.1) (e * u.1 + 1) (by linarith)) (exists_divides Y c)
  obtain ⟨w, eff⟩ : ∃ w : ℕ, X.Effective (w • (z + z') - twists Φ z z' u).1 := (exists_nat_ge (max (u.2.1 + p) (u.2.2 + (e * u.1 + 1)))).imp fun w l =>
    (eff.add (.of_convex (h.isConvex (u := (0, w - _, w - _)) ⟨le_rfl, sub_nonneg.2 (le_of_max_le_left l), sub_nonneg.2 (le_of_max_le_right l)⟩))).mono
      fun _ => le_of_eq (by simp [twists]; ring)
  have k : IsConvex (w • (z + z')).1 := by simpa [twists, Nat.cast_smul_eq_nsmul] using h.isConvex (u := (0, w, w)) (by simp [Prod.le_def])
  have legs := fun a s => F.legs (a := a) w (s := s)
  generalize w • (z + z') = f, twists Φ z z' u = g at *
  obtain ⟨t, inv, wide⟩ := eff Y
  have mem (j) : x j * t ∈ Y.all.sec f := wide.mem k (by simp) (div.mem j)
  have prod : t * s ∈ Y.all.sec f := Transport.Seeds.broad_mul wide k (by simp) m
  refine ⟨c, of_mem .., fun a _ p eq => eq ▸ (injective_iff_map_eq_zero _).2 ?_⟩
  rintro ⟨v⟩ zero
  refine (Quotient.mk_eq_zero _).2 (legs a _ p prod (inv.mul unit) v (F.socle (a := a + f) (Divisors.add_mem p k) c div _ fun j => ?_))
  rw [act_act (of_mem ..) rfl, ← of_mul (div.mem j) prod rfl, ← mul_assoc, of_mul (mem j) m (add_comm ..), ← act_act (of_mem ..) rfl]
  exact GradedSubmodules.act_mem N ((Quotient.mk_eq_zero _).1 zero) ..

theorem pencil {n φ} (pos : 0 ≤ u) (eq : (X.val n · φ) ⊔ 0 = (twists Φ z z' u).1) :
    ∃ x : Pencil (GradedSubmodules.quot N) (cone H) (twists Φ z z' u), ∃ s ∈ Y.all.sec (twists Φ z z' u), IsUnit s ∧ Y.all.of (twists Φ z z' u) s = x.z 0 := by
  have div := divides_units Y (φ := ![φ, 0]) (v := twists Φ z z' u) fun p => by
    rw [← eq]; exact ⟨(max_choice (X.val n p φ) 0).elim (⟨0, ·.symm⟩) fun k => ⟨1, (map_zero _).trans k.symm⟩, Set.forall_mem_range.2 (by simp)⟩
  have unit := (IsUnit.of_mul_eq_one (Lat.unit Y (-φ)) ((unit_add Y φ _).symm.trans (by simp))).map (Subring.subtype _)
  refine ⟨⟨fun j => Y.all.cen (twists Φ z z' u) (Lat.unit Y (![φ, 0] j)), fun _ => of_mem .., F.injects h pos (div.mem 0) unit, ?_⟩, _, div.mem 0, unit, rfl⟩
  rintro a _ _ p rfl rfl ⟨x⟩
  obtain ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := mem_sup.1 (((iSup_range (b := a + twists Φ z z' u) (c := a + twists Φ z z' u + twists Φ z z' u) (fun _ => of_mem ..)
    (F.exact (δ := (_ : ℝ) • twists Φ z z' u) div (h.isConvex pos) p) (by simp) (by module)).ge.trans (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩))) (mem_top (x := x)))
  exact ⟨mkQ _ v, mkQ _ w, rfl⟩

theorem broad (eff : X.Effective (twists Φ z z' u).1) : Nonempty (Broad (GradedSubmodules.quot N) (cone H) (twists Φ z z' u)) := by
  obtain ⟨g, ⟨c, den⟩, k, num⟩ : ∃ g : Deg H, letI good (g : Deg H) := IsConvex g.1 ∧ ∀ s ∈ Y.all.sec g, IsUnit s → Injects (GradedSubmodules.quot N) (cone H) g (Y.all.of g s)
      good g ∧ good (twists Φ z z' u + g) := by
    have p := neg_le_iff_add_nonneg'.1 (neg_le_abs u)
    refine ⟨_, ⟨h.isConvex (abs_nonneg u), fun _ => F.injects h (abs_nonneg u)⟩, ?_⟩
    rw [← map_add]; exact ⟨h.isConvex p, fun _ => F.injects h p⟩
  generalize twists Φ z z' u = f at *
  obtain ⟨⟨t, unit, wide⟩, y, m, u⟩ := And.intro (eff Y) (Y.exists_central c)
  have mem {h : Deg H} {s} (c : IsConvex (f + h).1) (m : s ∈ Y.all.sec h) : s * t ∈ Y.all.sec ↑(f + h) := wide.mem c (add_comm ..).le m
  refine ⟨g, Y.all.cen g y, _, den _ m u, num _ (mem k m) (u.mul unit), ?_, fun h c s n => ?_⟩
  · rintro a b _ - q r rfl ⟨v⟩
    obtain ⟨w, eq⟩ := F.exists_image wide q r v
    exact ⟨mkQ _ w, congrArg (mkQ _) (eq k (Divisors.add_mem q c) m)⟩
  obtain ⟨s, o, rfl⟩ := exists_of n
  refine ⟨_, of_mem _ (s * t), (of_mul o (mem k m) rfl).symm.trans (.trans ?_ (of_mul m (mem c o) (by abel : _ = h + (f + g))))⟩
  rw [← mul_assoc, Subring.mem_center_iff.1 y.2, mul_assoc]

theorem isBase {σ : Scales ι} (far : Tendsto (fun i => σ.m i / σ.p i) σ.l (𝓝 0))
    (rate : ∀ a : Deg H, IsConvex a.1 → ∃ r, Rate (fun u => dm (⊤ : Submodule Kᵐᵒᵖ ((GradedSubmodules.quot N).obj (a + twists Φ z z' u)))) r) :
    IsBase e (GradedSubmodules.quot N) (cone H) (twists Φ z z') σ := by
  refine ⟨⟨fun u p => let ⟨y, m, k⟩ := Y.exists_central (h.isConvex p); ⟨Y.all.cen _ y, F.injects h p m k⟩, fun j u m => ?_, rate⟩, h.nonneg, fun u U lim Y0 pos => ?_⟩
  · obtain ⟨n, φ, eq⟩ := h.legs (twists Φ z z' u) (by revert u; simp [twists, -Prod.forall])
    exact Exists.nonempty <| F.pencil h (φ := j • φ) (nsmul_nonneg (by clear eq; revert u; simp [Prod.le_def, -Prod.forall]) j) (funext fun p => by rw [map_nsmul (twists Φ z z')]; simp [← eq, mul_max_of_nonneg])
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt pos (1 + e)
  obtain ⟨p, eff⟩ := h.siu_theorem (U.1 - δ) (U.2.2 - δ) (by dsimp [degree] at lt; linarith)
  have one := (tendsto_nat_floor_div_atTop (R := ℝ)).comp σ.top.1
  replace lim := lim.sub (show σ.Lim (fun i => (⌊σ.m i⌋₊ : ℝ) • (U.1 - δ, p, U.2.2 - δ)) (1 * (U.1 - δ), 1 * 0 * p, 1 * (U.2.2 - δ)) from
    ⟨(one.mul_const _).congr fun _ => div_mul_eq_mul_div .., ((one.mul far).mul_const _).congr fun i => by have := (σ.pos i).1; dsimp; field_simp,
      (one.mul_const _).congr fun _ => div_mul_eq_mul_div ..⟩)
  filter_upwards [lim.wall.eventually_const_lt (u := 0) (by simpa), lim.fast_pos (by simpa), lim.slow.eventually_const_lt (u := 0) (by simpa)] with i x y w
  rw [div_pos_iff_of_pos_right (σ.pos i).1] at x w
  exact F.broad h (((eff.natCast ⌊σ.m i⌋₊).add (.of_convex (h.isConvex ⟨x.le, y.le, w.le⟩))).mono (fun _ => le_of_eq (by simp [twists]; ring)))

end IsFree
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
