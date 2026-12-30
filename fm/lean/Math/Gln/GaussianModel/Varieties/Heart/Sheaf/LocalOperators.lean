import Gln.GaussianModel.Varieties.Heart.Sheaf.CohomologyBounds

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Real RamanujanBound GaussianCohomology Jets GaussianFoundations.Laurent Submodule Marked MulOpposite
open Fintype (card)
open scoped TensorProduct
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R α : Type} [OpField R] [Algebra Qbar R] [Fintype α] {n m l l' k : ℕ} [NeZero n] {s : Scale S.width} {θ θ' : ℝ}
  {a a' c : ℤ} {A : FiniteComplexes X R} {L : Layers X} {j : S.ι → ℕ}

theorem deg_add {g h : X.G} (p : g ∈ e.cone) (q : h ∈ e.cone) : X.deg (g + h) ≤ X.deg g * X.deg h := by
  obtain ⟨g, rfl⟩ := e.mem_cone.1 p
  obtain ⟨h, rfl⟩ := e.mem_cone.1 q
  have key (g : S.ι → ℕ) : ∏ i, e.linear i ^ g i ≤ X.deg (e.unit g) := by
    rw [show e.unit g = ∑ i, g i • (e.system i).deg from e.degree.symm.injective (funext (by simp [Embedded.unit, Embedded.system, Pi.single_apply]))]
    induction (Finset.univ : Finset S.ι) using Finset.cons_induction with
    | empty => exact one_le.2 X.one_mem
    | cons i s _ ih => rw [Finset.prod_cons, Finset.sum_cons]; exact mul_le.2 fun _ x _ y => X.mul_mem (e.linear_pow_le i _ x) (ih y) rfl
  rw [← e.unit_plus]
  exact (e.deg_le_prod _).trans (le_of_eq_of_le (by simp only [Int.toNat_natCast, Pi.add_apply, pow_add, Finset.prod_mul_distrib]) (mul_le_mul' (key g) (key h)))

omit [Algebra Qbar R] in
theorem _root_.GaussianCohomology.IsInduced.projective_any {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [Module.Projective R V] {φ : R →+* R} {j : V →ₛₗ[φ] W}
    (h : IsInduced j) : Module.Projective R W := by
  obtain ⟨s, w⟩ := Module.Projective.out (R := R) (P := V)
  refine .of_split (h.lift ((Finsupp.mapRange.linearMap φ.toSemilinearMap).comp s)) (Finsupp.linearCombination R j) (h.hom_ext fun v => ?_)
  conv_rhs => rw [← w v]
  rw [LinearMap.comp_apply, h.lift_apply]
  simp [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum]

theorem View.Yields.finite {w : View X R n} {c} {f : A ⟶ sheaf R α c} {U} (h : w.Yields a f U) : Module.Finite R U := by
  obtain ⟨_, -, _, ⟨M, N, d, _, _, _, -, -, rfl⟩, rfl⟩ := h
  have := N.regular.1; have := N.lifts.induced.projective_any
  rw [← LinearMap.ker_comp_of_ker_eq_bot _ (ker_subtype (N.x.ker ..))]
  have : Module.Finite R ((w.K.value _ w.z.e).obj M) := have := M.regular.1; have := M.lifts.induced.projective_any; inferInstanceAs (Module.Finite R (M.x.ker ..))
  rw [← top_inf_eq (LinearMap.ker _)]
  infer_instance

theorem exists_raise {x c'} (h : x ∈ X.deg ((c' - c) • (polar X n).deg)) : ∃ u : sheaf R α (c • (polar X n).deg) ⟶ sheaf R α (c' • (polar X n).deg),
    ∀ {w : View X R n} {a A f U}, w.Yields a (E := A) f U → Fit n w.b a (Free R α (c' • (polar X n).deg)) → w.Yields a (f ≫ u) (U.map (w.probe.times x)) := by
  classical
  have k : Maps (formed X R) (c • (polar X n).deg) (c' • (polar X n).deg) (.diagonal fun _ : α => 1 ⊗ₜ x) := fun _ _ => by
    rw [Matrix.diagonal_apply, ← sub_smul]; split; exacts [forms_tmul 1 h, zero_mem _]
  exact ⟨matrix _ k, fun {w _ _ _ _} y f => by convert y.push f k; exact LinearMap.ext fun v => (w.probe.mat_diagonal (fun _ => 1 ⊗ₜ x) v).symm⟩

theorem Model.val_shift {V : Type} [AddCommGroup V] [Module R V] {b b'} {f : A ⟶ sheaf R α (c • (polar X n).deg)} (M : Model (polar X n) m f b b' l) {x : Probe _ R V} {g g' d}
    (w : g' = g + d) : M.val x g' = M.val (x.shift d) g := by rw [w, val, add_right_comm]; rfl

theorem View.Yields.unique {w : View X R n} {c} {f : A ⟶ sheaf R α c} {U V} (h : w.Yields a f U) (k : w.Yields a f V) : U = V := by
  obtain ⟨_, u, t⟩ := IsTri.cone f
  have le {U V} (h : w.Yields a f U) (k : w.Yields a f V) : U ≤ V := have := h.finite; have := k.finite
    le_of_exc_nonpos₂ (by rw [← h.exc k ((w.rank a).isExact t), t.zero, FormsAsCovers.Hall.Angles.RankFn.zero])
  exact (le h k).antisymm (le k h)

namespace Setup
variable (Z : Setup X R n m s) (G : Rig R s θ l) (G' : Rig R s θ' l') (z : Place X R n) {g : X.G}
include Z

theorem plain_eq (h : g - (m + (2 * S.width + 5) : ℤ) • (polar X n).deg ∈ e.cone) :
    (z.kernel G.K).plain.deg g = (rows _ (forms X R (G.K.tw 2 • (polar X n).deg + g))).map ((Probe.self X R).mat (z.d G.K 1)) := by
  have i := (z.kernel G.K).iso_one
  have eq := z.deg_eq G.K (.one X) (a := 0) (b := g) (c := 0) (g := g) G.le (good_free' Z.regularSaturatedFrom₂.1 (by convert h using 1; module)) (by simp)
  have tri w := (Probe.self X R).tri_move (Layers.one X).moves (z.d G.K 1) w () nofun
  refine le_antisymm (fun v m => ?_) (map_le_iff_le_comap.2 fun v m => ?_)
  · obtain ⟨u, m, w⟩ := eq.le (i.mem m)
    exact ⟨(u · ()), fun p t => by simpa using m p t () t, (tri u).symm.trans congr(($w · ()))⟩
  obtain ⟨u, m, w⟩ := i.onto _ (eq.ge ⟨fun p _ => v p, fun p t _ _ => by simpa using m p t, rfl⟩)
  rwa [show u = _ from congr(($w · ())).trans (tri _)] at m

theorem generated (h : g - (m + (2 * S.width + 5) : ℤ) • (polar X n).deg ∈ e.cone) : (z.kernel G.K).plain.Generated g := fun b c P gen => by
  rw [Z.plain_eq G z (by simpa using add_mem c h), map_le_iff_le_comap, rows, ← iSup_map_single]
  refine iSup_le fun i => map_le_iff_le_comap.2 fun f k => baseChange_induction k (fun x f k => ?_) fun _ _ => add_mem
  refine Submodule.mul_induction_on (r := f) (deg_add (g := G.K.tw 2 • (polar X n).deg + g) ?_ c (by simpa using k)) (fun u p v q => ?_) fun _ _ => by rw [TensorProduct.tmul_add]; exact add_mem
  · convert add_mem h (polar_mem (X := X) (n := n) (a := G.K.tw 2 + (m + (2 * S.width + 5))) (by have := G.le 2; omega)) using 1; module
  refine mem_comap.2 (mem_comap.2 (Set.mem_of_eq_of_mem ?_ (gen v q _ ((Z.plain_eq G z h).ge (mem_map_of_mem (le_comap_single_pi _ (i := i) (forms_tmul x p)))))))
  exact funext fun _ => by simp [Probe.self_mat, (z.kernel G.K).plain_act, ← mul_form_comm (x ⊗ₜ u)]

end Setup

abbrev Rig.marked (G : Rig R s θ l) (z : Place X R n) (a : ℤ) := (z.kernel G.K).marked (S.units n) (a • (polar X n).deg)

def Rig.Small (G : Rig R s θ l) (B : ℕ) : Prop := card (G.K.cx.V 1) ≤ B ∧ G.K.tw 1 ≤ B

theorem Rig.small (G : Rig R s θ l) : ∀ᶠ B in .atTop, G.Small B := (Filter.eventually_ge_atTop _).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)

def Setup.PreservesBoundedCuts (Z : Setup X R n m s) (σ : Spread R L k j) (c : ℤ) (d B : ℕ) (s' : Finset S.Spot) (η ε : ℝ) : Prop :=
  ∀ {θ θ' l l'} (G : Rig R s θ l) (G' : Rig R s θ' l') (z : Place X R n) {a a' : ℤ} {α : Type} [Fintype α] {A} {f : A ⟶ sheaf R α (c • (polar X n).deg)} {g U V V'},
    G.Small B → G'.Small B → 2 * S.width + 6 ≤ a ∧ a ≤ s.v ∧ 2 * S.width + 6 ≤ a' ∧ a' ≤ s.v → card α ≤ B → Z.σ.mass A ≤ B * vol S n → Z.σ.below (3 * π) A →
    Local (G.marked z (a + c)) (G'.marked z (a' + c)) s' (η * z.vol n) g →
    (G.view z L k).Yields a f U → (G'.view z L k).Yields a' f V → (G'.view z L (k + d)).Yields a' f V' →
      exc ((rows L.N (rows α (G.marked z (a + c)).top) ⊓ U.comap (σ.all α _)).map (σ.all α _ ∘ₗ (g.compLeft α).compLeft _)) V ≤
        card L.N * (ε * z.vol n) + (rdim R V' - rdim R V)

theorem Bridge.preservesBoundedCuts_bound {Φ : Fields e} {t} {ρ : R →ₐ[Qbar] R} {K K' : Kernel X ρ} {σ : Spread R L k j} {g₀ d g ok η} (β : Bridge Φ t K K' g₀ d g ok η σ l)
    {b b'} {f : A ⟶ sheaf R α (c • (polar X n).deg)} (M : Model (polar X n) m f b b' l) {P : Budget R Φ t} {B η' o x} (reg : x ∈ nonZeroDivisors X.A)
    (mem : x ∈ X.deg (o + c • (polar X n).deg - (g₀ + k • e.step))) (lift : Lifting P l o η β.Γ (K.probe L) β.p) (thin : Thin P l B M.low.cochains M.high.cochains 0 M.ψ)
    (small : rdim R ↥(β.Γ.deg (o + ((l + 1) * P.M) • (Φ.γ + 2) • e.step + c • (polar X n).deg) ⊓ β.p.ker) ≤ η') {U V V' : Submodule R _} (g' : _ →ₗ[R] _)
    (hU : U.map ((K.probe L).times x) = M.lowVal (K.probe L) o) (hV : V.map ((K'.probe L).times x) = M.val ((K'.probe L).shift d) o)
    (hV' : V'.map ((K'.probe L).times x) = M.val ((K'.probe L).shift d) (o + ((l + 1) * P.M) • (Φ.γ + 2) • e.step)) :
    exc ((rows L.N (rows α (K.plain.deg g₀)) ⊓ U.comap (σ.all α _)).map (σ.all α _ ∘ₗ (g'.compLeft α).compLeft _)) V ≤
      (3 * P.D) ^ l * B * η + card α * η' + (rdim R V' - rdim R V) + card L.N * (card α * rdim R ((K.plain.deg g₀).map (g' - g))) := by
  have inj {x} (h : x ∈ nonZeroDivisors X.A) : Function.Injective ((K'.probe L).act (op (1 ⊗ₜ x))) := fun _ _ w =>
    funext₂ fun p i => mul_form_inj h (by simpa using congrFun₂ w p i)
  have main := M.sectionModel_rdim_bound β.left β.right (inj (pow_mem Φ.regular _)) lift thin small
  have i : Function.Injective ((K'.probe L).times (α := α) x) := (inj reg).comp_left
  rw [← hU, ← hV, ← hV', realDim_map_eq₂ fun _ _ => (map_eq_zero_iff _ i).1, realDim_map_eq₂ fun _ _ => (map_eq_zero_iff _ i).1] at main
  grw [excess_map_eq_excess_comap, excess_triangle₅ (rows L.N (rows α (K.plain.deg g₀)) ⊓ U.comap (σ.all α _) ⊓ rows L.N (rows α (g' - g).ker))]
  refine (add_comm ..).trans_le (add_le_add ?_ ?_)
  · rw [← excess_map_eq_excess_comap, ← excess_map_of_injective₂ i]
    refine (excess_mono₄ ?_ le_rfl).trans main
    rintro _ ⟨_, ⟨v, ⟨⟨top, u⟩, z⟩, rfl⟩, rfl⟩
    choose w m p q using fun a => β.graph (v · a) fun i t => top i t a t
    refine ⟨β.Γ.times x w, ⟨fun a _ => β.Γ.mem (forms_tmul 1 mem) (m a), _, u, funext fun a => ((β.left.comm ..).trans (congrArg _ (p a))).symm⟩,
      funext fun a => (β.right.comm ..).trans (congrArg _ ((q a).trans (congrArg _ (funext fun i => (sub_eq_zero.1 (z i trivial a trivial)).symm))))⟩
  rw [exc, inf_left_idem]
  exact (excess_mono₄ inf_le_left le_rfl).trans (by rw [excess_pi₂, excess_pi₂, exc_ker_eq_rdim_map])

set_option maxHeartbeats 800000 in
variable (X R) in
theorem eventually_exists_spread_robust : ∀ᶠ m : ℕ in .atTop, ∀ (s) (c : ℤ), m ≤ c → ∀ B N : ℕ, ∀ ε > 0, ∀ {P : ℕ × ℕ → Prop}, (∀ᶠ x in slight, P x) → ∃ s', ∃ η > 0, ∀ᶠ n : ℕ in .atTop,
    ∃ (L : Layers X) (k : ℕ) (j : S.ι → ℕ) (d top : ℕ), P (n, top) ∧ (∀ i, k + N * d + L.ht i ≤ top) ∧ (∀ i, j i ≤ if S.moving i then top else 0) ∧ Nonempty L.N ∧
      ∀ i < N, ∃ σ : Spread R L (k + i * d) j, ∀ [NeZero n] (Z : Setup X R n m s), Z.PreservesBoundedCuts σ c d B s' η ε := by
  obtain ⟨Φ⟩ : Nonempty (Fields e) := inferInstance
  filter_upwards [eventually_bridge R Φ] with m bridge s c le B N ε ε0 P slight
  obtain ⟨b', hb, c', hc, H, H0, model⟩ := exists_model X R m s (c + 1)
  obtain ⟨l, hl⟩ : ∃ l, S.width + 3 = l := ⟨_, rfl⟩
  rw [hl] at model
  obtain ⟨C, C0, dim⟩ := e.exists_finrank_le fun _ => m + S.width + 1
  obtain ⟨ζ, ζ0, slight⟩ := eventually_slight.1 (slight.and slight_le)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (l + 1) * (1 + l * Φ.γ) * (Φ.γ + 2) := ⟨_, rfl⟩
  obtain ⟨ζ', ζ1, hζ⟩ := exists_pos_mul_lt ζ0 ((N + 3) * κ)
  obtain ⟨ε', ε1, hε⟩ := exists_pos_mul_lt ε0 ((3 * (C + 1)) ^ l * (H * B + 1) + B + B)
  obtain ⟨s', η, η0, bridge⟩ := bridge (B + s.v + c'.toNat + m + S.width + 2) l ζ' ζ1 ε' ε1
  refine ⟨s', η, η0, ?_⟩
  filter_upwards [bridge, slight] with n ⟨t, L, k, j, σ, ne, short, hk, ht, hj, few, bridge⟩ slight
  obtain ⟨M, hM⟩ : ∃ M, M = reach t + l * (Φ.γ * reach t) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (l + 1) * M * (Φ.γ + 2) := ⟨_, rfl⟩
  obtain ⟨slight, room : _ ≤ n⟩ := slight ((N + 3) * d) (by grw [show d = κ * reach t by subst_vars; ring, ← hζ.le]; push_cast; grw [short]; exact le_of_eq (by ring))
  have d₁ : M * (Φ.γ + 2) ≤ d := by rw [hd, mul_assoc]; exact Nat.le_mul_of_pos_left _ l.succ_pos
  have d₂ : M ≤ d := (Nat.le_mul_of_pos_right _ (by omega)).trans d₁
  have d₃ : k + (l + 1) * (Φ.γ * reach t) ≤ d := by grw [hd, hk, ← show reach t ≤ M by omega]; nlinarith
  have := add_one_mul l (Φ.γ * reach t)
  rw [add_mul] at room
  refine ⟨L, k, j, d, _, slight, fun i => by linarith [ht i, d.zero_le], fun i => (hj i).trans (by split; exacts [by rw [add_mul]; omega, le_rfl]), ne, fun i lt => ?_⟩
  have mem : Φ.F ^ (i * ((l + 1) * M)) ∈ X.deg ((i * d) • e.step) := by convert SetLike.pow_mem_graded _ Φ.F_mem using 2; rw [hd]; module
  replace lt : i * d + d ≤ N * d := by nlinarith
  generalize i * d = i at *
  refine ⟨σ.mul mem (pow_mem Φ.regular _), fun Z _ _ _ _ G G' z a a' α _ A f g U V V' ⟨_, _⟩ ⟨card', _⟩ _ cardα mass low loc hU hV hV' => ?_⟩
  have n0 := NeZero.pos n; have v1 := one_le_vol (S := S) n0; have := G.le 1; have := G'.le 1
  have unit : unitDeg X n = (polar X n).deg := rfl
  have cone {g} (a k : ℤ) (w : g = a • unitDeg X n + k • e.step) (l : 0 < a ∧ -n ≤ k ∧ k ≤ n) : g ∈ e.cone :=
    e.mem_cone.2 ((mid_of (m := 0) (B := a.toNat + 1) a k w (by omega)).imp fun _ => And.right)
  obtain ⟨g', η', η1, diff, err, ⟨β⟩⟩ := bridge (z.kernel G.K) (z.kernel G'.K) ((a + c) • (polar X n).deg) ((a' - a) • (polar X n).deg) g (card z.μ) (by positivity)
    (mid_of (G.K.tw 1 + a + c) 0 (by rw [unit]; dsimp only; module) (by omega)) (mid_of (G'.K.tw 1 + a' + c) 0 (by rw [unit]; dsimp only; module) (by omega))
    (mod_cast (Fintype.card_prod ..).trans_le (Nat.mul_le_mul_right _ (card'.trans (by omega))))
    (Z.generated G z (cone (a + c - (m + (2 * S.width + 5))) (-reach t) (by rw [unit]; module) (by omega))) (by rw [← add_smul, show a + c + (a' - a) = a' + c by ring]; exact loc)
  replace β := β.mul mem (pow_mem Φ.regular _)
  obtain ⟨v, hv⟩ := e.mem_cone.1 (polar_mem (X := X) (n := n) (a := c' - c) (by omega))
  have deg := hv ▸ mon_mem e 0 v
  obtain ⟨u, up⟩ := exists_raise (R := R) (α := α) deg
  obtain ⟨E, hom⟩ := model Z (f ≫ u) low
  have tw q := (E.tw q).1
  let Q : Budget R Φ t := ⟨fun q => -E.low.tw q • (polar X n).deg + reach t • e.step, M, (C + 1) * vol S n, by nlinarith, fun q => by
    rw [show -E.low.tw q • _ + _ + _ = (m + S.width : ℤ) • unitDeg X n + (M * (Φ.γ + 2) : ℤ) • e.step by simp only [tw, unit]; module, degree_eq, forms, realDim_baseChange₂]
    refine (dim (S.units n) _ (S.units_pos n0) fun i => ?_).trans (by simp; nlinarith)
    unfold Blocks.units; split <;> norm_cast <;> nlinarith⟩
  have near (k') (h : k' ≤ k + i + d) (p) : k' + L.ht p ≤ n := by have := ht p; omega
  refine (β.preservesBoundedCuts_bound (P := Q) (B := H * B + 1) (o := a • (polar X n).deg + (k + i) • e.step) (V' := V') E (mon_regular 0 v) (by convert deg using 2; module)
    (β.lifting Q _ (by dsimp [Q]; omega) (mid_of (1 + m + S.width) (k + i + 2 * (M * (Φ.γ + 2) : ℕ) - reach t) (by simp only [Q, Budget.z, tw, unit]; module) (by omega))
      (cone 1 (k + i - reach t) (by simp only [Q, tw, unit]; module) (by omega)))
    ⟨le_add_of_nonneg_left (by positivity), by simpa only [zero_add] using! E.maps, E.comm, fun _ _ => ⟨_, le_rfl, hM.ge, by dsimp only [Q]; module⟩, fun q lt k le => ?_,
      ⟨Empty⟩, 0, 0, by simp; positivity, E.ends.elim, funext E.ends.elim⟩
    (β.small _ fun p _ => mid_of (c' - c) (k + i + d + p) (by simp only [Q, hd, unit]; module) (by omega)) g
    ((up hU Z.twist_bound).unique (E.yields Z G z (near _ (by omega))).2) (((up hV Z.twist_bound).unique (E.yields Z G' z (near _ (by omega))).1).trans (E.val_shift (by module)))
    (((up hV' Z.twist_bound).unique (E.yields Z G' z (near _ le_rfl)).1).trans (E.val_shift (by simp only [Q, hd]; module)))).trans ?_
  · simp only [Q, add_zero, add_assoc, ← add_smul]
    grw [hom q lt _ (by nlinarith), mass]
    nlinarith [mul_nonneg (mul_nonneg H0 B.cast_nonneg) (mul_nonneg C0.le (zero_le_one.trans v1))]
  have : 0 ≤ card z.μ * vol S n := by positivity
  dsimp only [Q, Stage.vol]
  grw [diff, cardα, few, ← hε.le, ← mul_assoc, mul_pow _ (vol S n)]
  linear_combination ((3 * (C + 1)) ^ l * (H * B + 1) + B) * err

end GaussianVarieties.Heart
