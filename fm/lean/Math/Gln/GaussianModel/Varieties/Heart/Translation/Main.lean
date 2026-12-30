import Gln.GaussianModel.Varieties.Heart.Translation.BoundedFormulas
import Gln.GaussianModel.Varieties.Heart.Statement
import Gln.GaussianModel.Varieties.Transfer.Symmetry

noncomputable section
namespace GaussianVarieties.Heart
open RamanujanBound RamanujanBound.Variety GaussianCohomology Jets Submodule GaussianFoundations.Laurent Marked Filter Topology
open Fintype (card)
open scoped TensorProduct
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R : Type} [OpField R] [Algebra Qbar R] {m n B : ℕ}

def slight : Filter (ℕ × ℕ) := atTop.comap Prod.fst ⊓ (𝓝 (0 : ℝ)).comap fun p : ℕ × ℕ => (p.2 / p.1 : ℝ)

theorem eventually_slight {P : ℕ × ℕ → Prop} : (∀ᶠ p in slight, P p) ↔ ∃ ζ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d ≤ ζ * n → P (n, d) := by
  simp only [slight, ((atTop_basis' 1).comap _ |>.inf (Metric.nhds_basis_closedBall.comap _)).eventually_iff, (atTop_basis' 1).eventually_iff]
  have le {n d : ℕ} {ζ} (h : 1 ≤ n) : (d / n : ℝ) ∈ Metric.closedBall 0 ζ ↔ d ≤ ζ * n := by simpa [abs_div] using div_le_iff₀ (Nat.cast_pos.2 h)
  exact ⟨fun ⟨i, p, h⟩ => ⟨i.2, p.2, i.1, p.1, fun n l d k => h ⟨l, (le (p.1.trans l)).2 k⟩⟩, fun ⟨ζ, p, N, q, h⟩ => ⟨(N, ζ), ⟨q, p⟩, fun x k => h k.1 _ ((le (q.trans k.1)).1 k.2)⟩⟩

theorem slight_le : ∀ᶠ p in slight, p.2 ≤ p.1 := eventually_slight.2 ⟨1, one_pos, by simp⟩

variable (S) in
abbrev vol (n : ℕ) := S.vol (S.units n)

theorem one_le_vol (h : 0 < n) : 1 ≤ vol S n := Finset.one_le_prod₀ fun i _ => one_le_pow₀ (by unfold Blocks.units; split; exacts [mod_cast h, le_rfl])

variable (X) in
def unitDeg (n : ℕ) : X.G := e.unit (S.units n)

theorem degree_eq (a k : ℤ) : a • unitDeg X n + k • e.step = e.degree fun i => if S.moving i then a * n + k else a :=
  e.degree.symm.injective (funext fun i => by by_cases m : S.moving i <;> simp [unitDeg, Embedded.step, Embedded.unit, Blocks.units, m])

variable (X) in
def ringIso : S.Ring ≃ₐ[Qbar] X.A := (Ideal.quotientEquivAlgOfEq Qbar (Ideal.ext fun _ => e.reduce_eq_zero.symm)).trans (Ideal.quotientKerAlgEquivOfSurjective e.surjective)

theorem rdim_sol_eq_rdim_forms_inf {J : Type} (m : J → S.Mark) (u g) : rdim R (Problem.sol (.range fun j => (m j, (1 : Unit → R))) u g) =
    rdim R ↥(forms X R (e.degree g) ⊓ ⨅ j, widen R (((m j).ideal u).map e.reduce)) := by
  let i := (ringIso X).toLinearEquiv.baseChange Qbar R
  have mem (P : Submodule Qbar (S.Poly Qbar)) (f) : i f ∈ (P.map e.reduce.toLinearMap).baseChange R ↔ f ∈ (P.map S.reduce.toLinearMap).baseChange R := by
    have this (φ) : slice φ (i f) = ringIso X (slice φ f) := f.inductionOn (by simp [slice, i]) (by simp +contextual)
    simp only [mem_baseChange, this]
    exact forall_congr' fun _ => exists_congr fun p => and_congr_right' ((ringIso X).injective.eq_iff (a := S.reduce p))
  have ideal {A : Type} [CommRing A] [Algebra Qbar A] (φ : S.Poly Qbar →ₐ[Qbar] A) (h : Function.Surjective φ) (I : Ideal _) :
      (I.map φ).restrictScalars Qbar = (I.restrictScalars Qbar).map φ.toLinearMap := Submodule.ext fun _ => Ideal.mem_map_iff_of_surjective φ h
  refine .trans (congrArg (fun A : Submodule R _ => rdim R A) (Submodule.ext fun v => ?_)) (realModuleDim_congr (((LinearEquiv.funUnique Unit R _).trans i).ofSubmodule' _))
  simp [Problem.sol, forms, e.deg_eq, widen, ideal _ e.surjective, ideal S.reduce Ideal.Quotient.mk_surjective, mem, Unique.forall_iff, ← Algebra.TensorProduct.one_def]

variable (X R) in
theorem eventually_steady : ∀ᶠ m : ℕ in atTop, ∀ (s) (a : ℤ), m ≤ a → ∀ ε > 0, ∀ᶠ x in slight, ∀ j : S.ι → ℕ, (∀ i, j i ≤ if S.moving i then x.2 else 0) →
    Steady X R (S.units x.1) s j (a • unitDeg X x.1) x.2 (ε * vol S x.1) := by
  obtain ⟨c, sat⟩ := exists_saturated X
  filter_upwards [(tendsto_sub_atTop_nat 2).eventually (Jets.eventually_le c), eventually_ge_atTop 2] with m room two s a le ε ε0
  lift a to ℕ using by omega
  let M (p : S.Spot) (t : S.ι → ℝ) : S.Mark := fun i => [({f | MvPolynomial.eval (p.1 i).1 f = 0}, (p.2 i).1 + t i)]
  have same {n} (n0 : 0 < n) (p : S.Spot) (t : S.ι → ℝ) (j) (l : j ≤ S.units n) (w : ∀ i, ⌈((p.2 i).1 + t i) * (S.units n i : ℕ)⌉₊ = orders (S.units n) p i + j i)
      (h : j = 0 ∨ ∀ i, 0 < orders (S.units n) p i) (k : ℕ) : vanishing X R (S.units n) p j ((a : ℤ) • unitDeg X n + k • e.step) =
        forms X R ((a : ℤ) • unitDeg X n + k • e.step) ⊓ widen R (((M p t).ideal (S.units n)).map e.reduce) := by
    have both := mark_mem_Icc (X := X) (p.1 · |>.1) (fun i => (p.2 i).1 + t i) (S.units n)
    simp only [w] at both
    trans forms X R ((a : ℤ) • unitDeg X n + k • e.step) ⊓ widen R (ball X (p.1 · |>.1) (orders (S.units n) p + j))
    · by_cases z : ∀ i, 0 < orders (S.units n) p i; simp [vanishing, z]
      obtain ⟨i, z'⟩ := not_forall.1 z
      rw [show ball .. = ⊤ from top_unique (le_iSup_of_le i (by simp [h.resolve_right z, Nat.eq_zero_of_not_pos z']))]
      simp [vanishing, z, widen]
    refine Submodule.ext fun f => and_congr_right fun hf => ?_
    simp only [SetLike.mem_coe, forms, mem_baseChange] at hf ⊢
    have low : orders (S.units n) p ≤ S.units n := fun i => Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) (mod_cast (p.2 i).2))
    refine forall_congr' fun φ => ⟨(both.1 ·), fun h => sat _ _ (a • S.units n + k • fun i => if S.moving i then 1 else 0) (le_add_right ?_) _
      (by simpa only [e.unit_plus, e.unit_times, natCast_zsmul] using! hf φ) (both.2 h)⟩
    grw [room _ (S.units_pos n0), low, l, ← two_nsmul, ← add_smul]; exact nsmul_le_nsmul_left zero_le (by omega)
  have dims (p) : ∀ᶠ x in slight, ∀ j : S.ι → ℕ, (∀ i, j i ≤ if S.moving i then x.2 else 0) → ∀ k ≤ x.2,
      rdim R (vanishing X R (S.units x.1) p 0 ((a : ℤ) • unitDeg X x.1 + k • e.step)) ≤ rdim R (vanishing X R (S.units x.1) p j ((a : ℤ) • unitDeg X x.1)) + ε * vol S x.1 := by
    let J := {q // q ∈ p ∧ ∀ i, (0 : ℝ) < (q.2 i).1}
    have : Subsingleton J := ⟨fun x y => Subtype.ext (Option.mem_unique x.2.1 y.2.1)⟩
    have := Fintype.ofFinite J
    obtain ⟨η, η0, near⟩ := Problem.exists_near (R := R) (α := Unit) (a := fun _ => a) (fun q : J => M q 0) (fun _ _ => Nat.cast_pos.2 (by omega)) (half_pos ε0)
    refine eventually_slight.2 ⟨min η 1, by positivity, ?_⟩
    filter_upwards [near, eventually_gt_atTop 0] with n near n0 d hd j hj k hk
    have dη : d ≤ η * n := by grw [hd, min_le_left]
    have dn : d ≤ n := by rify; grw [hd, min_le_right, one_mul]
    have pos (q i) : 0 < orders (S.units n) q i ↔ (0 : ℝ) < (q.2 i).1 := Nat.ceil_pos.trans (mul_pos_iff_of_pos_right (Nat.cast_pos.2 (S.units_pos n0 i)))
    have key (j : S.ι → ℕ) (hj : ∀ i, j i ≤ if S.moving i then d else 0) (k) (hk : k ≤ d) := near (fun q => M q (j · / n)) (fun i => if S.moving i then a * n + k else a) 1
      (fun q i => .cons ⟨rfl, by simp [q.2.2 i, add_pos_of_pos_of_nonneg, div_nonneg], by
        have := hj i; split_ifs at this ⊢; exacts [by simp [abs_div]; grw [this, dη]; simp [n0.ne'], by simp_all]⟩ .nil)
      fun i => by by_cases m : S.moving i <;> simp [m]; grw [hk, dη]
    have eq (j : S.ι → ℕ) (hj : ∀ i, j i ≤ if S.moving i then d else 0) (k : ℕ) : rdim R (Problem.sol (.range fun q : J => (M q (j · / n), (1 : Unit → R))) (S.units n)
        fun i => if S.moving i then a * n + k else a) = rdim R (vanishing X R (S.units n) p j ((a : ℤ) • unitDeg X n + k • e.step)) := by
      rw [rdim_sol_eq_rdim_forms_inf (X := X), ← degree_eq, natCast_zsmul e.step]
      refine congrArg (fun A : Submodule R _ => rdim R A) ?_
      obtain _ | ⟨q, rfl, h⟩ := isEmpty_or_nonempty J
      · rw [iInf_of_empty]; exact congrArg _ (iInf₂_eq_top.2 fun q m => iInf_neg fun h => IsEmpty.false (α := J) ⟨q, m, (pos q · |>.1 (h _))⟩).symm
      rw [ciInf_subsingleton ⟨q, rfl, h⟩]
      refine (same n0 q _ j (fun i => (hj i).trans (by unfold Blocks.units; split <;> omega)) (fun i => ?_) (.inr (pos q · |>.2 (h _))) k).symm
      rw [orders, ← Nat.ceil_add_natCast (mul_nonneg (h i).le (Nat.cast_nonneg _)), add_mul]
      have := hj i; by_cases m : S.moving i <;> simp [Blocks.units, m, n0.ne'] at this ⊢; simp [this]
    have x := abs_le.1 (eq j hj 0 ▸ key j hj 0 (by simp)); have y := abs_le.1 (eq 0 (by simp) k ▸ key 0 (by simp) k hk)
    rw [zero_smul, add_zero] at x
    linarith
  filter_upwards [s.insertNone.eventually_all.2 fun p _ => dims p, (tendsto_comap.mono_left inf_le_left : Tendsto Prod.fst slight atTop).eventually_gt_atTop 0] with x h n0 j hj
  exact ⟨fun p k => .symm (by simpa only [M, Pi.zero_apply, add_zero] using! same n0 p 0 0 bot_le (by simp [orders]) (.inl rfl) k), (h · · j hj)⟩

variable (m n B) in
def Mid (g : X.G) : Prop := ∃ v ∈ Set.Icc (m • S.units n) (B • S.units n), e.unit v = g

theorem mid_of {g : X.G} (a k : ℤ) (w : g = a • unitDeg X n + k • e.step) (l : m < a ∧ a < B ∧ -n ≤ k ∧ k ≤ n) : Mid m n B g := by
  obtain ⟨_, _, _, _⟩ := l
  have := n.cast_nonneg (α := ℤ); have := m.cast_nonneg (α := ℤ)
  have : (0 : ℤ) ≤ m * n := by positivity
  have p : m * n ≤ a * n + k := by nlinarith
  have q : a * n + k ≤ B * n := by nlinarith
  refine ⟨fun i => (if S.moving i then a * n + k else a).toNat, ⟨fun i => ?_, fun i => ?_⟩, ((w.trans (degree_eq ..)).trans (congrArg _ (funext fun i => ?_))).symm⟩ <;>
    by_cases k : S.moving i <;> simp [Blocks.units, k] <;> omega

theorem card_boundedMultiIndices (t : S.ι → ℕ) (pos : ∀ i, 0 < t i) :
    (card (boundedMultiIndices t) : ℝ) ∈ Set.Icc (∏ i, (t i : ℝ) ^ (S.factor i).d / (S.factor i).d.factorial) (S.vol (t ·)) := by
  rw [Fintype.card_coe, Size.card_boundedMultiIndices ⟨t, t, pos, le_rfl⟩, Size.rank, Nat.cast_prod, Blocks.vol]
  constructor <;> gcongr with i <;> have := pos i
  · convert Nat.pow_le_choose (α := ℝ) _ _ using 4; dsimp only; omega
  · exact_mod_cast (choose_le_add (s := t i - 1) (t := 0) (u := t i) _ (by omega)).1

variable (R) in
theorem eventually_bridge (Φ : Fields e) : ∀ᶠ m in atTop, ∀ B l : ℕ, ∀ ζ > (0 : ℝ), ∀ ε > 0, ∃ s, ∃ η > 0, ∀ᶠ n : ℕ in atTop,
    ∃ (t L k j : _) (σ : Spread (X := X) R L k j), Nonempty L.N ∧ reach t ≤ ζ * n ∧ k ≤ (l + 1) * reach t ∧ (∀ i, L.ht i ≤ (l + 1) * (Φ.γ * reach t)) ∧
      (∀ i, j i ≤ if S.moving i then k else 0) ∧ card (boundedMultiIndices t) ≤ vol S n ∧
      ∀ {ρ : R →ₐ[Qbar] R} (K K' : Kernel X ρ) (g₀ d g), ∀ μ ≥ (0 : ℝ), Mid m n B (K.b + g₀) → Mid m n B (K'.b + (g₀ + d)) → card K'.ι ≤ B * μ →
        K.plain.Generated (g₀ - reach t • e.step) → Local (K.marked (S.units n) g₀) (K'.marked (S.units n) (g₀ + d)) s (η * (μ * vol S n)) g →
          ∃ g', ∃ η' ≥ 0, rdim R ((K.plain.deg g₀).map (g - g')) ≤ ε * (μ * vol S n) ∧ vol S n ^ l * η' ≤ card L.N * (ε * (μ * vol S n)) ∧
            Nonempty (Bridge Φ t K K' g₀ d g' (Mid m n B) η' σ l) := by
  filter_upwards [eventually_isNearlyLocal Φ] with m tested B l ζ ζ0 ε ε0
  have small (c : ℝ) {b} (h : 0 < b) : ∀ᶠ x in 𝓝[>] 0, c * x ≤ b := ((continuous_const_mul c).tendsto' 0 0 (by simp)).eventually_le_const h |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, δ0 : 0 < δ, δ1, δζ, δγ⟩ := (eventually_mem_nhdsWithin.and <| (small 1 one_pos).and <| (small (card S.ι) ζ0).and (small (card S.ι * (Φ.γ + 1)) one_pos)).exists
  obtain ⟨C, C0, dim⟩ := e.exists_finrank_le fun _ => B
  let κ : ℝ := ∏ i, δ ^ (S.factor i).d / (S.factor i).d.factorial
  obtain ⟨ε', ε1 : 0 < ε', hε⟩ := (eventually_mem_nhdsWithin.and (small B (b := κ ^ (l + 1) * ε / 2) (by positivity))).exists
  obtain ⟨s, tested⟩ := tested B δ δ0 (by linarith) ε' ε1
  obtain ⟨η, η0 : 0 < η, ηε, hη⟩ := (eventually_mem_nhdsWithin.and <| (small 1 ε0).and (small (s.card * C) (b := κ ^ (l + 1) * ε / 2) (by positivity))).exists
  refine ⟨s, η, η0, ?_⟩
  filter_upwards [tested, eventually_gt_atTop 0] with n tested n0
  set t := fun i => ⌈δ * (S.units n i : ℕ)⌉₊
  rw [one_mul] at δ1 ηε
  have v1 := one_le_vol (S := S) n0
  have pos i : 0 < t i := Nat.ceil_pos.2 (mul_pos δ0 (Nat.cast_pos.2 (S.units_pos n0 i)))
  have le i : t i ≤ S.units n i := Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) δ1)
  have fixed (i) (h : ¬ S.moving i) : t i = 1 := ((le i).trans (ite_eq_right h).le).antisymm (pos i)
  have short : reach t ≤ card S.ι * (δ * n) := by
    rw [reach, Nat.cast_sum, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i _ => (Nat.lt_ceil.1 (Nat.sub_one_lt (pos i).ne')).le.trans ?_
    gcongr; unfold Blocks.units; split <;> omega
  obtain ⟨T⟩ := nonempty_move (V := Φ) pos fixed
  replace tested := tested T (by rify; grw [short]; nlinarith [n.cast_nonneg (α := ℝ)])
  obtain ⟨L, k, j, σ, hk, ht, hj, hN, bridge⟩ : ∃ (L k j : _) (σ : Spread (X := X) R L k j), k = (l + 1) * reach t ∧ (∀ i, L.ht i ≤ (l + 1) * (Φ.γ * reach t)) ∧
      j = (l + 1) • (t - 1) ∧ card L.N = card (boundedMultiIndices t) ^ (l + 1) ∧ ∀ {ρ : R →ₐ[Qbar] R} {K K' : Kernel X ρ} {g₀ d g ok η},
        Nonempty (Bridge Φ t K K' g₀ d g ok η ((Spread.one X R).comp T) 0) → Nonempty (Bridge Φ t K K' g₀ d g ok η σ l) := by
    have tall α : Φ.ht t α ≤ Φ.γ * reach t := Nat.mul_le_mul_left _ (order_le α.2)
    exact l.rec ⟨_, _, _, (Spread.one X R).comp T, by simp, fun i => by simpa using tall i.2, by simp, by simp, id⟩ fun l ⟨L, k, j, σ, hk, ht, hj, hN, h⟩ =>
      ⟨_, _, _, σ.comp T, by simp [hk, add_mul], fun i => (add_le_add (ht _) (tall _)).trans (add_one_mul ..).ge, hj ▸ (succ_nsmul ..).symm,
        (Fintype.card_prod ..).trans (hN ▸ rfl), (h · |>.some.comp T)⟩
  have many : κ * vol S n ≤ card (boundedMultiIndices t) := le_trans (by
    simp only [κ, vol, Blocks.vol, ← Finset.prod_mul_distrib, div_mul_eq_mul_div, ← mul_pow]
    gcongr with i; exacts [fun i _ => by have := S.units_pos (Nat.cast_pos (α := ℝ) |>.2 n0) i; positivity, (mul_pos δ0 (S.units_pos (Nat.cast_pos.2 n0) i)).le,
      by simpa [t] using Nat.le_ceil _]) (card_boundedMultiIndices t pos).1
  refine ⟨t, L, k, j, σ, Fintype.card_pos_iff.1 (hN ▸ pow_pos (Fintype.card_pos_iff.2 ⟨T.o⟩) _),
    by grw [short, ← mul_assoc, δζ], hk.le, ht, fun i => ?_, (card_boundedMultiIndices t pos).2.trans (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
    gcongr; simpa using Nat.cast_le (α := ℝ) |>.2 (le i)), fun K K' g₀ d g μ μ0 ⟨v, hv, w⟩ ⟨v', hv', w'⟩ few gen ⟨lin, lost⟩ => ?_⟩
  · rw [hj, hk]; split_ifs with m
    exacts [Nat.mul_le_mul_left _ (Finset.single_le_sum (f := (t · - 1)) (by simp) (Finset.mem_univ i)), by simp [fixed i m]]
  obtain ⟨p, lin', top, fix⟩ := K'.exists_retraction (S.units n) (g₀ + d)
  rw [Marked.loss, Finset.sum_insertNone] at lost
  have diff : rdim R ((K.plain.deg g₀).map (g - p ∘ₗ g)) ≤ exc ((K.plain.deg g₀).map g) (K'.plain.deg (g₀ + d)) := by
    rw [← exc_ker_eq_rdim_map, excess_map_eq_excess_comap]; exact excess_anti_of_mem fun v _ m => sub_eq_zero.2 (fix _ m).symm
  refine ⟨p ∘ₗ g, κ ^ (l + 1) * ε * (μ * vol S n ^ 2), by positivity, by grw [diff, ← ηε, ← lost]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => excess_nonneg₅),
    by grw [hN, Nat.cast_pow, ← many]; exact le_of_eq (by ring), bridge (nonempty_bridge T (u := S.units n) (fun c v => (congrArg p (lin c v)).trans (lin' ..)) (fun _ => top _) gen ?_)⟩
  rintro _ ⟨b, hb, rfl⟩
  grw [Kernel.peetre_jet_bound (η := η * (μ * vol S n)) (g := p ∘ₗ g) (w ▸ w' ▸ tested v hv v' hv' b hb) (fun _ => top _) fun q m => ?_,
    show Module.finrank Qbar (X.deg (e.unit b)) ≤ C * vol S n by simpa using! dim (S.units n) (b ·) (S.units_pos n0) fun i => mod_cast hb.2 i, few]
  · linear_combination (μ * vol S n ^ 2) * (add_le_add hε hη)
  grw [← lost, ← Finset.single_le_sum (fun _ _ => excess_nonneg₅) m, excess_map_eq_excess_comap, excess_map_eq_excess_comap, excess_map_eq_excess_comap]
  exact (excess_anti_of_mem (B := (K'.plain.deg (g₀ + d)).comap g ⊓ ((K'.marked (S.units n) (g₀ + d)).part q).comap g) fun v _ m => by
    rw [Submodule.mem_comap, LinearMap.comp_apply, fix _ m.1]; exact m.2.2).trans
    (excess_inf_le₃.trans (add_le_add (excess_mono₄ inf_le_left le_rfl) le_rfl))

end GaussianVarieties.Heart
