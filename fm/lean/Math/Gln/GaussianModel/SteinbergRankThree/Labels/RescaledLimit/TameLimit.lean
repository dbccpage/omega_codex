import Gln.GaussianModel.SteinbergRankThree.Labels.RescaledLimit.Ultraproduct
import Gln.GaussianModel.SteinbergRankThree.Labels.TameFamilies.Basic
import Gln.GaussianModel.SteinbergRankThree.Labels.Jets.CauchyBounds

noncomputable section

namespace SteinbergRankThree.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Half Filter Topology Matrix IteratedLimitData
open Fintype (card)
open scoped Kronecker

variable [Datum]

theorem chart_one_full {σ : Scale} {ι : σ → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)] {K : Lin} [Tensor K] [Complete K]
    [AdicAction σ K] {T : Finset Site} (e : ∀ i, ι i × Fin (σ.base i ^ T.card / card (ι i)) ↪ (T → Fin (σ.base i)))
    (h : ∀ᶠ i in σ.𝒰, σ.N i * card (ι i) ≤ σ.base i ^ T.card) : ordMap K ((Chart.full σ T).comap e).fst (fun _ => 1) = 1 := by
  classical
  let 𝒜 := adic K ⊥
  suffices t : 𝒜.top ((Chart.full σ T).comap e).fst = ⊤ by
    ext x : 1; rw [adic_top] at t
    obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 (t.ge (Lin.Sub.mem_top (x := x)))
    exact DFunLike.congr_fun (ordMap_one_mul (K := K) ..) y
  have full : 𝒜.top (.full σ T) = ⊤ := by rw [𝒜.top_eq, 𝒜.op_eq _ .one, Chart.kernel_full_one, 𝒜.act_unit]; simp
  refine eq_of_le_of_rk_le le_top ?_
  rw [𝒜.top_eq, 𝒜.op_eq _ .one, Chart.kernel_fst_one, ← 𝒜.op_eq _ .one, ← 𝒜.top_eq, show rk (⊤ : K.Sub Unit) = 1 - 0 by simp]
  refine le_of_tendsto_of_tendsto (σ.tendsto_cast.inv_tendsto_atTop.const_sub 1) (𝒜.tendsto_top_comap _ e) (h.mono fun i h => ?_)
  have c : card (T → Fin (σ.base i)) = σ.base i ^ T.card := by simp
  simp only [full, rk_top, Nat.card_unique, Nat.cast_one, one_mul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, c, Pi.inv_apply]
  generalize σ.base i ^ T.card = d at h ⊢
  have big : (σ.N i * card (ι i) : ℝ) ≤ d := mod_cast h
  have div : (d : ℝ) < card (ι i) * ((d / card (ι i) : ℕ) + 1) := mod_cast Nat.lt_mul_div_succ _ Fintype.card_pos
  have p := σ.N_pos i
  rw [le_div_iff₀ (big.trans_lt' (by positivity))]
  rw [← le_inv_mul_iff₀ (by positivity)] at big
  linarith

variable {π : IteratedLimitData} (K : ℕ × π.I → Lin) [∀ p, Tensor (K p)] [∀ p, ValuedField (K p)] [∀ p, AdicField π.old (K p)] {S : Set Site}
  {U : π.new → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] {P : Type} [Leaf P]

theorem IteratedLimitData.exists_chart (h : π.new.Poly fun i => card (U i)) (n : ∀ i, Nonempty (U i)) (c : S.Countable) :
    ∃ R : Chart U, Disjoint S R.sites ∧ ∀ᶠ p in π.pairs, terms K R (fun _ => 1) p = 1 := by
  classical
  obtain ⟨⟨j, h⟩, k, base⟩ := And.intro (Scale.Poly.N.mul h) π.new.le_base
  obtain ⟨u, inj, new⟩ := Site.exists_new (Fin (k * j)) c
  let T := Finset.univ.map ⟨u, inj⟩
  have e i : U i × Fin (π.new.base i ^ T.card / card (U i)) ↪ (T → Fin (π.new.base i)) :=
    (Function.Embedding.nonempty_of_card_le (by simp [Nat.mul_div_le])).some
  refine ⟨((Chart.full π.new T).comap e).fst, by simpa [Set.disjoint_right, T], (eventually (h.and base)).mono fun p h =>
    chart_one_full (σ := π.old) (fun x => e (π.index p x)) (h.mono fun x ⟨h, base⟩ => ?_)⟩
  refine (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (PNat.pos _))).trans (h.trans ?_)
  simpa [T, pow_mul] using Nat.pow_le_pow_left base j

variable {K} (R : Chart fun i => Jet P (π.new.N i)) (S) (c : ∀ p, P → (K p).Map Unit Unit)

def IsEventuallyNearTame : Prop := ∀ k, ∀ᶠ p in π.pairs, (∀ z, On (S ∪ R.sites) (c p z).graph) ∧
  ∃ n ≥ k, NearTame (t := π.order p) n (1 / n) (chart R p) S (c p)

variable {R S c}

theorem IsEventuallyNearTame.near (h : IsEventuallyNearTame S R c) (R' : Chart U) (d) (d' : Disjoint S R'.sites) {ρ m : ℕ} {z : Fin m → P} {q s} (i : ∀ a, z a ∈ region P ρ)
    (pass : Passes (o := π.new.N) ρ z q s) {r : ℝ} (l : r < 0) : ∀ ε > 0, ∀ᶠ p in π.pairs,
      NearDivisible ε (r * π.order p) (∑ a, terms K (R.tens R' d) (q a) p * c p (z a) * terms K (R.tens R' d) (s a) p) := fun ε pos => by
  have size {a : ∀ x, Matrix (Jet P (π.new.N x) × U x) (Jet P (π.new.N x) × U x) Cl} (o : Ordinary a) :
      ∀ᶠ n : ℕ in atTop, ∀ᶠ x in π.new.𝒰, ∀ u v, ‖a x u v‖ ≤ ℓ ^ (n * π.new.N x) := by
    obtain ⟨C, _, b⟩ := o.exists_le
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < ℓ from one_lt_ell)).eventually_ge_atTop C] with n l
    exact b.mono fun x b u v => by grw [b, l, ← pow_mul]
  have small := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨k, b, hm, hρ, k0, hε, hr⟩ := ((eventually_all.2 fun a => (size (pass.left a)).and (size (pass.right a))).and <|
    (eventually_ge_atTop m).and <| (eventually_ge_atTop ρ).and <| (eventually_gt_atTop 0).and <|
    (small.eventually_le_const pos).and (small.eventually_le_const (neg_pos.2 l))).exists
  filter_upwards [h k, eventually_all.2 fun a => ordinary (pass.left a), eventually_all.2 fun a => ordinary (pass.right a), eventually pass.norm_le,
    eventually (eventually_all.2 fun a => (b a).1.and (b a).2)] with p ⟨_, n, l, t⟩ left right le b
  have sub := region_mono (P := P) (hρ.trans l)
  have one := Jet.one_le_ell
  obtain ⟨x, dx, rk⟩ := t (chart R' p) d z (fun a x => q a (π.index p x)) (fun a x => s a (π.index p x)) (hm.trans l) d' (fun a => sub (i a))
    ⟨left, right, le.mono fun x le f m => le f ⟨m.1, fun z k => m.2 z (sub k)⟩⟩
    (b.mono fun x b a u v => by grw [(b a).1, (b a).2, mul_assoc, ← l.le]; exact ⟨le_rfl, le_rfl⟩)
  refine ⟨x, dx.mono ?_, rk.trans (by grw [← hε, l.le])⟩
  grw [le_neg.1 hr, l.le]; exact le_of_eq (by ring)

variable (V : π.Field K) (h : IsEventuallyNearTame S R c) (one : ∀ᶠ p in π.pairs, terms K R (fun _ => 1) p = 1) (s : S.Countable)
include h one s

theorem IsEventuallyNearTame.exists_to (z : P) : ∃ b : Bop V.prod.K, HasOperatorLimit₂ V.prod (c · z) b.val := by
  obtain ⟨ρ, m⟩ := exists_region z
  have d : Disjoint R.sites (Chart.unit π.new).sites := by simp
  let Q := R.tens _ d
  have pass : Passes (o := π.new.N) (U := fun _ => Unit) ρ (fun _ : Fin 1 => z) (fun _ x => ellPow (ρ + 1 : ℕ) x • 1) fun _ _ => 1 :=
    ⟨fun _ => by fun_prop, fun _ => .one, .of_forall fun x f i u v => by
      rw [ellPow, ← Nat.cast_mul, Int.floor_natCast, zpow_natCast]
      simpa using inv_mul_le_one_of_le₀ (norm_jetMul_integral i m u.1 v.1) (by positivity)⟩
  have o (a p) : terms K Q a p ∈ (On (S ∪ R.sites)).subring Unit := On.mono (on_ordMap ..) (by simp [Q])
  have n := h.near _ d (by simp) (fun _ => m) pass neg_one_lt_zero
  simp only [Fin.sum_univ_one] at n
  obtain ⟨b, t, k⟩ := V.scaled.exists_to (s.union R.sites.countable_toSet)
    ((h 0).mono fun p h => Subring.mul_mem _ (Subring.mul_mem _ (o _ p) (h.1 z)) (o _ p)) n
  have i : Ordinary fun x => (ellPow (ρ + 1 : ℕ) x)⁻¹ • (1 : Matrix (Jet P (π.new.N x) × Unit) (Jet P (π.new.N x) × Unit) Cl) := by fun_prop
  refine ⟨ordOp _ Q _ * .mk b ⟨_, k⟩, ((V.to_ordMap Q i).mul t).congr ?_⟩
  filter_upwards [one, ordinary i, ordinary (pass.left 0)] with p one a b
  have one : ordMap (K p) (chart Q p) (fun _ => 1) = 1 := chart_one_tens one (ordMap_unit (σ := π.old)) d
  simp only [terms, ← mul_assoc, ← ordMap_mul _ a b]; simp [one]

theorem IsEventuallyNearTame.exists_tame : ∃ b : P → Bop V.prod.K, (∀ z, HasOperatorLimit₂ V.prod (c · z) (b z).val) ∧ IsTame R S b := by
  choose b t using h.exists_to V one s
  refine ⟨b, t, .of_passes (Bop.ext ((V.to_ordMap R .one).unique .one one)) (fun z => (t z).on ((h 0).mono fun _ h => h.1 z))
    fun R' d ρ n z q s d' i pass => Bop.norm_le_one_iff.2 (Divisible.of_forall_lt fun r l => HasOperatorLimit₂.divisible ?_ V.scaled (h.near R' d d' i pass l))⟩
  simp only [map_sum, map_mul]
  exact .sum _ fun a => ((V.to_ordMap _ (pass.left a)).mul (t _)).mul (V.to_ordMap _ (pass.right a))

end SteinbergRankThree.Limit
