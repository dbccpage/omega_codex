import Gln.GaussianModel.RankTwo.Square.Interpolation.Strips
import Gln.GaussianModel.RankTwo.Square.Division.Basic
import Gln.GaussianModel.RankTwo.Square.FunctionField.Basic

namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι α : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} {P : SubField L}
  {A : Posn → L.Sub ι} {s : Finset α} {φ : α → Posn → ℝ} {B : α → L.Sub ι} {X : L.Sub ι} {χ ψ : Posn → ℝ} {t : Posn} {η ε ℓ h r u w w' : ℝ} (F : Q.Factor)

namespace Interpolation

theorem marked_inf (ψ) (X : L.Sub ι) : F.marked s φ B w ⊓ (X ⊔ (F.K ψ).pow ι) = F.marked s.insertNone (·.elim ψ φ) (·.elim X B) w :=
  eq_of_forall_le_iff fun Y => by simp [Factor.marked, Option.forall]; tauto

theorem layer_le (X : L.Sub ι) (p : Profile χ) (q : Profile ψ) : F.width * exc (X ⊓ (F.K χ).pow ι) ((F.K (χ + ψ)).pow ι) ≤ Nat.card ι * mass ψ := by
  have := F.width_pos
  grw [inf_le_right, excess_pow, mul_left_comm, F.width_mul_exc_kernel_le p (p.add q), sup_eq_right.2 (le_add_of_nonneg_right q.nonneg), mass_add p q, add_sub_cancel_left]

theorem layer_eq (X : L.Sub ι) (p : Profile χ) (q : Profile ψ) :
    exc (X ⊓ (F.K χ).pow ι) ((F.K (χ + ψ)).pow ι) = rk (X ⊓ (F.K χ).pow ι) - rk (X ⊓ (F.K (χ + ψ)).pow ι) := by
  rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, ← Lin.Sub.pow_inf, inf_eq_right.2 (F.K_add_le_left p q)]

variable [Q.Division] (marks : ∀ a ∈ s, Profile (φ a) ∧ On F.sitesᶜ (B a))
include marks

theorem sum_exc_marked_strip_le {β : Type} {x : β → Posn} (o : On F.sitesᶜ X) (p : 0 ≤ h) (wide : w' ≤ F.width) (dis : Pairwise fun i j => Disjoint (boxAt (x i) ℓ) (boxAt (x j) ℓ))
    (J : Finset β) (q : Profile χ) (sub : ∀ j ∈ J, strip (x j) ℓ h ≤ χ) (room : w ≤ w' - mass χ) (d : ∀ a ∈ s, φ a ⊓ χ = 0) :
    ∑ j ∈ J, exc (F.marked s φ B w) (X ⊔ (F.K (strip (x j) ℓ h)).pow ι) ≤ exc (F.marked s φ B w') (X ⊔ (F.K χ).pow ι) := by
  induction J using Finset.cons_induction generalizing χ with
  | empty => simp
  | cons j J n ih =>
    obtain ⟨b, sub⟩ := Finset.forall_mem_cons .. |>.1 sub
    obtain ⟨ψ, r, a, apart, sub⟩ : ∃ ψ, Profile ψ ∧ ψ ≤ χ ∧ strip (x j) ℓ h ⊓ ψ = 0 ∧ ∀ i ∈ J, strip (x i) ℓ h ≤ ψ := by
      refine ⟨(boxAt (x j) ℓ)ᶜ.indicator χ, q.indicator measurableSet_boxAt.compl, indicator_le_self' fun σ _ => q.nonneg σ, funext fun σ => ?_, fun i k σ => ?_⟩ <;>
        by_cases m : σ ∈ boxAt (x j) ℓ
      · simp [strip, m, p]
      · simp [strip, m, q.nonneg]
      · simp [strip, m, disjoint_right.1 (dis (ne_of_mem_of_not_mem k n)) m]
      · simpa [m] using sub i k σ
    have d' c m : φ c ⊓ ψ = 0 := ((inf_le_inf_left _ a).trans (d c m).le).antisymm ((marks c m).1.inf r).nonneg
    have room' : w ≤ w' - mass ψ := by linarith [mass_mono r q a]
    have div := Division.out F (s := s.insertNone) (φ := (·.elim (strip (x j) ℓ h) φ)) (A := (·.elim X B)) r wide
      (Finset.forall_mem_insertNone.2 ⟨⟨profile_strip p, apart, o⟩, fun c m => ⟨(marks c m).1, d' c m, (marks c m).2⟩⟩)
    simp only [← marked_inf] at div
    have all := F.rk_marked_inf_K marks r d' wide
    rw [Factor.count, mul_right_inj' F.width_ne_zero] at all
    have le {ψ} (r : Profile ψ) (l : ψ ≤ χ) := sup_le_sup_left (Lin.Sub.pow_mono (F.K_anti r q l)) X
    have h₁ := excess_mono₃ (F.marked_mono (s := s) (φ := φ) (A := B) room') (le_refl (X ⊔ (F.K (strip (x j) ℓ h)).pow ι))
    have h₂ := excess_mono₃ (inf_le_inf_left (F.marked s φ B w') (le_sup_right (a := X) (b := (F.K ψ).pow ι))) (le_refl (X ⊔ (F.K (strip (x j) ℓ h)).pow ι))
    have h₃ := rk_mono (inf_le_inf_left (F.marked s φ B w') (le_inf (le r a) (le (profile_strip p) b)))
    specialize ih r sub room' d'
    rw [inf_right_comm] at div; rw [← inf_assoc] at h₃
    simp only [Finset.sum_cons, excess_eq_rank_sub_rank_inf₂] at h₁ h₂ ih ⊢
    linear_combination ih + h₁ + h₂ + h₃ + div - all

theorem abs_layer_le {S : Set Posn} {d γ M : ℝ} (m : MeasurableSet S) (sub : ∀ a ∈ s, ∀ σ ∉ S, φ a σ = 0) (rank : r ∈ Icc 0 (Nat.card ι : ℝ))
    (linear : ∀ w ∈ Icc 0 (u + γ), |F.count s φ B w - r * w| ≤ d) (g : 0 < γ) (e : 0 ≤ ε) (wide : u + γ ≤ F.width) (room : M + γ ≤ u)
    (small : 2 * d + Nat.card ι * M ≤ γ * ε) (p : Profile χ) (q : Profile ψ) (light : mass χ + mass ψ ≤ M) :
    |F.width * exc (F.marked s φ B u ⊓ (F.K χ).pow ι) ((F.K (χ + ψ)).pow ι) - r * mass ψ| ≤ ε * mass ψ + Nat.card ι * mass (S.indicator ψ) := by
  have p₂ := p.indicator m.compl; have q₁ := q.indicator m; have q₂ := q.indicator m.compl; have k := (p.add q).indicator m
  have dis {f g : Posn → ℝ} (p : Profile f) (q : Profile g) (z : ∀ σ ∉ S, f σ = 0) : f ⊓ Sᶜ.indicator g = 0 := by
    ext σ; by_cases h : σ ∈ S <;> simp [h, z, p.nonneg, q.nonneg]
  have z σ : σ ∉ S → S.indicator (χ + ψ) σ = 0 := (indicator_of_notMem · _)
  have marks' : ∀ a ∈ s.insertNone, Profile (a.elim (S.indicator (χ + ψ)) φ) ∧ On F.sitesᶜ (a.elim ⊥ B) :=
    Finset.forall_mem_insertNone.2 ⟨⟨k, Class.bot _⟩, marks⟩
  have avoid : ∀ a ∈ s.insertNone, a.elim (S.indicator (χ + ψ)) φ ⊓ (Sᶜ.indicator χ + Sᶜ.indicator ψ) = 0 := indicator_add' Sᶜ χ ψ ▸
    Finset.forall_mem_insertNone.2 ⟨dis k (p.add q) z, fun a h => dis (marks a h).1 (p.add q) (sub a h)⟩
  have near w (lo : 0 ≤ w) (hi : w ≤ u + γ) :
      F.count s.insertNone (·.elim (S.indicator (χ + ψ)) φ) (·.elim ⊥ B) w ∈ Icc (r * w - d - Nat.card ι * M) (r * w + d) := by
    have a := abs_le.1 (linear w ⟨lo, hi⟩)
    have b := layer_le F (F.marked s φ B w) .zero k
    grw [mass_mono k (p.add q) (indicator_le_self' fun σ _ => (p.add q).nonneg σ), mass_add p q, light] at b
    have c := mul_nonneg F.width_pos.le (exc_nonneg (F.marked s φ B w) ((F.K (S.indicator (χ + ψ))).pow ι))
    simp only [Factor.count, ← marked_inf, bot_sup_eq, F.K_zero, Lin.Sub.pow_top, inf_top_eq, zero_add, excess_eq_rank_sub_rank_inf₂] at a b c ⊢
    constructor <;> linarith
  have split := mass_add q₁ q₂; rw [indicator_self_add_compl] at split
  have := mass_mono p₂ p (indicator_le_self' fun σ _ => p.nonneg σ); have := p₂.mass_nonneg; have m₁ := q₁.mass_nonneg; have m₂ := q₂.mass_nonneg
  set x := u - mass (Sᶜ.indicator χ) - mass (Sᶜ.indicator ψ) with hx
  have lo := F.le_layer_marked marks' p₂ q₂ avoid (w := u) (u := x - γ) (v := x) (by linarith) (by linarith) le_rfl
  have hi := F.layer_marked_le marks' p₂ q₂ avoid (w := u) (u := u) (by linarith) (by linarith) (by linarith) wide
  grw [← (near x (by linarith) (by linarith)).1, (near (x - γ) (by linarith) (by linarith)).2] at lo
  grw [(near (u + γ) (by linarith) le_rfl).2, ← (near u (by linarith) (by linarith)).1] at hi
  rw [layer_eq F _ p₂ q₂, ← indicator_add', ← marked_inf, bot_sup_eq, inf_assoc, inf_assoc, ← Lin.Sub.pow_inf, ← Lin.Sub.pow_inf, ← F.K_add k p₂ (dis k p z),
    ← F.K_add k ((p.add q).indicator m.compl) (dis k (p.add q) z), indicator_self_add_compl, indicator_add', add_right_comm _ _ (Sᶜ.indicator χ),
    indicator_self_add_compl] at lo hi
  have b := layer_le F (F.marked s φ B u) p q₁
  have c := mul_nonneg F.width_pos.le (exc_nonneg (F.marked s φ B u ⊓ (F.K χ).pow ι) ((F.K (χ + S.indicator ψ)).pow ι))
  rw [layer_eq F _ p q₁] at b c
  rw [layer_eq F _ p q, split, abs_le]
  constructor <;> refine le_of_mul_le_mul_left ?_ g
  · linear_combination lo + mass (Sᶜ.indicator ψ) * small + γ * (c + mass (S.indicator ψ) * (e + rank.2))
  · linear_combination hi + mass (Sᶜ.indicator ψ) * small + γ * (b + mass (S.indicator ψ) * (e + rank.1))

end Interpolation
variable [Q.Division] (marks : ∀ a ∈ s, Profile (φ a) ∧ On F.sitesᶜ (B a)) (f : Q.IsFn P A) (o : ∀ t, On F.sitesᶜ (A t))
include marks f o

theorem IsFn.follows_marked (lt : w < w') (wide : w' ≤ F.width) (n : 0 ≤ η) (e : η < ε)
    (small : ∀ᶠ ℓ in 𝓝[>] 0, ∀ᶠ h in 𝓝[>] 0, ∃ᶠ t in Posn.atTop, F.jets (strip t ℓ h) (F.marked s φ B w') (A t) ≤ η) : F.Follows ε (F.marked s φ B w) A := by
  have v := F.width_pos
  obtain ⟨κ, k, k₁⟩ := exists_between (sub_pos.2 e)
  obtain ⟨r, r₀, near⟩ := f.uniform k
  obtain ⟨Λ, small, (Λ₀ : 0 < Λ), -, side⟩ :=
    (small.and (eventually_mem_nhdsWithin.and (tendsto_sideOf (Ioc_mem_nhdsGT (lt_min (inv_pos.2 two_pos) (div_pos r₀ three_pos)))))).exists
  obtain ⟨Λ₁, side⟩ := le_min_iff.1 side
  obtain ⟨h₁, (h₀ : 0 < h₁), small⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 small
  have ev {a b : ℝ → ℝ} (l : a 0 < b 0) (x : Continuous a := by fun_prop) (y : Continuous b := by fun_prop) := x.continuousAt.eventually_lt y.continuousAt l
  obtain ⟨δ, d, d₁, d₂, d₃⟩ : ∃ δ > 0, δ < h₁ ∧ δ < sideOf Λ / 2 ∧ w < w' - Λ * δ := ((ev h₀).and ((ev (half_pos (sideOf_pos Λ₀))).and (ev (by simpa)))).exists_gt
  obtain ⟨ξ, centre, close⟩ : ∃ ξ, boxAt ξ Λ = Metric.ball 0 (sideOf Λ / 2) ∧ ‖ξ‖ ≤ sideOf Λ :=
    ⟨-(sideOf Λ / 2, 0), by rw [boxAt_eq_ball (.inl Λ₁), neg_add_cancel], by simp [abs_of_nonneg, sideOf_nonneg]⟩
  set U := F.marked s φ B w
  have lim ψ (p : Profile ψ) : ∃ g, Tendsto (fun t => F.width * exc U (A t ⊔ (F.K (shift t ψ)).pow ι)) (cocompact Posn) (𝓝 g) :=
    ⟨_, ((IsFn.const (Q := Q) (P := ⊤) trivial).tendsto_excess₂ (f.toTop.sup (IsFn.K F p).pow)).const_mul _⟩
  choose! g lim using lim
  have move ψ (p : Profile ψ) ξ (l : ‖ξ‖ ≤ r) : g (shift ξ ψ) ≤ g ψ + κ * mass ψ :=
    le_of_tendsto_of_tendsto (lim _ (p.shift ξ)) (((lim ψ p).comp (tendsto_add_cocompact ξ)).add_const _) (near.mono fun t near => by
      have := sub_nonneg.2 (by simpa using rk_le_card (F.K (shift (t + ξ) ψ)) : rk (F.K (shift (t + ξ) ψ)) ≤ 1)
      simp only [Function.comp, shift_shift, add_comm ξ]
      grw [excess_triangle₄ _ (A (t + ξ) ⊔ (F.K (shift (t + ξ) ψ)).pow ι), excess_sup_pow₂ (F.indep_K (o _) _) (F.indep_K (o _) _), excess_le_dist₂ (A _),
        near _ (by simpa), mul_add, mul_left_comm, F.width_mul_corank_kernel_le (p.shift _), mass_shift])
  obtain ⟨c, c₀, c₁, eq⟩ : ∃ c < ε, 0 < c ∧ c = η + κ := ⟨_, by linarith, by positivity, rfl⟩
  refine eventually_thin_iff.2 ⟨δ, d, fun ψ p => ?_⟩
  suffices g ψ - c * mass ψ ≤ 0 from ((lim ψ p.toProfile).eventually_le_const (u := ε * mass ψ) (by nlinarith [p.pos])).mono fun t l => by
    rwa [Factor.jets, mass_shift, div_le_iff₀ p.pos]
  refine Interpolation.nonpos_of_strips (G := fun ψ => g ψ - c * mass ψ) (C := Nat.card ι + c) (ξ := ξ) p.toProfile (fun σ => ?_) Λ₀ Λ₁ d (by positivity)
    (by simpa using le_of_tendsto' (lim 0 .zero) (b := 0) (by simp [exc])) (fun χ ψ p q => ?_) (fun χ ψ p q dis => ?_) fun ℓ N x fills i h h₂ h₃ => ?_
  · by_cases z : ψ σ = 0
    · exact z.trans_le ((profile_strip d.le).nonneg σ)
    exact (p.le σ).trans (strip_of_mem (centre ▸ mem_ball_zero_iff.2 ((p.near z).trans_lt d₂))).ge
  · have a : g χ ≤ g ψ + Nat.card ι * ∫ σ, |χ σ - ψ σ| := le_of_tendsto_of_tendsto' (lim χ p) ((lim ψ q).add_const _) fun t => by
      grw [excess_triangle₄ _ (A t ⊔ (F.K (shift t ψ)).pow ι), excess_sup_sup, excess_self₃, zero_add, excess_pow, excess_le_dist₂ (F.K _), dist_comm, mul_add, mul_left_comm,
        (F.dist_K_le (p.shift t) (q.shift t)).trans_eq (mass_shift (φ := fun σ => |χ σ - ψ σ|))]; rfl
    have b : mass ψ - mass χ ≤ ∫ σ, |χ σ - ψ σ| := by
      grw [← abs_integral_le_integral_abs, ← neg_le_abs, integral_sub p.integrable q.integrable, neg_sub]; rfl
    nlinarith only [a, b, c₁]
  · have : g (χ + ψ) ≤ g χ + g ψ := le_of_tendsto_of_tendsto' (lim _ (p.add q)) ((lim χ p).add (lim ψ q)) fun t => by
      have i ψ := F.indep_K (o t) (shift t ψ)
      have r := rk_sup_add_inf (A t ⊔ (F.K (shift t χ)).pow ι) (A t ⊔ (F.K (shift t ψ)).pow ι)
      rw [← sup_sup_distrib_left, ← Lin.Sub.pow_sup, rk_sup_pow (i χ), rk_sup_pow (i ψ), rk_sup_pow ((i χ).sup_right (i ψ))] at r
      grw [← mul_add, ← excess_inf_le₂, ← sup_eq_add dis, shift_sup, F.K_sup (p.shift t) (q.shift t)]
      gcongr 2
      exact (eq_of_le_of_rk_le (by rw [Lin.Sub.pow_inf]; exact sup_inf_le) (by
        rw [rk_sup_pow ((i χ).inf_right (i ψ))]; linear_combination r - (Nat.card ι - rk (A t) : ℝ) * rk_sup_add_inf (F.K (shift t χ)) (F.K (shift t ψ)))).ge
    rw [mass_add p q]; linarith
  have ℓ₀ := fills.pos
  have sum : ∑ j, g (strip (x j) ℓ h) ≤ Λ * h * η := by
    refine isClosed_Iic.mem_of_frequently_of_tendsto ?_ (tendsto_finsetSum _ fun j _ => lim _ (profile_strip h₂.le))
    refine ((Frequently.filter_mono (small ⟨h₂, by linarith⟩) Posn.atTop_le_cocompact).and_eventually
      (s.eventually_all.2 fun a m => (profile_strip (ξ := 0) (ℓ := Λ) h₂.le).eventually_disjoint (marks a m).1)).mono fun t ⟨small, dis⟩ => ?_
    simp only [mem_Iic, shift_strip, add_comm _ t]
    grw [← Finset.mul_sum, Interpolation.sum_exc_marked_strip_le F marks (χ := strip t Λ h) (o t) h₂.le wide (fills.disjoint t) .univ (profile_strip h₂.le)
      (fun j _ => strip_le_strip h₂.le le_rfl (fills.subset t j)) (by grw [mass_strip Λ₀.le, h₃, d₃]) (by simpa [inf_comm] using dis), ← small,
      ← mass_strip (ξ := t) Λ₀.le, F.mass_mul_jets (by rw [mass_strip Λ₀.le]; positivity)]
  have each := Finset.univ.card_nsmul_le_sum (fun j => g (strip (x j) ℓ h)) (g (strip (ξ + x i) ℓ h) - κ * (ℓ * h)) fun j _ => by
    simpa [mass_strip ℓ₀.le] using move (strip (x j) ℓ h) (profile_strip h₂.le) (ξ + x i - x j) (by
      grw [norm_sub_le, norm_add_le, fills.norm_le, fills.norm_le]; linarith only [close, side, sideOf_nonneg ℓ])
  simp only [Finset.card_fin, nsmul_eq_mul] at each
  have all : N * ℓ = Λ := by simpa using fills.card_mul
  rw [mass_strip ℓ₀.le, eq]
  exact nonpos_of_mul_nonpos_right (a := (N : ℝ)) (by linear_combination each + sum - h * η * all) (Nat.cast_pos.2 i.pos)

theorem IsFn.count_sub_le (h : F.Follows ε (F.marked s φ B w') A) (l : u ≤ w) (lt : w < w') (wide : w' ≤ F.width) :
    F.count s φ B w - F.count s φ B u ≤ (w - u) * (ε + grk A) := by
  obtain ⟨ψ, h, p, light⟩ := (Eventually.and h ((eventually_thin one_pos).and (eventually_mass_le (sub_pos.2 lt)))).exists
  refine ge_of_tendsto ((f.tendsto_rk.const_add ε).const_mul _) ?_
  filter_upwards [h, s.eventually_all.2 fun a m => p.eventually_disjoint (marks a m).1] with t h dis
  have q := p.toProfile.shift t; have m := p.pos; have := sub_nonneg.2 l
  have k := F.le_layer_marked marks .zero q (by simpa [inf_comm] using dis) wide l (by simp; linarith)
  rw [F.K_zero, Lin.Sub.pow_top, inf_top_eq, zero_add, ← bot_sup_eq (Lin.Sub.pow ι _), ← F.mass_mul_jets (by simp [m.ne']), mass_shift] at k
  grw [F.jets_le_add_excess q _ (o t) (Class.bot _), h, excess_bot₂] at k
  exact le_of_mul_le_mul_left (by linarith) m

end RankTwoForms.Square
