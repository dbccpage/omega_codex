import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Mesh
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.BezoutForPieces
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.RandomGrid
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.Sites
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.LagrangeInterpolation
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.RowComparison

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter Topology Finset
open ValuedField hiding move
open Component.JetRanks (Mesh plane)
open Grid (LocalRingAtPrime)
open scoped Classical

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] {Λ : Levels W} {σ Θ : ℝ}

theorem gens_le_total (l) (n : ℕ) [NeZero n] {B : Slope F → F.K.Sub Unit} {S T : Finset (Slope F)} (z : 0 ≤ Θ) (o : ∀ c, On Λ.sitesᶜ (B c)) (s : T ⊆ S)
    (d : (T : Set (Slope F)).Pairwise Slope.Apart) (c : (#T / n : ℝ) ≤ 1 / 2) :
    gens (lat (Grid.polys F Λ l (1 / 2))) (van Λ l n Θ B S) ≤ total Λ l n (Θ + 1) (1 / 2) B S - Θ / n * ∑ c ∈ T, (1 - rk (B c)) := by
  have pn : (0 : ℝ) < n := mod_cast NeZero.pos n
  have w (Θ) : ball Θ ≤ van Λ l n Θ B S := ball_le_van
  have a := (line F Λ l n).sum_le_length (Z := fun c => modulo Θ (B c)) (fun c => lies_modulo Θ (by simp [o])) (fun _ => ball_within le_sup_left _) (lies_ball _ 0) .rfl
    (by simpa) (by rw [line_N, ← Nat.cast_le (α := ℝ)]; field_simp at c; linarith) s
  simp only [Line.length, ← modulo_sup, line_P, line_E, len_ball_modulo z, ← mul_sum, line_ε] at a
  replace a := a.trans (len_mono_left (lat_mono (polys_mono F Λ l c)) (van Λ l n Θ B S))
  unfold total
  generalize Grid.polys F Λ l (1 / 2) = X at a ⊢
  have e : twist 1 (van Λ l n Θ B S) = van Λ l n (Θ + 1) B S := by simp [van, add_comm]
  have b := le_len_sup_twist (lat X) (van Λ l n (Θ + 1) B S) zero_le_one
  have k := len_eq_of_le_left (twist_le (lat X) zero_le_one) (van Λ l n (Θ + 1) B S)
  rw [sup_comm] at k
  rw [← len_twist 1 .., e] at a; rw [← gens_twist 1, e, div_eq_inv_mul]; linarith

variable [Countable F.I] (P : F.Polys) (d : Disjoint P.low.sites Λ.sites) (π : ∀ i, LocalRingAtPrime (F.p i)) (A : F.Pt → F.K.Sub Unit) (m M : ℕ) [NeZero M] (n D q : ℕ) (i : ℝ)

def rectangle (w : ℝ) : F.K.Res.Sub (Fin m) := (red ((plane M P d).fst.polys w)).pow _

def windowCond (b : G) (x : Fin (D * q) → F.I → ℕ) (y : Slope F) : F.K.Res.Sub (Fin m) :=
  letI G := meshOf P d π A M n (q : ℝ)⁻¹ b id fun k => .ofNat (x k)
  ((plane M P d).res (G.ev (Fin m) y)).preimage (G.window (Fin (2 * D)) (Fin m) i y)

def share (w : ℝ) (b : G) (t : Finset (Slope F)) (y : Slope F) (x : Fin (D * q) → F.I → ℕ) : ℝ :=
  exc (rectangle P d m M w ⊓ t.inf (windowCond P d π A m M n D q i b x)) (windowCond P d π A m M n D q i b x y)

theorem bdd_excess_ranked {K : Lin} [Ranked K] {Ω : Type*} {ι : Type} [Finite ι] (X Y : Ω → K.Sub ι) : Bdd fun z => exc (X z) (Y z) :=
  .of_le (g := fun _ => rk (⊤ : K.Sub ι)) (fun _ => exc_nonneg ..) fun _ => (excess_le_rk₂ ..).trans (rk_mono le_top)

@[fun_prop] theorem bdd_share {Ω : Type*} (w) (b : Ω → _) (t : Ω → _) (y : Ω → _) (x : Ω → _) : Bdd fun z => share P d π A m M n D q i w (b z) (t z) (y z) (x z) :=
  bdd_excess_ranked ..

variable {π A m D q i} (prime : ∀ᶠ i in F.𝒰, Associated (π i) (F.p i : ℕ)) (off : ∀ z, On (P.low.sites ∪ Λ.sites)ᶜ (A z)) (hD : 0 < D) (hq : 0 < q) (hi : 0 ≤ i)
  (fit : i + m ≤ 2 * D)

include off in
theorem window_off {ρ γ κ μ : Type} [Fintype γ] [Finite κ] [Finite μ] (ε b) (y : ρ → _) (x : γ → _) (r) : On Λ.sitesᶜ ((meshOf P d π A M n ε b y x).window κ μ i r) :=
  On.mono (Mesh.on_window (G := meshOf P d π A M n ε b y x) (r := r) (h := fun _ => off _)) (by sites)

include prime off hD hq hi fit

theorem sum_share_le [NeZero n] (b : G) {U t R₀ R₂ T S : Finset (Slope F)} {x} (hx : Spread U x) (u : (U : Set (Slope F)).Pairwise Slope.Apart) (ht : t ⊆ U) (hR : R₀ ⊆ U)
    (hT : T ⊆ U) (h₂ : R₂ ⊆ R₀) (hS : S ⊆ T) {w ε : ℝ} (z : 0 ≤ w) (l : #S / n + w ≤ #R₂ / n) (l' : (#R₂ / n * M + 2 * D : ℝ) < 1 / 2 * M) (wide : M / n + (q : ℝ)⁻¹ < ε)
    (thin : ε ≤ 2 * D) : ∑ y ∈ S, share P d π A m M n D q i w b t y x ≤ ∑ y ∈ R₀, share P d π A m M n D q i (w + (n : ℝ)⁻¹) b t y x +
      ∑ k, (ε * total Λ (high F M) n (D + 1 + 1) (1 / 2) (fun y => A (cross b y (.ofNat (x k)))) (R₀ ∪ T) -
        (ε * (D + 1) + (q : ℝ)⁻¹) / n * ∑ y ∈ R₂, (1 - rk (A (cross b y (.ofNat (x k)))))) := by
  have pM : (0 : ℝ) < M := mod_cast NeZero.pos M
  have half : (#R₂ / n : ℝ) ≤ 1 / 2 := le_of_mul_le_mul_right (by linarith [D.cast_nonneg (α := ℝ)]) pM
  have o (z) : On Λ.sitesᶜ (A z) := by sites
  have gen (k) := gens_le_total (high F M) n (Θ := D + 1) (B := fun y => A (cross b y (.ofNat (x k)))) (S := R₀ ∪ T) (by positivity) (fun _ => o _)
    (h₂.trans subset_union_left) (u.mono (h₂.trans hR)) half
  have lift {S} (h : S ⊆ U) : ∃ s : Finset U, s.map (.subtype _) = S := ⟨_, subtype_map_of_mem h⟩
  obtain ⟨t, rfl⟩ := lift ht; obtain ⟨R₂, rfl⟩ := lift (h₂.trans hR); obtain ⟨S, rfl⟩ := lift (hS.trans hT)
  obtain ⟨R₀, rfl⟩ := lift hR; obtain ⟨T, rfl⟩ := lift hT
  simp only [sum_map, card_map, ← Finset.map_union, map_subset_map] at *
  let G := meshOf P d π A M n (q : ℝ)⁻¹ b (fun y : U => y.1) fun k => .ofNat (x k)
  have ap {x y : Slope F} (h : x.Apart y) := Component.JetRanks.along h.isUnit
  have : G.Good := ⟨by positivity, Component.JetRanks.along prime, fun a b n => ap (u a.2 b.2 (Subtype.val_injective.ne n)), fun _ _ n => ap (hx.distinct n),
    fun r c => ap (hx.apart c r r.2), fun _ _ => off _⟩
  have mass : Fintype.card (Fin (D * q)) * (q : ℝ)⁻¹ = D := by simp [hq.ne']
  have lt : (D : ℝ) < Nat.card (Fin (2 * D)) := by simpa using lt_two_mul_self (Nat.cast_pos.2 hD)
  have a := G.sum_excess_preimage_le (W := G.window (Fin (2 * D)) (Fin m) i) (t := t) (s := S) (w' := #R₂ / n) (fun _ => window_off P d M n off ..) z l (by linarith)
    (hS.trans subset_union_right) (subset_union_left (s₁ := R₀))
  have c : G.rank (Fin m) (G.window (Fin (2 * D)) (Fin m) i) (#R₂ / n) R₂ ≤ G.rank (Fin m) (G.window (Fin (2 * D)) (Fin m) i) (#R₂ / n) R₀ :=
    excess_mono₃ le_rfl (inf_mono h₂)
  simp only [share, inf_map]
  refine a.trans (sub_le_iff_le_add.2 (le_of_le_of_eq (add_le_add_right ?_ _) (add_assoc ..).symm))
  grw [← c, add_comm]
  refine (G.exceeds (κ := Fin (2 * D)) (Θ := D + 1) (ε' := ε) (v := 1 / 2) (ball 0) (h₂.trans subset_union_left) le_rfl (by simpa) (by simpa) (by positivity)
    (by simpa [div_eq_mul_inv] using l') (by norm_num) ?_).rank_le (k := 0) le_rfl (twist_zero _).le (mass.trans_lt lt) (by rw [mass]; simp) hi (by simpa)
  have col (k) : gens (lat ((plane M P d).fst.polys (1 / 2)) * ball 0) (G.column (ball 0) (D + 1) G.y (R₀ ∪ T) k) ≤ _ := le_of_eq_of_le (by
    simp only [Component.JetRanks.plane_polys M P d one_half_pos.le, mul_ball_eq, twist_zero, Mesh.column, van, inf_map, twist_ball, add_zero]
    exact congrArg _ (inf_congr rfl fun y _ => congrArg (fun X => ball _ ⊔ sub (X ⊔ _)) ((Component.JetRanks.plane_zeros M P d y.1.num n).trans (zeros_num ..)))) (gen k)
  have : 0 ≤ ε := le_trans (by positivity) wide.le
  grw [sum_le_sum fun k _ => col k]
  simp only [fun r => (G.disc r).rankModulo_top_rel_eq_sum_corank (mass.trans_lt lt).le, sum_sub_distrib (s := univ) (f := fun _ => _ * _), ← mul_sum]
  rw [sum_comm (s := R₂), sum_sub_distrib, ← mul_sum]
  simp only [G, meshOf, Function.Embedding.coe_subtype]; ring_nf; rfl

omit [NeZero M] in
theorem MixedOn.carry (mixed : MixedOn Λ A σ) (k : IsKernel A) (hσ : σ ∈ Set.Icc 0 1) (rank : (F.w fun z => |1 - rk (A z) - σ|) = 0) {v δ : ℝ} (hv : 0 ≤ v) (hδ : 0 < δ) :
    ∀ᶠ M : ℕ in atTop, ∀ [NeZero M], ∀ᶠ u : ℕ in atTop, ∃ e, Small δ e ∧ ∀ (l : Lattices.Lat) (T : Finset G), (∀ g ∈ T, ↑g = l ∧ Usual g) → #T = M * u →
      Set.InjOn rowOf T → ∀ {j} (t : Fin j → _), Spread (rowsOf T) t →
        ∑ g ∈ T, F.slope.pow _ (share P d π A m M (2 * (M * u)) D q i (v / M) (basis l) (sampled t) (.ofRat (rowOf g))) ≤
          4 * (M * u) * (F.slope fun y => F.slope.pow _ (share P d π A m M (2 * (M * u)) D q i (v / M + (↑(2 * (M * u)))⁻¹) (basis l) (sampled t) (.ofNat y))) +
            (∑ g ∈ T, e g) / (M * u) := by
  have pD : (1 : ℝ) ≤ D := mod_cast hD
  have pq : (1 : ℝ) ≤ q := mod_cast hq
  obtain ⟨η, ⟨hη, one⟩, small⟩ : ∃ η ∈ Set.Ioo (0 : ℝ) (1 / 8), 12 * D * (D + 2) * η < δ :=
    ((eventually_mem_set.2 (Ioo_mem_nhdsGT (by norm_num))).and (nhdsWithin_le_nhds ((continuous_const_mul _).tendsto' 0 0 (by simp) |>.eventually_lt_const hδ))).exists
  obtain ⟨r, hr⟩ : ∃ r : F.K.Sub Unit → ℝ, r = fun B => |1 - rk B - σ| := ⟨_, rfl⟩
  have br : Bdd r := ⟨1, fun B => by have := rk_nonneg B; have := rk_le_one B; grind⟩
  have sr : Small η fun g => meanAt A r (basis g) := k.small_meanAt (LipschitzWith.of_le_add fun B C => by
    have := rk_le_rk_add_excess B C; have := rk_le_rk_add_excess C B; have := excess_le_dist₂ B C; have := dist_comm B C ▸ excess_le_dist₂ C B; grind).uniformContinuous br
      (by simp [hr]) (by simpa [hr, rank])
  filter_upwards [mixed (D + 1 + 1) (by positivity) η hη, (tendsto_const_div_atTop_nhds_zero_nat (2 * D + 1 : ℝ)).eventually_le_const hη,
    (tendsto_const_div_atTop_nhds_zero_nat (v + 1)).eventually_le_const hη] with M mixed l₁ l₂ _
  filter_upwards [(tendsto_id.const_mul_atTop' (NeZero.pos M)).eventually mixed, eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).eventually_lt_const (u := η / q) (by positivity)] with u ⟨e, se, he⟩ hu l₃
  have pM : (0 : ℝ) < M := mod_cast NeZero.pos M
  have pu : (1 : ℝ) ≤ u := mod_cast hu
  refine ⟨_, (((se.add sr).add (.const hη.le)).const_mul (c := 4 * D * (D + 2)) (by positivity)).mono (by linarith), fun l T uT cT inj j t ht => ?_⟩
  replace he := he l T uT cT inj
  simp only [id] at he
  obtain ⟨c, hc⟩ : ∃ c, M * u = 2 * (2 * D + 1) * u + c := Nat.exists_eq_add_of_le (Nat.mul_le_mul_right _ (by
    rw [← Nat.cast_le (α := ℝ)]; push_cast; have := l₁.trans one.le; field_simp at this; linarith))
  have ec : (c : ℝ) = (1 / 2 - (2 * D + 1) / M) * (2 * (M * u)) := by
    have := congrArg (Nat.cast (R := ℝ)) hc; push_cast at this; field_simp; linarith
  have le : c ≤ 2 * (M * u) := by omega
  have : NeZero (2 * (M * u)) := ⟨by have := NeZero.pos M; positivity⟩
  have inj : Set.InjOn (fun g => Slope.ofRat (F := F) (rowOf g)) T := fun _ a _ b e => inj a b (not_not.1 fun n => (Slope.apart_ofRat n).ne e)
  have key (S) (s : S ⊆ T) (cS : 2 * #S ≤ M * u + 1) := (F.slope.pow (2 * (M * u))).mono_ae <| (ae_spread (sampled t ∪ rowsOf T) _).mono fun y hy =>
    (F.slope.pow (D * q)).mono_ae <| (ae_spread (sampled y ∪ (sampled t ∪ rowsOf T)) _).mono fun x hx =>
      show ∑ g ∈ S, share P d π A m M (2 * (M * u)) D q i (v / M) (basis l) (sampled t) (.ofRat (rowOf g)) x ≤
        ∑ a, share P d π A m M (2 * (M * u)) D q i (v / M + (↑(2 * (M * u)))⁻¹) (basis l) (sampled t) (.ofNat (y a)) x +
          ∑ k, ((1 + η) / q * total Λ (high F M) (2 * (M * u)) (D + 1 + 1) (1 / 2) (fun y => A (cross (basis l) y (.ofNat (x k)))) (sampled y ∪ rowsOf T) -
            (D + 2) / q / ↑(2 * (M * u)) * ∑ a : Fin c, (σ - r (A (cross (basis l) (.ofNat (y (a.castLE le))) (.ofNat (x k)))))) by
      have hy' := hy.comp (Fin.castLE_injective le)
      have := sum_share_le P d M (2 * (M * u)) prime off hD hq hi fit (basis l) (t := sampled t) (T := rowsOf T) (R₂ := sampled fun a : Fin c => y (a.castLE le))
        (w := v / M) (ε := (1 + η) / q) hx (hy.union subset_rfl (ht.union subset_rfl (pairwise_ofRat ..))) (subset_union_left.trans subset_union_right) subset_union_left
        (subset_union_right.trans subset_union_right) (by simp [subset_iff]) (image_subset_image s) (by positivity) ?_ ?_ ?_ ?_
      · simp only [sum_image (inj.mono s), hy.sum, hy'.sum] at this
        refine this.trans (add_le_add_right (sum_le_sum fun k _ => sub_le_sub_left (mul_le_mul_of_nonneg (by gcongr; field_simp; nlinarith)
          (sum_le_sum fun a _ => by grind only [abs, max_def]) (by positivity) (sum_nonneg fun _ _ => sub_nonneg.2 (rk_le_one _))) _) _)
      · have : (#S : ℝ) ≤ (M + 1) * u / 2 := by have := Nat.cast_le (α := ℝ) |>.2 cS; push_cast at this; linarith
        have a := l₁.trans one.le; have b := l₂.trans one.le
        grw [card_image_le, this, hy'.card, ec]; push_cast; field_simp at a b ⊢; linarith
      · rw [hy'.card, ec]; push_cast; field_simp; linarith
      · push_cast; field_simp at l₃ ⊢; linarith
      · grw [← pq]; linarith
  obtain ⟨S, s, cS⟩ := exists_subset_card_eq (Nat.div_le_self #T 2)
  have := add_le_add (key _ (sdiff_subset (t := S)) (by rw [card_sdiff_of_subset s]; omega)) (key S s (by omega))
  have e₁ (R) (a : Fin (D * q)) := F.slope.pow_eval (fun x => total Λ (high F M) (2 * (M * u)) (D + 1 + 1) (1 / 2) (fun y => A (cross (basis l) y (.ofNat x))) R) a
  have e₂ (y) (a : Fin (D * q)) := F.slope.pow_eval (fun x => r (A (cross (basis l) y (.ofNat x)))) a
  have e₃ (a : Fin (2 * (M * u))) : _ = meanAt A r (basis l) := F.slope.pow_eval (fun y => F.slope fun x => r (A (cross (basis l) (.ofNat y) (.ofNat x)))) a
  have e₄ (w) (a : Fin (2 * (M * u))) := F.slope.pow_eval (fun y => F.slope.pow _ (share P d π A m M (2 * (M * u)) D q i w (basis l) (sampled t) (.ofNat y))) a
  simp only [Weight.const, Weight.IsMean.mass_eq, one_mul, Weight.map_add, Weight.map_sub, Weight.map_sum, Weight.const_mul, e₁, e₂, e₃, e₄, sum_sdiff s, ← two_mul] at this
  grw [this, he, sum_congr (f := fun g => _ * (e g + _ + η)) rfl fun g i => by rw [(uT g i).1]]
  have z₁ := sum_nonneg (s := T) fun g _ => se.nonneg g
  have z₂ : 0 ≤ meanAt A r (basis l) := by simpa using sr.nonneg (basis l)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, cT, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, ec]
  have num {E V t : ℝ} (a : 0 ≤ E) (b : 0 ≤ V) (z : 0 ≤ t) (l : t ≤ η) : (1 + η) * (σ * (D + 2) / 2 + E) - (D + 2) * (1 / 2 - t) * (σ - V) ≤ 2 * (D + 2) * (E + V + η) := by
    have : (1 + η) * σ / 2 - (1 / 2 - t) * (σ - V) ≤ 2 * (V + η) := by nlinarith [hσ.1, hσ.2]
    nlinarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ D + 2 by positivity)]
  have := mul_le_mul_of_nonneg_left (num (E := (∑ g ∈ T, e g) / (M * u)) (by positivity) z₂ (by positivity) l₁) (show (0 : ℝ) ≤ 2 * D by positivity)
  rw [← sub_nonpos] at this ⊢
  convert this using 1; field_simp; ring

end RankTwoForms.Integers.Dense
