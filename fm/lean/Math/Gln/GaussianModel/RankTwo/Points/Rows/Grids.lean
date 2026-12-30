import Gln.GaussianModel.RankTwo.MainComponent.Grid.Defs
import Gln.GaussianModel.RankTwo.Points.Balance.NewtonInterpolation
import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic

noncomputable section
namespace RankTwoForms.Component.Grids
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Points Points.Balance
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w g : Weight P} {G : Grids K w} {A : P → K.Sub Unit} {N : K.Sub Unit} {Y Z : K.Mod Unit}
  {Θ η k u d b : ℝ}

def Gauss.Bezout (Γ : G.Gauss g) (A : P → K.Sub Unit) (d : ℝ) : Prop :=
  ∀ Θ > 0, ∀ η > 0, ∀ k ≥ 0, ∀ Y ≤ ball 0, ∀ Z ≤ ball 0, twist k Y ≤ Z → ∀ᶠ C in G.filter, ∀ r,
    (G.mean fun ω => (C.len Y (Z ⊔ C.van A ω {r} univ Θ) - Θ * len Y (Z ⊔ sub (A (Γ.pt C ω r))))⁺) ≤ k * d + η

namespace OnRows
variable (C : Grid K P G.Ω) (r : C.ρ)

abbrev net (ω : G.Ω) : Net K P := ⟨C.ρ, C.γ, C.sites, C.μ, C.pos, C.cone ω, C.pt ω⟩

def meanLen (A : P → K.Sub Unit) (Y Z : K.Mod Unit) : ℝ := G.mean fun ω => C.len Y ((net C ω).row A Z r univ)

theorem van_eq (ω) : C.van A ω {r} univ Θ = (net C ω).row A (ball Θ) r univ := by
  rw [Grid.van, Cone.van, inf_singleton]; exact inf_congr rfl fun _ _ => by rw [Net.cell, Hom.map_sup]; dsimp; ac_rfl

theorem bdd_len {Ω : Type} {V : Ω → K.Mod Unit} (v : Y ≲ Z) (h : ∀ ω, Z ≤ V ω) : Bdd fun ω => len Y (V ω) :=
  .of_le (g := fun _ => len Y Z) (fun _ => len_nonneg ..) fun ω => len_mono_right _ (h ω) v

theorem bdd_row (v : Y ≲ Z) : Bdd fun ω => C.len Y ((net C ω).row A Z r univ) := (Bdd.const _).mul (bdd_len v fun _ => Net.le_row ..)

theorem meanLen_twist (u) (v : Y ≲ Z := by within) : meanLen C r A (twist u Y) (twist u Z) = meanLen C r A Y Z :=
  G.mean.congr fun ω => (net C ω).rowLen_twist u v

theorem meanLen_self : meanLen C r A Y Y = 0 := by simp [meanLen, Grid.len, len_of_le (Net.le_row ..)]

variable (G) in
theorem lies (Y : K.Mod Unit) : ∀ᶠ C in G.filter, Lies C.sitesᶜ Y := let ⟨_, s, h⟩ := exists_lies Y; (G.off s).mono fun _ => Lies.compl h

variable (G A) in
theorem on [h : HasLim A] : ∀ᶠ C in G.filter, ∀ z, On C.sitesᶜ (A z) := let ⟨_, s, h⟩ := h.out; (G.off s).mono fun _ d z => On.compl (h z) d

theorem inf_van (n : Lies C.sitesᶜ (lat N)) (a : ∀ z, On C.sitesᶜ (A z)) (le : ∀ z, A z ≤ N) (ω) :
    lat N ⊓ C.van A ω {r} univ Θ = lat N ⊓ (net C ω).row A (twist Θ (lat N)) r univ := by
  have l : twist Θ (lat N) ≤ ball Θ := by simp [twist_lat]
  rw [van_eq]
  refine le_antisymm (le_inf inf_le_left (Finset.le_inf fun c m => (inf_le_inf_left _ (inf_le m)).trans ?_)) (inf_le_inf_left _ (Net.row_mono _ l le_rfl))
  have a := a (C.pt ω r c)
  have e {Z} (z : Lies C.sitesᶜ Z) (v : lat N ≲ Z) : len (lat N) ((net C ω).cell A Z r c) = C.μ * len (lat N) (sub N ⊓ Z ⊔ sub (A (C.pt ω r c))) := by
    rw [Net.cell, len_sup_jets ((C.cone ω).on_ker r c) n (Class.sup _ z (lies_sub.2 a)) (by within), Cone.exc_ker,
      inf_sup_assoc_of_le _ (sub_le_sub_iff_le.2 (le _)), inf_comm, len_inf_of_le (lat_le_sub N)]
  have v : lat N ≲ (net C ω).cell A (twist Θ (lat N)) r c := ⟨_, Net.le_cell ..⟩
  have := len_eq_of_le_right (lat N) (Y := (net C ω).cell A (ball Θ) r c) (by unfold Net.cell; grw [l]) v
  rw [e (lies_twist.2 n) (by within), e (by simp) (by within), twist_lat, inf_left_idem, ← twist_lat] at this
  exact le_of_len (by within) (by linarith)

variable [HasLim A]

variable (G A) in
theorem newton (l : Z ≤ Y) (v : Y ≲ Z) (p : 0 ≤ u) (o : 0 < η) :
    ∀ᶠ C in G.filter, ∀ r, meanLen C r A Y (twist u Y) + u * w (gap A Y Z) ≤ meanLen C r A Y (twist u Z) + η := by
  obtain ⟨δ, e, small⟩ := exists_pos_mul_lt o (w (gap A Y Z))
  have b : Bdd (gap A Y Z) := bdd_len v fun _ => le_sup_left
  filter_upwards [G.law, G.fine e, G.long u, on G A, lies G Y, lies G Z] with C law fine long a y z r
  obtain ⟨t, -, c⟩ := exists_subset_card_eq (s := univ (α := C.γ)) (n := ⌊u / C.γ.ε⌋₊) (Nat.floor_le_of_le ((div_le_iff₀ C.γ.pos).2 long.2))
  have m : C.γ.mass t ≤ u := (le_div_iff₀ C.γ.pos).1 (c ▸ Nat.floor_le (div_nonneg p C.γ.pos.le))
  have m' : u < (#t + 1) * C.γ.ε := (div_lt_iff₀ C.γ.pos).1 (c ▸ Nat.lt_floor_add_one _)
  have e : gap A (twist u Y) (twist u Z) = gap A Y Z := funext fun z => by simpa [gap] using len_twist u Y (Z ⊔ sub (A z))
  have := G.mean.mono (f := fun ω => C.len Y ((net C ω).row A (twist u Y) r univ) + C.γ.ε * ∑ c ∈ t, gap A Y Z (C.pt ω r c))
    (fun ω => e ▸ le_of_add_le_of_nonneg_left ((net C ω).newton (r := r) a (subset_univ t) m le_rfl (twist_le_twist_iff.2 l) y (lies_twist.2 z))
      (Net.rowLen_nonneg ..)) ((bdd_row C r (by within)).add (by fun_prop)) (bdd_row C r (Y := Y) (Z := twist u Z) (by within))
  simp only [Weight.map_add, Weight.const_mul, Weight.map_sum, law _ _ _ b, sum_const, nsmul_eq_mul] at this
  have pos := w.nonneg (f := gap A Y Z) fun _ => len_nonneg ..
  change meanLen C r A Y (twist u Y) + _ ≤ meanLen C r A Y (twist u Z) at this
  nlinarith [fine.2]

variable (G A) in
theorem le_meanLen (y : Y ≤ ball 0) (p : 0 ≤ u) (o : 0 < η) : ∀ᶠ C in G.filter, ∀ r, w.share A (span Y) * u ^ 2 / 2 ≤ meanLen C r A Y (twist u Y) + η := by
  have main {δ} (p : 0 ≤ δ) (n : ℕ) : ∀ η > 0, ∀ᶠ C in G.filter, ∀ r,
      w.share A (span Y) * (n * δ) * (n * δ - δ) / 2 ≤ meanLen C r A Y (twist (n * δ) Y) + η := by
    induction n with
    | zero => simp +contextual [twist_zero, meanLen_self, le_of_lt]
    | succ n h =>
      intro η o
      filter_upwards [h _ (half_pos o), newton G A (twist_le Y p) (by within) (u := n * δ) (by positivity) (half_pos o)] with C h k r
      have e (z) : gap A Y (twist δ Y) z = δ * exc (span Y) (A z) := by
        rw [← fibreRank_sup_sub .., ← len_twist_eq_fibreRank _ p, Hom.map_sup, twist_sub, len_sup_of_le le_sup_right, gap]
      have k := k r
      rw [w.congr e, w.const_mul, ← Weight.share, twist_twist] at k
      rw [Nat.cast_succ, add_one_mul]; linarith [h r]
  obtain ⟨n, z, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (w.share A (span Y) * u * u)).eventually_le_const o)).exists
  filter_upwards [main (div_nonneg p n.cast_nonneg) n _ (half_pos o)] with C h r
  rw [mul_div_cancel₀ _ (by positivity)] at h
  linear_combination h r + l / 2

end OnRows

open OnRows

namespace Gauss.Bezout
variable {Γ : G.Gauss g} (h : Γ.Bezout A d) [HasLim A] (le : ∀ z, A z ≤ N)
include h le

theorem meanLen_le (y : Y ≤ lat N) (z : Z ≤ Y) (hk : 0 ≤ k) (kill : twist k Y ≤ Z) {X} (x : twist Θ (lat N) ≤ X) (p : 0 < Θ) (o : 0 < η) :
    ∀ᶠ C in G.filter, ∀ r, meanLen C r A Y X ≤ meanLen C r A Z X + Θ * g (gap A Y Z) + k * d + η := by
  have y' := y.trans (lat_le_ball N)
  have b : Bdd (gap A Y Z) := bdd_len ⟨k, kill⟩ fun _ => le_sup_left
  filter_upwards [h Θ p η o k hk Y y' Z (z.trans y') kill, Γ.law, on G A, lies G (lat N)] with C h law a n r
  have b₁ := bdd_row (A := A) (Y := Y) (Z := X) C r (by within); have b₂ := bdd_row (A := A) (Y := Z) (Z := X) C r (by within)
  have := (G.mean.mono (f := fun ω => C.len Y ((net C ω).row A X r univ) - C.len Z ((net C ω).row A X r univ) - Θ * gap A Y Z (Γ.pt C ω r))
    (fun ω => le_trans (sub_le_sub_right ?_ _) (le_posPart _)) ((b₁.sub b₂).sub (by fun_prop))
    (((Bdd.const _).mul (bdd_len ⟨k, kill⟩ fun _ => le_sup_left)).sub ((Bdd.const Θ).mul (b.comp (Γ.pt C · r)))).posPart).trans (h r)
  · simp only [Weight.map_sub, Weight.const_mul, law r _ b] at this; unfold meanLen; linarith
  have v := (net C ω).le_row A X r univ
  simp only [Grid.len, ← mul_sub]
  rw [len_eq_of_le_left z _, add_sub_cancel_right, ← len_inf_of_le (Z := Z ⊔ C.van ..) y, sup_inf_assoc_of_le _ (z.trans y), inf_comm, inf_van C r n a le]
  exact mul_le_mul_of_nonneg_left (len_mono_right _ (sup_le_sup_left (inf_le_of_right_le (Net.row_mono _ x le_rfl)) _) ⟨k, le_sup_of_le_left kill⟩)
    (net C ω).unit_pos.le

omit h le [HasLim A] in
theorem gap_lat (p : 0 ≤ k) : gap A (lat N) (twist k (lat N)) = fun z => k * exc N (A z) := funext fun z => by
  rw [← lat_sup_sub, ← len_twist_eq_fibreRank _ p, Hom.map_sup, twist_sub, len_sup_of_le le_sup_right, gap]

theorem meanLen_lat (p : 0 ≤ Θ) (o : 0 < η) : ∀ᶠ C in G.filter, ∀ r, meanLen C r A (lat N) (twist Θ (lat N)) ≤ g.share A N * Θ ^ 2 / 2 + d * Θ + η := by
  obtain rfl | p := p.eq_or_lt
  · simp [twist_zero, meanLen_self, o.le]
  have main {δ} (p : 0 < δ) (n : ℕ) : ∀ η > 0, ∀ᶠ C in G.filter, ∀ r,
      meanLen C r A (lat N) (twist (n * δ) (lat N)) ≤ g.share A N * (n * δ) * (n * δ + δ) / 2 + d * (n * δ) + η := by
    induction n with
    | zero => simp +contextual [twist_zero, meanLen_self, le_of_lt]
    | succ n k =>
      intro η o
      filter_upwards [k _ (half_pos o), h.meanLen_le le le_rfl (twist_le _ p.le) p.le le_rfl (twist_twist δ (n * δ) _).ge (by positivity) (half_pos o)] with C h k r
      have k := k r
      rw [meanLen_twist .., gap_lat p.le, g.const_mul, ← Weight.share, twist_twist] at k
      rw [Nat.cast_succ, add_one_mul, add_comm _ δ]; linarith [h r]
  obtain ⟨n, z, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (g.share A N * Θ * Θ)).eventually_le_const o)).exists
  filter_upwards [main (div_pos p (Nat.cast_pos.2 z)) n _ (half_pos o)] with C h r
  rw [mul_div_cancel₀ _ (by positivity)] at h
  linear_combination h r + l / 2

theorem jensen (y : Y ≤ lat N) (z : Z ≤ Y) (hk : 0 ≤ k) (kill : twist k (lat N) ≤ Z) (p : 0 < u) (o : 0 < η) : ∀ᶠ C in G.filter, ∀ r,
    meanLen C r A Y (twist u Y) + u * w (gap A Y Z) ≤ meanLen C r A Z (twist u Z) + (u + k) * g (gap A Y Z) + k * d + η := by
  filter_upwards [newton G A z (by within) p.le (half_pos o), h.meanLen_le le y z hk (((twist k).mono y).trans kill)
    ((twist_twist u k _).ge.trans ((twist u).mono kill)) (by positivity) (half_pos o)] with C a b r
  linarith [a r, b r]

theorem gap_le (rank : g.share A N ≤ w.share A N) (y : Y ≤ lat N) (hk : 0 ≤ k) (kill : twist k (lat N) ≤ Y) :
    w (gap A Y (twist k (lat N))) ≤ g (gap A Y (twist k (lat N))) + d := by
  have s : span Y = N := (span_le_iff.2 (y.trans (lat_le_sub N))).antisymm (by simpa using span.mono kill)
  refine ge_of_tendsto (x := atTop) (by simpa using (tendsto_id.const_div_atTop (k * g (gap A Y (twist k (lat N))) + k * d + 3)).const_add (g (gap A Y (twist k (lat N))) + d))
    ((eventually_gt_atTop (0 : ℝ)).mono fun u p => ?_)
  obtain ⟨C, a, b, c, n, -⟩ := ((h.jensen le y kill hk le_rfl p one_pos).and ((h.meanLen_lat le p.le one_pos).and
    ((le_meanLen G A (y.trans (lat_le_ball N)) p.le one_pos).and (G.long 1)))).exists
  obtain ⟨r, -⟩ : (univ : Finset C.ρ).Nonempty := nonempty_of_ne_empty fun e => by norm_num [e, Axis.mass] at n
  have a := a r; have c := s ▸ c r
  rw [twist_comm, meanLen_twist ..] at a
  field_simp; nlinarith [b r]

end Gauss.Bezout

namespace Gauss.Bezout
variable {Γ : G.Gauss g} {X : Samp K P} (h : Γ.Bezout X.kernel (w X.rank * b)) (rank : g X.rank = w X.rank)
include h rank

theorem rowBound : G.RowBound X b := fun Θ p η o => by
  filter_upwards [h.meanLen_lat X.kernel_le p o, on G X.kernel, lies G (lat X.source)] with C h a n r
  refine (G.mean.congr fun ω => congrArg _ (len_congr_right (inf_van C r n a X.kernel_le ω))).trans_le ((h r).trans ?_)
  rw [show g.share X.kernel X.source = _ from rank]; linarith

theorem sees : Γ.Sees X b := fun k hk Θ p η o Y y => by
  have r₀ := w.nonneg (f := X.rank) (fun _ => exc_nonneg ..) (.exc ..)
  have n := lat_le_ball X.source; have z := (twist_le _ hk).trans n
  have d₀ : 0 ≤ w X.rank * b := le_of_forall_pos_le_add fun η o => by
    obtain ⟨C, h, n, -⟩ := ((h 1 one_pos η o 1 zero_le_one ⊥ bot_le ⊥ bot_le (by simp)).and (G.long 1)).exists
    obtain ⟨r, -⟩ : (univ : Finset C.ρ).Nonempty := nonempty_of_ne_empty fun e => by norm_num [e, Axis.mass] at n
    simpa [Grid.len] using h r
  obtain rfl | p := p.eq_or_lt
  · refine .of_forall fun C r => ?_
    simp [Grid.len, van_eq, len_of_le (le_sup_of_le_right ((y.trans n).trans (Net.le_row ..)))]
    nlinarith [mul_nonneg hk d₀, mul_nonneg r₀ (sq_nonneg k)]
  have o' : 0 < η / 4 := by positivity
  have low : ∀ᶠ C in G.filter, ∀ r, (Θ - k) * (k * w X.rank) ≤
      (G.mean fun ω => C.len (lat X.source) (twist k (lat X.source) ⊔ C.van X.kernel ω {r} univ Θ)) + η / 4 := by
    obtain l | l := le_total (Θ - k) 0
    · exact .of_forall fun C r => (mul_nonpos_of_nonpos_of_nonneg l (by positivity)).trans (add_nonneg (G.mean.nonneg
        (fun ω => mul_nonneg (net C ω).unit_pos.le (len_nonneg ..)) ((Bdd.const _).mul (bdd_len (within_twist k _) fun _ => le_sup_left))) o'.le)
    filter_upwards [newton G X.kernel (twist_le (lat X.source) hk) (by within) l o', on G X.kernel, lies G (lat X.source)] with C h a n r
    have e (ω) : C.len (lat X.source) (twist k (lat X.source) ⊔ C.van X.kernel ω {r} univ Θ) =
        C.len (lat X.source) ((net C ω).row X.kernel (twist Θ (lat X.source)) r univ) -
        C.len (twist k (lat X.source)) ((net C ω).row X.kernel (twist Θ (lat X.source)) r univ) := by
      have v := (net C ω).le_row X.kernel (twist Θ (lat X.source)) r univ
      simp only [Grid.len, ← mul_sub]
      rw [len_eq_of_le_left (twist_le _ hk) (Net.row ..), add_sub_cancel_right]
      exact congrArg _ (len_congr_right (by simp only [sup_comm (twist k _), ← inf_sup_assoc_of_le _ (twist_le (lat X.source) hk), inf_van C r n a X.kernel_le]))
    have h := h r
    rw [← meanLen_twist C r k (Z := twist (Θ - k) (lat _)), gap_lat hk, w.const_mul] at h
    simp only [twist_twist, add_sub_cancel, sub_add_cancel, meanLen] at h
    simp only [e, Weight.map_sub]; unfold Samp.rank; linarith
  have k₁ := (twist k).mono y
  filter_upwards [h Θ p _ o' k hk Y (y.trans n) _ z k₁, h Θ p _ o' k hk _ n _ (sup_le (y.trans n) z) le_sup_right, low, Γ.law] with C h₁ h₂ low law r
  let f (Y Z : K.Mod Unit) (ω) := C.len Y (Z ⊔ C.van X.kernel ω {r} univ Θ) - Θ * len Y (Z ⊔ sub (X.kernel (Γ.pt C ω r)))
  have bdd {Y Z} (v : twist k Y ≤ Z) : Bdd (f Y Z) :=
    ((Bdd.const _).mul (bdd_len ⟨k, v⟩ fun _ => le_sup_left)).sub ((Bdd.const _).mul (bdd_len ⟨k, v⟩ fun _ => le_sup_left))
  refine (G.mean.mono (fun ω => ?_) (bdd k₁).abs ((((Bdd.const 2).mul (bdd k₁).posPart).add (bdd (Y := lat X.source) (le_sup_right (a := Y))).posPart).sub
    (bdd (Y := lat X.source) le_rfl))).trans ?_
  · have : f (lat X.source) (twist k (lat X.source)) ω = f (lat X.source) (Y ⊔ twist k (lat X.source)) ω + f Y (twist k (lat X.source)) ω := by
      simp only [f, Grid.len, sup_assoc, len_eq_of_le_left y (twist k (lat X.source) ⊔ _) ⟨k, le_sup_left⟩]; ring
    simp only [this, posPart_def]; generalize f Y _ ω = a, f _ _ ω = b; clear * -; grind
  have e := law r (gap X.kernel (lat X.source) (twist k (lat X.source))) (bdd_len (within_twist k _) fun _ => le_sup_left)
  conv_rhs at e => rw [gap_lat hk, g.const_mul]; change k * g X.rank; rw [rank]
  simp only [gap] at e
  simp only [f, Weight.map_sub, Weight.map_add, Weight.const_mul, e]
  nlinarith [h₁ r, h₂ r, low r, mul_nonneg hk d₀, mul_nonneg r₀ (sq_nonneg k)]

end Gauss.Bezout
end RankTwoForms.Component.Grids
