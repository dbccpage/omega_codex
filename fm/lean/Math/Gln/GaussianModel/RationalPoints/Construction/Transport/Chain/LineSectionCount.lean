import Gln.GaussianModel.RationalPoints.Construction.Transport.Chain.SurfaceSections
import Gln.GaussianModel.RationalPoints.Construction.Family.Slopes

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Matrix Lin.Sub LineBundle Fam
open Finset hiding pi
variable {k : Type} [Field k] [Ground k] [Uncountable k] {L : Lin} [Module k L.M] [Linear k L] [Ranked L] [Complete L] {ι J : Type} [Finite ι]
  [Finite J] {Y Y' : (Fam (J → M k) L).Sub ι} {v : J → ℤ} {g δ ε K : ℝ} {φ : ℝ → ℝ}

abbrev polar (v : J → ℤ) (Y Y' : (Fam (J → M k) L).Sub ι) (a : ℕ) (Q : Finset (M k)) := Γ v (Net.basis k a) Y' ⊓ Fam.cut v (Net.basis k a) Q Y

theorem polar_inf {a Q Z} (d : Disjoint Q Z) : polar v Y Y' a Q ⊓ Fam.cut v (Net.basis k a) Z Y = polar v Y Y' a (Q.disjUnion Z d) := by
  ext; simp only [Lin.Sub.mem_inf, Curve.mem_cut, mem_disjUnion, or_imp, forall_and, and_assoc]

theorem polar_mem {P : Class L} [P.HasScalars k] (closed : P.Closed) (y : P.fam _ Y) (y' : P.fam _ Y') (a Q) : P.fam _ (polar v Y Y' a Q) :=
  Class.inf _ (Γ_mem _ _ (inSystem_sec _) closed y') (Class.finsetInf _ fun _ _ => Class.kcomap _ (pull_mem y ..))

theorem le_rk_polar (le : Y ≤ Y') (y : Fam.Fin v Y) (y' : Fam.Fin v Y') (pos : 0 < ε) : ∀ᶠ a : ℕ in atTop, ∀ Q,
    (a - #Q) * (rk Y' - rk Y) + (Fam.deg v Y' - Fam.deg v Y) - ε ≤ rk (polar v Y Y' a Q) - count v Y a := by
  filter_upwards [((tendsto_count y').sub (tendsto_count y)).eventually_const_le (sub_lt_self _ pos), eventually_gt_atTop 0] with a h p Q
  linarith [le_rk_cut (t := v) (w := Net.basis k a) (by simpa using isBasis_sec (.single (0 : M k) a)) p le Q]

theorem Counted.rk_le {Y₀} (h : Counted v Y Y' g φ) (low : Y₀ ≤ Y) (le : Y ≤ Y') {β : Type} [Finite β] {w : β → M k → k} {a} (b : IsBasis w a) {Q Z} (d : Disjoint Q Z) :
    rk (Γ v w Y' ⊓ Fam.cut v w Q Y₀ ⊓ Fam.cut v w Z Y) - rk (Γ v w Y ⊓ Fam.cut v w Q Y₀) ≤ (rk Y' - rk Y) * max (a - (#Q + #Z) + g) 0 + φ (a - (#Q + #Z) + g) := by
  have := h b (disjUnion _ _ d)
  rw [card_disjUnion, Nat.cast_add, ← sub_le_iff_le_add', ← excess_of_ge₂ (Γ_le_inf b.inSystem le ..)] at this
  refine le_trans ?_ ((excess_mono₃ (a := Γ v w Y' ⊓ Fam.cut v w Q Y₀ ⊓ Fam.cut v w Z Y) (fun x o => ?_) le_rfl).trans this)
  · rw [excess_eq_rank_sub_rank_inf₂]; exact sub_le_sub_left (rk_mono (le_inf inf_le_right (inf_le_left.trans (inf_le_left.trans inf_le_right)))) _
  · simp only [Lin.Sub.mem_inf, Curve.mem_cut, mem_disjUnion] at o ⊢
    exact ⟨o.1.1, fun u c => c.elim (fun c => (shift v u).mono low (o.1.2 u c)) (o.2 u)⟩

theorem polar_mono (Y₀) (le : Y ≤ Y') (a Q) : polar v Y₀ Y a Q ≤ polar v Y₀ Y' a Q := inf_le_inf_right _ ((Γ_le_inf (inSystem_sec _) le _ ∅).trans inf_le_left)

variable [CharZero k] (A : Matrix J (Fin 2) ℤ) (t : Fin 2 → ℤ)

omit [Uncountable k] in
theorem eventually_poles (e : ℤ) : ∀ᶠ a : ℕ in atTop, ∃ Q : Finset (M k), ↑Q ⊆ poles k ∧ (a : ℤ) = e + #Q :=
  (eventually_ge_atTop e.toNat).mono fun a l => (exists_poles (a - e).toNat).imp fun _ h => ⟨h.1, by omega⟩

theorem Counted.many (h : Counted (A *ᵥ t) Y Y' g φ) (bound : ∀ y, φ y ≤ δ) (le : Y ≤ Y') (y : Fam.Fin (A *ᵥ t) Y) (y' : Fam.Fin (A *ᵥ t) Y')
    (mean : Fam.deg (A *ᵥ t) Y' - Fam.deg (A *ᵥ t) Y = g * (rk Y' - rk Y)) {D : Adding L} [D.Fin.HasScalars k] (fin : D.Fin.fam _ Y)
    (fin' : ∀ a Q, D.Fin.fam _ (polar (A *ᵥ t) Y Y' a Q))
    (super : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {N N'}, D.Fin N → D.Fin N' → D.deg N + D.deg N' ≤ D.deg (N ⊓ N'.scalarComap f) + D.deg (N.scalarMap₂ f ⊔ N'))
    (height : ∃ᶠ a : ℕ in atTop, ∀ Q S, 1 ≤ a - #Q + g → a - #S + g ≤ -1 →
      ∀ᶠ p in general _, D.deg ((polar (A *ᵥ t) Y Y' a S).fibre p) - D.deg ((polar (A *ᵥ t) Y Y' a Q).fibre p) ≤ K)
    {twist} {d : ℤ} (deg : ∀ ω, (onLine ω t twist).deg = d) (near : d + g ∈ Set.Icc (-32) 0) (pos : 0 < ε) :
    ∀ᶠ p in general _, (Fibres.of A p Y Y' twist).Many t (rk Y' - rk Y) (34 * (rk Y' - rk Y) + δ + ε) D K := by
  choose a height large Q pole width using fun e => (height.and_eventually ((le_rk_polar le y y' pos).and (eventually_poles (k := k) (e + d - 2)))).exists
  let H e := polar (A *ᵥ t) Y Y' (a e) (Q e)
  filter_upwards [eventually_countable_forall.2 fun e => valued_values A t (mem_std (a e)) (pole e) le inf_le_left inf_le_right (fin' (a e) (Q e)) fin,
    eventually_countable_forall.2 fun e => exc_fibre_values_eq_exc_cut A t (Net.basis k (a e)) Y (H e), general_place A fin,
    general_place A (eventually_countable_forall.2 fun e => fin' (a e) (Q e)),
    general_place A (eventually_countable_forall.2 fun e => eventually_finset countable_tors fun Z =>
      (fibre_inf (H e) (Fam.cut (A *ᵥ t) (Net.basis k (a e)) Z Y)).and (fibre_cut_shift (A *ᵥ t) (Net.basis k (a e)) Y Z)),
    general_place A (eventually_countable_forall.2 fun e => eventually_finset (countable_poles.union countable_tors) fun S =>
      eventually_imp_distrib_left.2 fun u => eventually_imp_distrib_left.2 (height e (Q e) S u))] with p valued ranks fin fin' fibre height ω ξ F _ z m inj big card
  specialize width ξ.deg
  obtain ⟨f, sec, ne⟩ := exists_multiplier (ξ * onLine ω t twist) (a := a ξ.deg) (Q := Q ξ.deg) (by rw [deg_mul, deg]; omega) fun b => (z b).1
  obtain ⟨has, valued⟩ := valued ξ.deg ω m z sec
  rify at width big card
  refine ⟨_, has, valued, ?_, fun {G} _ j i l => ?_⟩
  · have disj := disjoint_points (pole ξ.deg) z
    obtain ⟨e, e'⟩ := fibre ω m ξ.deg _ (points_subset z)
    have := super (valMat ι (Net.basis k (a ξ.deg)) f fun b => (z b).1) (fin' ω m ξ.deg)
      (D.Fin.pi fun b => fin (along ω t (z b)) fun j => add_mem (m j) (zsmul_mem (z b).2 _))
    simp only [Fibres.bot, Fibres.of_lo, place_along] at this ⊢
    rw [kcomap_valMat (Y := fun u => Y.fibre (move (A *ᵥ t) u (place A p ω))) ne, ← e', ← e, polar_inf disj] at this
    linarith [height ω m ξ.deg (disjUnion _ _ disj) (fun _ o => (mem_disjUnion.1 o).imp (@pole _ _) fun o => points_subset z o) (by linarith [near.1])
      (by rw [card_disjUnion, card_points (z := fun b => (z b).1) (Subtype.val_injective.comp inj)]; push_cast; linarith [near.2])]
  · have disj := disjoint_points (pole ξ.deg) fun b => z (j b)
    refine le_trans ?_ (excess_mono₃ ((part_valMat _ _ _ j).ge.trans (Lin.Sub.map_mono _ le_sup_left)) le_rfl)
    refine le_trans ?_ (ranks ξ.deg ω m (fun b => z (j b)) fun b => ne _).ge
    have := h (isBasis_sec (.single 0 (a ξ.deg))) (disjUnion _ _ disj)
    grw [bound, card_disjUnion, card_points (z := fun b => (z (j b)).1) (Subtype.val_injective.comp (inj.comp i)), Finsupp.degree_single] at this
    rw [excess_eq_rank_sub_rank_inf₂, polar_inf disj]
    rify at l
    have r := mul_le_mul_of_nonneg_left (max_le (by push_cast; linarith) (by linarith [near.1]) :
      max (((a ξ.deg : ℤ) : ℝ) - (#(Q ξ.deg) + Nat.card G : ℕ) + g) 0 ≤ a ξ.deg - #(Q ξ.deg) + g - Nat.card G + 34) (sub_nonneg.2 (rk_mono le))
    have large := large ξ.deg (Q ξ.deg)
    rw [count] at large; linarith

theorem graded_of_counted {Y : ℕ → (Fam (J → M k) L).Sub ι} {n : ℕ} {g δ : ℕ → ℝ} (mono : Monotone Y) (fin : ∀ j, Fam.Fin (A *ᵥ t) (Y j))
    (h : ∀ j < n, Counted (A *ᵥ t) (Y j) (Y (j + 1)) (g j) fun _ => δ j)
    (mean : ∀ j < n, Fam.deg (A *ᵥ t) (Y (j + 1)) - Fam.deg (A *ᵥ t) (Y j) = g j * (rk (Y (j + 1)) - rk (Y j))) {P : Class L} [P.HasScalars k] (closed : P.Closed)
    (y : ∀ j, P.fam _ (Y j)) (pos : 0 < ε) : ∀ᶠ p in general _, Graded (fun j ω => (Y j).fibre (place A p ω)) n t (fun j => rk (Y (j + 1)) - rk (Y j)) g
      (∑ j ∈ range n, δ j + 2 * (rk (Y n) - rk (Y 0)) + ε) P := by
  choose a large Q pole width using fun e => ((le_rk_polar (mono n.zero_le) (fin 0) (fin n) pos).and (eventually_poles (k := k) (e - 2))).exists
  let H e j := polar (A *ᵥ t) (Y 0) (Y j) (a e) (Q e)
  filter_upwards [eventually_countable_forall.2 fun e => eventually_countable_forall.2 fun j : ℕ =>
      valued_values A t (mem_std (a e)) (pole e) (mono j.zero_le) inf_le_left inf_le_right (polar_mem closed (y 0) (y j) (a e) (Q e)) (y 0),
    eventually_countable_forall.2 fun e => eventually_countable_forall.2 fun j => exc_fibre_values_eq_exc_cut A t (Net.basis k (a e)) (Y j) (H e (j + 1)),
    general_place A (eventually_countable_forall.2 fun e => eventually_countable_forall.2 fun j : ℕ => Fam.le_iff.1
      (show H e j ≤ H e (j + 1) from polar_mono _ (mono j.le_succ) ..))] with p valued ranks le ω ξ F _ z m inj
  specialize width ξ.deg
  obtain ⟨f, sec, ne⟩ := exists_multiplier (ξ * onLine ω t 1) (a := a ξ.deg) (Q := Q ξ.deg) (by rw [_root_.map_one, mul_one]; omega) fun b => (z b).1
  refine ⟨fun j => ((H ξ.deg j).fibre (place A p ω)).scalarMap₂ (valMat ι (Net.basis k (a ξ.deg)) f fun b => (z b).1) ⊔ pi fun b => (Y 0).fibre (place A p (along ω t (z b))),
    monotone_nat_of_le_succ fun j => sup_le_sup_right (scalarMap₂_mono _ (le ω m ξ.deg j)) _, fun j => valued ξ.deg j ω m z sec, ?_⟩
  rify at width
  have disj := disjoint_points (pole ξ.deg) z
  have step (j) (l : j ∈ range n) : rk (H ξ.deg (j + 1)) - rk (H ξ.deg j) + (rk (Y (j + 1)) - rk (Y j)) * min (ξ.deg + g j) (Nat.card F) ≤
      exc (H ξ.deg (j + 1)) (Fam.cut (A *ᵥ t) (Net.basis k (a ξ.deg)) (points fun b => (z b).1) (Y j)) +
        (ξ.deg * (rk (Y (j + 1)) - rk (Y j)) + (Fam.deg (A *ᵥ t) (Y (j + 1)) - Fam.deg (A *ᵥ t) (Y j)) + δ j) := by
    have := (h j (mem_range.1 l)).rk_le (mono j.zero_le) (mono j.le_succ) (isBasis_sec (.single 0 (a ξ.deg))) disj
    rw [card_points (z := fun b => (z b).1) (Subtype.val_injective.comp inj), Finsupp.degree_single, ← Nat.cast_add] at this
    rw [excess_eq_rank_sub_rank_inf₂, mean j (mem_range.1 l)]
    have r := mul_le_mul_of_nonneg_left (max_le (by push_cast; linarith [min_le_right (ξ.deg + g j) (Nat.card F)]) (sub_nonneg.2 (min_le_left ..)) :
      max (((a ξ.deg : ℤ) : ℝ) - (#(Q ξ.deg) + Nat.card F : ℕ) + g j) 0 ≤ ξ.deg + g j - min (ξ.deg + g j) (Nat.card F)) (sub_nonneg.2 (rk_mono (mono j.le_succ)))
    linarith
  have sum := sum_le_sum step
  simp only [sum_add_distrib, ← mul_sum, sum_range_sub fun j => rk (H ξ.deg j), sum_range_sub fun j => rk (Y j), sum_range_sub fun j => Fam.deg (A *ᵥ t) (Y j)] at sum
  refine le_trans ?_ (sum_le_sum fun j _ => (ranks ξ.deg j ω m z ne).ge.trans (excess_mono₃ le_sup_left le_rfl))
  have large := large ξ.deg (Q ξ.deg)
  rw [width] at large
  linarith [show rk (H ξ.deg 0) ≤ count (A *ᵥ t) (Y 0) (a ξ.deg) from rk_mono inf_le_left]

end GaussianFoundations.Points.Construction.Transport
