import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.WeakRank.LengthBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.WeakRank.Filtration
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.RankedLayers

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal Image Steady Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground IsScalar)
open scoped ENNReal NNReal FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M}
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
local notation "𝕐" => M.X.geometry.toSpace
set_option maxHeartbeats 800000
open FormsAsCovers.Summit.Robustness (ScaledLengthModel Formal IsBracket)
open FormsAsCovers.Summit.Robustness.Grading

variable {H ℒ 𝔎 Λ : Type} [Group H] [Group 𝔎] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ} [Ring Λ] {G : Gauge Λ} {k : ℕ}
local notation "Θ'" => HodgeSquare.theta M γ

theorem Filtered.near {R W : Type} [Sections R] [AddCommGroup W] [Module Λ W] {const : consts R →+* Module.End Λ W} {π 𝓡 𝓓 w good good' Z N r e ε}
    (g : ∀ A C, good A C → ∃ C', good' A C' ∧ ∀ t ∈ 𝓓, G (C' (t - w)) (C (t - w)) ≤ ε) :
    Filtered G const π 𝓡 𝓓 w good Z N r e → Filtered G const π 𝓡 𝓓 w good' Z N r (r * ε + e) := by
  rintro ⟨I, J, _, _, _, _, β, _, u, A, C, a, b, c, d⟩
  choose C' a near using fun j => g _ _ (a j)
  refine ⟨I, J, _, inferInstance, _, inferInstance, β, _, u, A, C', a, b, c, fun t m => ?_⟩
  have one (j) : G (images const π w (u j) (C' j) t) (images const π w (u j) (C j) t) ≤ Fintype.card (β j) * ε := by
    refine (G.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ ε fun i _ => ?_).trans_eq (nsmul_eq_mul ..))
    exact le_trans (G.anti_right (le_iSup_of_le i le_rfl)) ((G.map_le ..).trans (near j t m))
  rw [mul_add, ← mul_assoc]
  refine le_trans ?_ (add_le_add (mul_le_mul_left c ε) (d t m))
  simp only [defect]
  rw [← add_assoc, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact add_le_add (Finset.sum_le_sum fun j _ => (add_le_add ((G.triangle ..).trans (add_le_add (one j) le_rfl)) le_rfl).trans (add_assoc ..).le) le_rfl

def WeakRankBounded (N : Presentation M.X.Lim Λ k) (G : Gauge Λ) (β : Set (GL (Fin n) 𝔸)) (𝓓 : Finset ℚ) (a : ℚ) (θ : M.X.Lim) (b : ℚ) (l : ℕ) (r e : ℝ) (B B' : Formal M.X.Lim k) : Prop :=
  (∀ ⦃u ρ⦄, 3 * b ≤ u → Summit.Robustness.Second.IsWeak N G 𝓓 u ρ → ∀ μ ≥ 0, (∀ g : 𝔾, g.1 ∈ β → ρ (((Formal.image N a θ).along (shift M g)).twist (2 * b + a)) ≤ μ) →
    l * ρ B ≤ r * μ + 𝓓.card * e) ∧ ∀ t ∈ 𝓓, l * B'.len N G t ≤ e

namespace LayerParameters
variable [NeZero k] {P : LayerParameters Q mem H 𝓒} {β : Set (GL (Fin n) 𝔸)} {𝓓 : Finset ℚ}

theorem Bounds.outranked {N : Presentation M.X.Lim Λ k} {s a K θ θ' x 𝔫 l ε₀ e E} {m ζ : ℝ≥0} {e' : ℝ}
    (h : P.Bounds β 𝓓 G (constAction N) s N.deg N.q (Summit.Robustness.coeffs N) K x
      (s.null (constAction N) false a θ N.deg N.q (Summit.Robustness.coeffs N) ⊔ s.times (constAction N) false 𝔫 ⊤) l ζ ε₀ e) (le : e ≤ .ofReal (P.ν * e')) (pe : 0 ≤ e')
    (pr : 0 ≤ P.r₂ * P.ν / (𝕊).vol) (fin : G (⊤ : Submodule Λ N.W) ⊥ ≠ ∞) (size : ∀ r, .ofReal M.X.tower.v⁻¹ * G (Summit.Robustness.coeffs N r) ⊥ ≤ m)
    (mD : ∀ r, N.deg r ∈ Set.Icc 0 P.b) (ma : a ∈ Set.Icc 0 P.b) (mt : ∀ t ∈ 𝓓, t ∈ Set.Icc (3 * P.b) P.top) (has : HasBlur a N s.𝓢 (onX Q mem) θ E) (mx : x ∈ s.𝓢.all)
    (px : 0 ≤ x.1.1) (close : ∀ t ∈ 𝓓, G (s.times (constAction N) false 𝔫 ⊤ (t, 5 * P.b)) (prods (constAction N) (s.flat false) E ⊤ (t, 5 * P.b)) ≤ ε₀)
    (cθ : IsScalar θ) (eq : Θ' K = θ * θ') (mg : ∀ g, shift M g θ ∈ s.𝓡.sec a ∧ shift M g θ' ∈ s.𝓡.sec (K - a) ∧ ∀ r i, shift M g (N.q r i) ∈ s.𝓡.sec (N.deg r)) :
    WeakRankBounded N G β 𝓓 a θ P.b l (P.r₂ * P.ν / (𝕊).vol) (2 * (P.r₂ * P.ν / (𝕊).vol * (m * (k * ζ)) + e')) (.blur (onX Q mem) (s.Φ false) N a θ (5 * P.b) E)
      (.blur (onX Q mem) (s.Φ false) N a θ (5 * P.b) (insert x E)) := by
  have top (t) (i : t ∈ 𝓓) : t ≤ P.τ := (mt t i).2.trans P.range.2
  let μ : ScaledLengthModel M.X := ⟨s.model false, s.full⟩
  have flat : Flattens μ s.𝓢 (s.Φ false) (s.flat false) :=
    ⟨s.isRep false, s.maps false, fun {D f} t T m => congrArg (fun z => s.π false (t - D.1) t (moveHom berth z)) (img_shift (s.direct false) (p := (D, f)) m T t)⟩
  have inside {E} (has : HasBlur a N s.𝓢 (onX Q mem) θ E) (t) : s.null (constAction N) false a θ N.deg N.q (Summit.Robustness.coeffs N) (t, 5 * P.b) ⊔
      prods (constAction N) (s.flat false) E ⊤ (t, 5 * P.b) ≤ Summit.Robustness.Grading.kernel a (5 * P.b) N μ (s.Φ false) (onX Q mem) θ E t := by
    rw [Stage.null, unsharedSection_scalar _ _ cθ]; exact flat.le_kernel has
  have near (t) (i : t ∈ 𝓓) {Z} := (G.sup_sup Z _ Z _).trans ((add_le_of_nonpos_left (G.self Z).le).trans (close t i))
  refine ⟨fun u ρ lu weak c pc source => ?_, fun t i => ?_⟩
  · refine (weak.filtered fin μ (w := 2 * P.b) (c := c) (e := P.r₂ * P.ν / (𝕊).vol * (m * (k * ζ)) + e') (blur_fits (T := 5 * P.b) has (s.direct false).mem_sec (by linarith [P.counts.pos]))
      ((blur_in (T := 5 * P.b) has s.full flat.mem _ (.inl rfl)).2 () 0) (fun y m => (blur_in (T := 5 * P.b) has s.full flat.mem y (.inr m)).2) (by constructor <;> linarith [P.counts.pos]) pr
      (by positivity) pc top (((h.filtered fun t i => (G.anti_right (inside has t)).trans (near t i)).near (ε := .ofReal (μ.ν * (m * (k * ζ)))) ?_).mono subset_rfl (fun _ _ => id) ?_)).trans_eq (by ring)
    · rintro _ _ ⟨g, z, e, Z, mβ, slim, rfl, rfl⟩
      exact weak.exists_source (μ := μ) (θ := θ) (ϑ := shift M g (Θ' K)) (shift M g) z size mD ma lu mt slim (mg g).2.2 (mg g).1 (mg g).2.1 (by rw [eq, map_mul]) (cθ.map _)
        ((scalar_theta _).map _) (source g mβ)
    have := μ.pos
    rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity), mul_left_comm μ.ν (_ / _), ENNReal.ofReal_mul pr]; exact add_le_add le_rfl le
  have := (h.mixed i (le_trans (G.anti_right (le_trans (by rw [← Set.union_singleton, prods_union, sup_assoc]) (inside (has.insert mx px) t)))
    ((G.sup_sup ..).trans ((add_le_of_nonpos_right (G.self _).le).trans (near t i))))).trans le
  rw [← flat.len_eq (has.insert mx px) fin (top t i), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul l.cast_nonneg, mul_left_comm,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg μ.pos.le pe)] at this
  linarith [le_of_mul_le_mul_left this μ.pos, mul_nonneg pr (show (0 : ℝ) ≤ m * (k * ζ) by positivity)]

variable (P k) in
theorem exists_outranked [Countable 𝔾] [IsDirectedOrder ℒ] (near : P.IsNear β) (ne : 𝓓.Nonempty) (inside : ∀ t ∈ 𝓓, Set.Icc (t - P.b) t ⊆ P.𝓔 ∧ t ≤ P.top) (m : ℝ≥0) {ε : ℝ} (pε : 0 < ε) :
    ∃ δ > 0, ∀ {a K : ℚ} {θ θ'}, a ∈ Set.Icc 0 K → K ≤ P.b → θ ∈ Blur.sec M.X.Lim a → θ' ∈ Blur.sec M.X.Lim (K - a : ℚ) → IsScalar θ → Θ' K = θ * θ' →
    ∀ x ∈ (𝕊).graded.all, 0 ≤ x.1.1 → IsScalar x.2 →
    (∀ g : 𝔾, g.1 ∈ β → ∃ f ∈ (𝕊).graded.sec ((K, K) - x.1), x.2 * f = (𝕊).fst (shift M g (Θ' K)) * (𝕊).snd (Θ' K)) →
    ∀ {Λ : Type} [Ring Λ] (G : Gauge Λ) (N : Presentation M.X.Lim Λ k), G (⊤ : Submodule Λ N.W) ⊥ ≤ m → (∀ r, N.deg r ∈ Set.Icc 0 P.b) → AreMoved Q γ δ N.deg N.q →
    ∀ᶠ l in atTop, ∀ i, ∀ᶠ F : Finset ((ℚ × ℚ) × (𝕊).R) in atTop, ∀ᶠ 𝓢 in (𝕊).graded.large, ∀ Φ, IsDirect Q mem false P.ν P.τ 𝓢 Φ →
      let E := {p ∈ mult 𝕊 ((𝕊).rels (𝓒.coset l i)) ∩ F | 0 ≤ p.1.1}
      WeakRankBounded N G β 𝓓 a θ P.b (𝓒.index l) (P.r₂ * P.ν / (𝕊).vol)
        (4 * (P.r₁ * P.ν / (𝕊).vol * (Formal.image N a θ).len N G P.b + P.r₃ * P.ν / (𝕊).vol * ((Formal.image N a θ).cut K (Θ' K)).len N G (3 * P.b)) + ε)
        (.blur (onX Q mem) Φ N a θ (5 * P.b) E) (.blur (onX Q mem) Φ N a θ (5 * P.b) (insert x E)) := by
  have pν : 0 < P.ν := let ⟨_, _, h⟩ := P.direct true; h.comes.pos
  obtain ⟨pb, ⟨_, -, _, lr, room, -⟩, -⟩ := P.counts
  have pv := (𝕊).vol_pos; have p₁ := P.pos₁; have p₂ := lr.1.trans_lt lr.2; have p₃ := P.pos₃
  obtain ⟨m', em⟩ : ∃ m' : ℝ≥0, .ofReal M.X.tower.v⁻¹ * (k * m) = (m' : ℝ≥0∞) := ⟨_, (ENNReal.coe_toNNReal (by finiteness)).symm⟩
  obtain ⟨ζ, pζ, tiny⟩ := exists_pos_mul_lt pε (2 * (P.r₂ * P.ν / (𝕊).vol * (m' * k) + P.ν⁻¹))
  lift ζ to ℝ≥0 using pζ.le
  obtain ⟨δ, pδ, main⟩ := P.exists_bounds' (Fin k) (Fin k) near ne inside (P.ν.toNNReal * m') (ENNReal.coe_pos.2 pζ)
  refine ⟨δ, pδ, fun {a K θ θ'} ma lK mθ mθ' cθ eq x mx px cx dvd Λ _ G N size mD fixed => ?_⟩
  have fin := ne_top_of_le_ne_top ENNReal.coe_ne_top size
  have lU (r) : .ofReal M.X.tower.v⁻¹ * G (Summit.Robustness.coeffs N r) ⊥ ≤ m' := em ▸ mul_le_mul_right
    ((G.mono (X' := .pi .univ fun _ => ⊤) (Y' := .pi .univ fun _ => ⊥) (by simp) (by simp)).trans (by rw [G.pi]; simpa using mul_le_mul_right size k)) _
  have scale {x} (l : .ofReal M.X.tower.v⁻¹ * x ≤ (m' : ℝ≥0∞)) : .ofReal (P.ν / M.X.tower.v) * x ≤ ((P.ν.toNNReal * m' : ℝ≥0) : ℝ≥0∞) := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul pν.le, mul_assoc]; exact mul_le_mul_right l _
  replace size := scale (em ▸ mul_le_mul_right (size.trans (le_mul_of_one_le_left' (Nat.one_le_cast.2 NeZero.one_le))) _)
  obtain ⟨g, main⟩ := (eventually_places.1 (main mD N.mem fixed mθ cθ ⟨ma.1.trans ma.2, lK⟩ x mx cx dvd G (constAction N) (isShut_constAction_coeffs N) size (scale <| lU ·))).exists
  refine main.mono fun l main i => ?_
  obtain ⟨c, mc⟩ := P.act.dense (𝓒.rep l i) l
  obtain ⟨ε₀, p₀, main⟩ := main ⟨c, by simpa using (𝓒.cell ⊥).mul_mem (𝓒.rep l i).2 (𝓒.anti bot_le mc)⟩
  have coset : 𝓒.box (P.act.shift (c, 1) l) .univ = 𝓒.coset l i := congrArg (𝓒.box · _) <| Set.ext fun g => by
    simpa [Cells.shift, mul_assoc] using ((𝓒.cell l).mul_mem_cancel_left (y := (P.act.incl c)⁻¹ * g) mc).symm
  unfold Place.rels at main; rw [coset] at main
  have spans := spans_rels (Q := Q) (mem := mem) (𝓒.coset l i)
  generalize (𝕊).rels (𝓒.coset l i) = 𝔫 at main spans
  obtain ⟨η, pη, fine⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := (P.ν.toNNReal * m' : ℝ≥0) * .ofReal (P.ν / M.X.tower.v)) (by finiteness) p₀.ne'
  filter_upwards [𝓓.eventually_all.2 fun t _ => eventually_finset spans.1 (spans.2 (deg (t, 5 * P.b))) (ENNReal.coe_pos.2 pη)] with F close
  have Θ {a : ℚ} (p : 0 ≤ a) := theta_mem (M := M) mem (Rat.cast_nonneg.2 p)
  have sub := Graded.eventually_subset (Set.inter_subset_left.trans (mult_subset spans.1)) (F.finite_toSet.inter_of_right (mult 𝕊 𝔫)).countable
  have has : ∀ᶠ 𝓢 in (𝕊).graded.large, HasBlur a N 𝓢 (onX Q mem) θ {p ∈ mult 𝕊 𝔫 ∩ F | 0 ≤ p.1.1} ∧ x ∈ 𝓢.all := by
    filter_upwards [sub, Graded.eventually_mem mx, Graded.eventually_mem (snd_mem (Q := Q) (mem := mem) mθ),
      eventually_all.2 fun r => eventually_all.2 fun i => Graded.eventually_mem (graded_move relationSites (snd_mem (Q := Q) (mem := mem) (N.mem r i)))] with 𝓢 sub mx a b
    exact ⟨⟨a, b, F.finite_toSet.subset fun _ m => m.1.2, fun p m => ⟨sub m.1, m.2⟩⟩, mx⟩
  refine has.mono fun 𝓢 has' Φ direct => ?_
  obtain ⟨s, ⟨main, ⟨sub, has, mx⟩, mg⟩, same⟩ := exists_stage' direct <| main.and <| (stages_square (sub.and has)).and <| stages_factor <| eventually_countable_forall.2 fun g : 𝔾 =>
    have one {a : ℚ} {s} (m : s ∈ Blur.sec M.X.Lim a) := Graded.eventually_mem (𝓐 := sections M.X.Lim) (shift_mem g m)
    (one (Θ (ma.1.trans ma.2))).and ((one mθ).and ((one mθ').and (eventually_all.2 fun r => eventually_all.2 fun i => one (N.mem r i))))
  dsimp only; rw [← blur_congr has'.1 same, ← blur_congr (has'.1.insert has'.2 px) same]
  have m₁ := mg 1; simp only [shift_id] at m₁
  have len {t} (l : t ≤ 3 * P.b) := len_colon fin ⟨s.model true, s.full⟩ (t := t) (mD · |>.1) m₁.2.2.2 ma.1 (ma.1.trans ma.2) m₁.2.1 m₁.1 cθ (scalar_theta _)
    (show t + a ≤ P.τ by linarith [ma.2, P.range.1, P.range.2])
  have l₁ := (len (t := P.b) (by linarith)).1; have l₂ := (len le_rfl).2; clear len; dsimp only at l₁ l₂
  have q₁ := zero_le_len (M := N) (G := G) (t := P.b) (.image N a θ); have q₂ := zero_le_len (M := N) (G := G) (t := 3 * P.b) ((Formal.image N a θ).cut K (Θ' K))
  generalize (Formal.image N a θ).len N G P.b = x₁, ((Formal.image N a θ).cut K (Θ' K)).len N G (3 * P.b) = x₂ at l₁ l₂ q₁ q₂
  have key := Bounds.outranked (e' := 2 * (P.r₁ * P.ν / (𝕊).vol * x₁ + P.r₃ * P.ν / (𝕊).vol * x₂) + ζ / P.ν) main (by
    refine (add_le_add_left (mul_le_mul_right (add_le_add (mul_le_mul_right l₁ _) (mul_le_mul_right l₂ _)) _) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add]
    · congr 1; field_simp
    all_goals positivity) (by positivity) (by positivity) fin lU mD ⟨ma.1, ma.2.trans lK⟩
    (fun t i => ⟨by linarith [(room t ((inside t i).1 ⟨by linarith, le_rfl⟩)).1], (inside t i).2⟩) has mx px
    (fun t i => (s.close _ size sub ..).trans (by grw [close t i, ← mul_assoc, mul_comm _ (η : ℝ≥0∞), fine])) cθ eq (mg · |>.2)
  have le : 2 * (P.r₂ * P.ν / (𝕊).vol * (m' * (k * ζ)) + (2 * (P.r₁ * P.ν / (𝕊).vol * x₁ + P.r₃ * P.ν / (𝕊).vol * x₂) + ζ / P.ν)) ≤
    4 * (P.r₁ * P.ν / (𝕊).vol * x₁ + P.r₃ * P.ν / (𝕊).vol * x₂) + ε := by linear_combination tiny.le
  exact ⟨fun _ _ a b μ p h => (key.1 a b μ p h).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))), fun t i => (key.2 t i).trans le⟩

end LayerParameters
end FormsAsCovers.Blur.ModuleRanks.Layer
