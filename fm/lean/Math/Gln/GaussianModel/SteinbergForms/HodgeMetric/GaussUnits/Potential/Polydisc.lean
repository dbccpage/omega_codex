import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.NearlyPlurisubharmonic
import Gln.GaussianModel.SteinbergForms.FilledFibre.Irreducible.Schwarz
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.MaximumPrinciple

noncomputable section
namespace SteinbergForms.Atom
open Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Potential Matrix
open SteinbergRankThree.Datum (ℓ)
open Curve
open scoped MatrixGroups NNReal
variable [SteinbergRankThree.Datum] {m : ℕ} {M : Axes m} {B Z : Set (Pt (m + 1))} {z : Pt (m + 1)} {D : Set (Roots ℂ_[ℓ])} {a : Fin 2 × Fin m → Curve} {r s : ℝ}

variable (M D a s) in
def polydisc : Set (Pt (m + 1)) := {z | z.base ∈ D ∧ (∀ k, z.form k (M k 0) ≠ 0) ∧ ∀ j, ‖gap M j (a j) z‖₊ ≤ pw s}

theorem polydisc_anti (l : r ≤ s) : polydisc M D a s ⊆ polydisc M D a r := fun _ h => ⟨h.1, h.2.1, fun j => (h.2.2 j).trans (negPower_anti l)⟩
@[simp] theorem smul_mem_polydisc (γ : SL(m + 1, ℚ_[ℓ])) : γ • z ∈ polydisc M D a s ↔ z ∈ polydisc M D a s := by simp [polydisc]

theorem exists_steps (s : ℚ) {b} (p : 0 < b) : ∃ c : Fin b → Curve, (∀ t ρ, gauss ρ (c t) ≤ pw s) ∧ ∀ y : Roots ℂ_[ℓ], y ≠ 0 →
    (∀ t, y.leg (c t) ≤ pw s) ∧ Pairwise fun t u => y.leg (c t - c u) = pw s := by
  obtain ⟨X, rfl, -⟩ := Grid.exists_generic (V := ∅) (m := 0) (F := 1) ⟨1, 0, 0, 1, one_pos⟩ (by simp) (by simp [Grids.Primitive]) p
  obtain ⟨w, e⟩ := untilt_surjective (toC (scalar s))
  replace e : ‖w‖₊ = pw s := by simpa using congrArg nnnorm e
  refine ⟨fun t => teich w * teich (X.root 0 (none, t)), by simp [e, X.root_le], fun y o => ⟨by simp [o, e, X.root_le], fun t u n => ?_⟩⟩
  dsimp only; rw [← mul_sub, map_mul, Grids.leg_teich_sub o (X.root_le ..) (X.root_far 0 (by simpa))]; simp [o, e]

theorem le_of_boxes {α : Type} {V y} {q s : ℚ} {b d : ℕ} {A : Fin 2 × Fin m → Finset α} {c : α → Curve} {f : Pt (m + 1) → ℝ} {ε L : ℝ} [NeZero m]
    (plain : Plain M V) (E : Edge (polydisc M {x | ‖x - y‖₊ ≤ pw q} a s) V ∅) (card : ∀ j, (A j).card = b + 1) (d0 : 0 < d) (e : 0 < ε)
    (grid : ∀ y : Roots ℂ_[ℓ], y ≠ 0 → (∀ t, y.leg (c t) ≤ pw (s + 1)) ∧ Pairwise fun t u => y.leg (c t - c u) = pw (s + 1))
    (sub : ∀ U ⊆ V ∩ polydisc M {x | ‖x - y‖₊ ≤ pw q} a s, Affinoid U → NearSub U ε f) (top : ∀ z ∈ V ∩ polydisc M {x | ‖x - y‖₊ ≤ pw q} a s, f z ≤ L + ε / d * b)
    (low : ∀ u : _ → α, (∀ j, u j ∈ A j) → ∀ z ∈ V ∩ polydisc M {x | ‖x - y‖₊ ≤ pw q} a s, (∀ j, ‖gap M j (a j + c (u j)) z‖₊ ≤ pw (s + 1 + d)) → f z ≤ L)
    {x} (hx : x ∈ V ∩ polydisc M {x | ‖x - y‖₊ ≤ pw q} a (s + 1)) : f x ≤ L + 4 * ε := by
  classical
  let g (j z) := ∏ t ∈ A j, ‖gap M j (a j + c t) z‖₊
  replace grid {z} (h : z ∈ V) (k) := grid (z.side k) (z.side_ne (plain.bounded.log_ne h) k)
  have G (j) : Modulus V (g j) := by
    simpa only [Finset.prod_fn] using Finset.prod_induction (s := A j) _ (Modulus V) (fun _ _ => .mul) ⟨1, .const 1, by simp⟩ fun t _ => .of_leading (plain.leading j (a j + c t))
  choose u mem min using fun z j => (A j).exists_min_image (fun t => ‖gap M j (a j + c t) z‖₊) (Finset.card_pos.1 (by simp [card]))
  have ne {z} (h : z ∈ V) := plain.affine.ne h
  have inside {z} (h : z ∈ V) {j} (l : g j z ≤ pw (s * (b + 1))) : ‖gap M j (a j) z‖₊ ≤ pw s :=
    (gap_le (ne h _) (le_of_pow_le_pow_left₀ b.succ_ne_zero zero_le (by
      simpa [card, negPower_pow] using (Finset.pow_card_le_prod _ _ _ (min z j)).trans l))).2 (by simpa using ((grid h _).1 _).trans (by simp))
  have box {z} (h : z ∈ V) {j} (l : g j z ≤ pw (s + 1 + d + (s + 1) * b)) : ‖gap M j (a j + c (u z j)) z‖₊ ≤ pw (s + 1 + d) := by
    refine le_of_mul_le_mul_right (le_trans ?_ (l.trans (pw_add ..).le)) (negPower_pos _)
    simp only [g, ← (A j).mul_prod_erase _ (mem z j)]; gcongr
    refine le_trans (by simp [mem, card, negPower_pow]) (Finset.pow_card_le_prod _ _ (pw (s + 1)) fun t k => ?_)
    simpa [(grid h j.1).2 (Finset.ne_of_mem_erase k)] using (gap_le (ne h _) (min z j t (Finset.mem_of_mem_erase k))).1 le_rfl
  obtain ⟨k, max⟩ := Finite.exists_max (g · x)
  obtain l | large := le_total (g k x) (pw (s + 1 + d + (s + 1) * b))
  · linarith [low _ (mem x) x ⟨hx.1, polydisc_anti (by simp) hx.2⟩ fun j => box hx.1 ((max j).trans l)]
  have up : g k x ≤ pw ((s + 1) * (b + 1)) := (Finset.prod_le_pow_card _ _ _ fun t _ =>
    (gap_le (ne hx.1 _) (hx.2.2.2 k)).2 (by simpa using (grid hx.1 _).1 t)).trans (by simp [card, negPower_pow])
  have W : Walled _ V {z | g k z = pw (s + 1 + d + (s + 1) * b : ℚ) ∨ g k z = pw (s * (b + 1) : ℚ)} := ⟨∅, E, by simp⟩
  replace W := (W.ge (fun _ : Unit => s + 1 + d + (s + 1) * b) (fun _ => G k) fun _ _ _ => .inl).all
    (fun _ : Unit => ⟨(G k).subset fun _ => And.left, .pw (s * (b + 1)), .const (negPower_pos _)⟩) fun _ _ _ _ => .inr
  push_cast at W
  let U := {z ∈ V | g k z ∈ Icc (pw (s + 1 + d + (s + 1) * b)) (pw (s * (b + 1))) ∧ ‖z.base - y‖₊ ≤ pw q ∧ ∀ j, g j z ≤ g k z}
  have UV : U ⊆ V ∩ polydisc M {x | ‖x - y‖₊ ≤ pw q} a s := fun z h => ⟨h.1, h.2.2.1, ne h.1, fun j => inside h.1 ((h.2.2.2 j).trans h.2.1.2)⟩
  obtain ⟨z, i, edge, le⟩ := face (V := U) (κ := Option {j // j ≠ k}) (a := (·.elim (‖·.base - y‖₊) (g ·))) (b := (·.elim (fun _ => pw q) fun _ => g k)) W
    (Option.rec ⟨⟨_, (plain.bounded.leading_coord y).subset fun _ h => h.1.1, by simp⟩, .pw q, .const (negPower_pos _)⟩
      fun j => ⟨(G j).subset fun _ h => h.1.1, (G k).subset fun _ h => h.1.1, _, negPower_pos _, fun _ h => h.1.2 ()⟩)
    (by have := NeZero.pos m; simp; omega) (by ext z; simp only [U, mem_ofPred_eq, Option.forall, Option.elim, Subtype.forall, mem_Icc, forall_const]; grind) (fun _ h => (UV h).2) e
    (fun h => (sub U UV h).add_logs (Submodule.smul_mem _ (-(ε / d)) (Filling.Schwarz.mem_logs ((G k).subset fun _ => And.left) ⟨_, negPower_pos _, fun _ h => h.2.1.1⟩)))
    (x := x) ⟨hx.1, ⟨large, up.trans (negPower_anti (by gcongr; simp))⟩, hx.2.1, max⟩
  have p : 0 < ε / d := by positivity
  have c : ε / d * d = ε := by field_simp
  replace up := mul_le_mul_of_nonneg_left (log_le_log₂ ((negPower_pos _).trans_le large) up) p.le
  obtain h | h := edge <;> simp only [Pi.smul_apply, smul_eq_mul, h, log_negPower] at le up
  exacts [by linarith [low _ (mem z) z (UV i) fun j => box i.1 (h ▸ i.2.2.2 j)], by linarith [top z (UV i)]]

theorem jensen [NeZero m] {𝒜} (b : Bounded B) (A : Affine M B) (h : 𝒜 ∈ fine B) {C} (C1 : 1 ≤ C) : ∀ᶠ s : ℕ in atTop, ∀ x ∈ B, ∀ a, Centred M x (pw s) C a →
    ∀ D, (∃ (y : _) (q : ℚ), D = {x | ‖x - y‖₊ ≤ pw q}) → (∀ y ∈ D, ‖y - x.base‖₊ ≤ pw s) → ∀ Y, (∀ U ∈ 𝒜, U ∩ polydisc M D a s ⊆ Y) →
    ∀ (f : Bool → Pt (m + 1) → ℝ) (L T : ℝ), ∀ ε > 0, ∀ δ > 0, (∀ k, (∀ z ∈ Y, f k z ≤ T) ∧ ∀ U ∈ 𝒜, U ⊆ Y → Affinoid U → NearSub U ε (f k)) →
      (∀ c : Centres m C, ∃ k, ∀ z ∈ Y, (∀ j, ‖gap M j (c.1 j) z‖₊ ≤ δ) → f k z ≤ L) → ∃ k, ∀ z ∈ B ∩ polydisc M D a (s + 1), f k z ≤ L + 4 * ε := by
  classical
  have T : Tendsto (fun s : ℕ => pw s) atTop (𝓝 0) := by simpa [negPower_pow] using NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (powNeg_lt_one_iff.2 one_pos)
  filter_upwards [T.eventually (eventually_splits b A C ((fine_plain b A).and (fine_forall h)))]
  rintro s split x hx a centre _ ⟨y, q, rfl⟩ near Y sub f L T ε e δ δ0 hf colour
  obtain ⟨d, d0, dδ⟩ := ((eventually_gt_atTop 0).and (‹Tendsto _ _ _›.eventually_le_const δ0)).exists
  obtain ⟨b, big⟩ := exists_nat_ge ((T - L) / (ε / d))
  rw [div_le_iff₀' (by positivity)] at big
  obtain ⟨n, n0, box⟩ := ((eventually_gt_atTop 0).and (Filling.Irreducible.exists_box (Fin 2 × Fin m) (b + 1) one_half_pos)).exists
  obtain ⟨c, small, grid⟩ := exists_steps (s + 1) n0
  choose κ low using fun u : _ → Fin n => colour ⟨fun j => a j + c (u j), fun j ρ =>
    Valuation.map_add_le _ ((centre j).1 ρ) ((small ..).trans ((negPower_le_one.2 (by positivity)).trans C1))⟩
  obtain ⟨k, many⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card κ (b := 1 / 2 * (Fintype.card (Fin 2 × Fin m → Fin n) : ℝ)) (by simp)
  obtain ⟨⟨S, card, box⟩, t, -, cov, H⟩ := And.intro (box _ many) (split x hx a centre)
  refine ⟨k, fun z i => ?_⟩
  obtain ⟨V, v, j⟩ := cov i.1
  obtain ⟨⟨plain, chart⟩, E⟩ := H V v
  replace sub := sub V (chart V le_rfl)
  exact le_of_boxes (s := s) (a := a) (y := y) (q := q) plain (E.subset fun z h => ⟨near _ h.2.1, h.2.2.2⟩) card d0 e (by simpa using grid)
    (fun U l => (hf k).2 U (chart U (l.trans inter_subset_left)) (l.trans sub)) (fun z h => by linarith [(hf k).1 z (sub h)])
    (fun u h z i l => (Finset.mem_filter.1 (box u h)).2 ▸ low u z (sub i) fun j => (l j).trans ((negPower_anti (by simp; positivity)).trans dδ)) ⟨j, i.2⟩

variable {I : Type} {l : Filter I} {σ : I → Pt (m + 1) → ℝ} {P Q : I → Set (Pt (m + 1))} {L t : ℝ}

variable (l σ P L) in
def Below : Prop := ∀ B, Bounded B → ∀ ε > 0, ∀ᶠ i in l, ∀ z ∈ B, z ∈ P i → σ i z ≤ L + ε

theorem Below.subset (h : Below l σ P L) (k : ∀ i, Q i ⊆ P i) : Below l σ Q L := fun B b ε e => (h B b ε e).mono fun i h z x y => h z x (k i y)

theorem harnack {𝒜} {D : I → _} {a : I → Fin 2 × Fin m → Curve} {r s : ℚ} (st : Steady Z) (aff : Affine M Z) (charts : ∀ B, Bounded B → 𝒜 ∈ fine B) (rs : (r : ℝ) + 1 ≤ s) (t0 : 0 ≤ t)
    {R} (bd : ∀ i j ρ, gauss ρ (a i j) ≤ R)    (disc : ∀ i, ∃ (y : _) (q : ℚ), D i = {x | ‖x - y‖₊ ≤ pw q}) (inZ : ∀ᶠ i in l, polydisc M (D i) (a i) r ⊆ Z) (inv : ∀ i (γ : SL(m + 1, ℚ_[ℓ])) z, σ i (γ • z) = σ i z)
    (sub : ∀ B, Bounded B → ∀ E > 0, ∀ᶠ i in l, ∀ V ∈ 𝒜, V ⊆ B ∩ polydisc M (D i) (a i) r → Affinoid V → Rough V (σ i) E)
    (top : Below l σ (fun i => polydisc M (D i) (a i) r) L) (low : Below l σ (fun i => polydisc M (D i) (a i) s) (L - t)) :
    Below l σ (fun i => polydisc M (D i) (a i) (r + 1)) (L - t / (s - r) ^ (2 * m)) := by
  classical
  suffices ∀ J : Finset _, Below l σ (fun i => {z ∈ polydisc M (D i) (a i) (r + 1) | ∀ j ∉ J, ‖gap M j (a i j) z‖₊ ≤ pw s}) (L - t / (s - r) ^ J.card) by
    simpa using this .univ
  have sr : (0 : ℝ) < s - r := by linarith
  refine Finset.induction (by rw [Finset.card_empty, pow_zero, div_one]; exact low.subset fun _ _ h => ⟨h.1.1, h.1.2.1, fun j => h.2 j (by simp)⟩) fun k J out ih K bK ε e => ?_
  obtain ⟨δ, δ0, eq⟩ : ∃ δ ≥ 0, t / (s - r) ^ J.card = δ * (s - r) := ⟨_, by positivity, (div_mul_cancel₀ _ sr.ne').symm⟩
  rw [J.card_insert_of_notMem out, pow_succ, ← div_div, eq, mul_div_cancel_right₀ _ sr.ne']; rw [eq] at ih
  obtain ⟨B, bB, C, C0, dom⟩ := dom_lines st aff k (held_range_sub_smul_centres M R) (negPower_pos s) K bK
  obtain ⟨c, c0, loc⟩ := peaks_of_fine ((fine_plain (bB.subset inter_subset_left) (aff.subset (inter_subset_right (s := B)))).and (charts _ (bB.subset inter_subset_left)))
  obtain ⟨E, E0, small⟩ := exists_pos_mul_lt (half_pos e) (C * c * 6)
  filter_upwards [inZ, sub B bB E E0, top B bB _ (half_pos e), ih _ (bB.union bK) _ (half_pos e)] with i inZ sub top ih z zK ⟨hz, rest⟩
  obtain near | far := le_total ‖gap M k (a i k) z‖₊ (pw s)
  · exact (ih z (.inr zK) ⟨hz, by grind only [Finset.mem_insert]⟩).trans (by nlinarith)
  let ρ (j) : ℝ := if j ∈ J then r + 1 else s
  have hρ (j) : ρ j ∈ Icc (r + 1 : ℝ) s := by simp only [ρ]; split <;> simpa
  let U := {x ∈ polydisc M (D i) (a i) r | pw s ≤ ‖gap M k (a i k) x‖₊ ∧ ∀ j ≠ k, ‖gap M j (a i j) x‖₊ ≤ pw (ρ j)}
  have bdd : BddAbove ((fun x => σ i x + -δ * lg ‖gap M k (a i k) x‖₊) '' (B ∩ U)) :=
    ⟨_, forall_mem_image.2 fun x h => add_le_add (top x h.1 h.2.1) (mul_le_mul_of_nonpos_left (neg_le_log₂ h.2.2.1) (neg_nonpos.2 δ0))⟩
  have := dom U {x | ‖gap M k (a i k) x‖₊ = pw r ∨ ‖gap M k (a i k) x‖₊ = pw s} ⟨fun _ h => inZ h.1, by simp +contextual [U], fun x h => ?_⟩ _ (c * (6 * E)) (L + δ * r + ε / 2)
    ⟨by positivity, by simp [inv], bdd, fun W w => loc _ _ (by positivity) W (fun _ h => ⟨(w h).1, inZ (w h).2.1⟩) (bdd.mono (image_mono w)) fun V v p =>
      (Peaks.of_rough (sub V p.2 fun _ h => ⟨(w (v h)).1, (w (v h)).2.1⟩) E0).add ((Harmonic.of_leading (p.1.leading k _) ⟨_, negPower_pos s, fun _ h => (w (v h)).2.2.1⟩).const_mul _)⟩
    (fun x h => ?_) z ⟨zK, polydisc_anti (by simp) hz, far, fun j o => by simp only [ρ]; split; exacts [hz.2.2 j, rest j (by simp [*])]⟩
  · linarith [mul_le_mul_of_nonneg_left ((log_le_log₂ ((negPower_pos _).trans_le far) (hz.2.2 k)).trans log_negPower.le) δ0]
  · obtain ⟨y, q, d⟩ := disc i
    refine ⟨_, negPower_pos q, {fun x => drop (gap M k (a i k) x / toC (scalar r))}, {fun x => drop (gap M k (a i k) x / toC (scalar s))}, toFinite _, ?_⟩
    simp only [singleton_union, forall_mem_insert, mem_singleton_iff, forall_eq]
    refine ⟨fun V p => ⟨hasAnalyticLeadingTerm₂_drop (p.leading ..) _, hasAnalyticLeadingTerm₂_drop (p.leading ..) _⟩, fun w al n => ?_, fun l _ =>
      ⟨fun h => h.one.mono fun x e => .inl (eq_of_div_eq_one (by simpa using e)), fun h => h.one.mono fun x e => .inr (eq_of_div_eq_one (by simpa using e))⟩⟩
    have base : w.base ∈ D i := by rw [d]; simpa using nn_add_le (n nofun) (d.le h.1.1)
    have other (j) (o : j ≠ k) : ‖gap M j (a i j) w‖₊ ≤ pw (ρ j) := by
      refine le_sup_right.trans ((al.same j.1 nofun _ ⟨(⟨a i, bd i⟩, j), rfl⟩ fun t e => ?_).ge.trans (max_le (negPower_anti (hρ j).2) (h.2.2 j o)))
      have this (r) : M j.1 r ᵥ* (M j.1)⁻¹.1 = (1 : Matrix _ _ Curve) r := congrFun (M j.1).mul_inv r
      rw [sub_vecMul, smul_vecMul, this, this]; simp [one_apply, (Fin.succ_ne_zero t).symm, show j.2 ≠ t by grind only]
    simp only [nn_drop, nnnorm_div, nnnorm_toC, nnnorm_scalar, div_le_one (negPower_pos _), one_le_div (negPower_pos _)]
    exact ⟨fun h => ⟨h.1.2.2 k, h.2.1⟩, fun h => ⟨⟨base, al.ne, fun j => (eq_or_ne j k).elim (· ▸ h.1) fun o => (other j o).trans (negPower_anti (by linarith [(hρ j).1]))⟩, h.2, other⟩⟩
  rintro (e | e) <;> rw [e, log_negPower]; · linarith [top x h.1 h.2.1]
  have le (j) : ‖gap M j (a i j) x‖₊ ≤ pw (ρ j) := (eq_or_ne j k).elim (· ▸ e.le.trans (negPower_anti (hρ k).2)) (h.2.2.2 j)
  linarith [ih x (.inl h.1) ⟨⟨h.2.1.1, h.2.1.2.1, fun j => (le j).trans (negPower_anti (hρ j).1)⟩, fun j o => by simpa [ρ, o] using le j⟩]

end SteinbergForms.Atom
