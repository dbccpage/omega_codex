import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.ShiftInvariance
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.ExactRows

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Slow
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Image Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late norm_hom)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground IsScalar Tower termwise_const)
open scoped FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M}
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
set_option quotPrecheck false in
local notation "𝕂" => Op (ground 𝓖).k.lin
local notation "𝔽" => Op (Sht (matrices L) n)
set_option maxHeartbeats 800000

variable {ι P : Type} [Fintype ι] [Fintype P] {η ε : ℝ} {D w : ℚ} {v : P → V} {j : Site ↪ Site}
local notation "Sec" => Graded.sec (sections M.X.Lim)

section
variable {R : Type} [OpField R] {a b σ τ q r : R}

theorem ratio_mul (h : ‖ev a * od σ - q‖ ≤ η) (k : ‖ev b * od τ - r‖ ≤ ε) : ‖ev (a * b) * od (σ * τ) - q * r‖ ≤ η + ε := by
  rw [map_mul, map_mul, (Variety.commute_evenEmbedding_oddEmbedding ..).mul_mul_mul_comm]; exact (Hall.IsRank.mul_sub_le ..).trans (add_le_add h k)

theorem ratio_one (σ : R) : ‖ev 1 * od σ - od σ‖ ≤ 0 := by simp

theorem lift_ev (J) (a : R) : moveHom (Layer.lift J) (ev a) = ev (moveHom J a) := by
  simp only [ev, moveHom_apply, Variety.move_move']; congr 1; ext1; simp

theorem moveHom_lift_od (J) (a : R) : moveHom (Layer.lift J) (od a) = od a := by
  simp only [od, moveHom_apply, Variety.move_move']; congr 1; ext1; simp

theorem move_scalar (h : IsScalar a) (J) : moveHom J a = a := let ⟨_, e⟩ := exists_move_eq J a; e.trans (h.fixed _)

theorem exists_fresh {α : Type} [MulAction Laurent.Sym α] [Nominal α] (x : α) : ∃ j : Site ↪ Site, (∀ s, j s ∈ Set.range odd) ∧ Lies (.range j)ᶜ x ∧ Lies (.range (j.trans even))ᶜ x := by
  obtain ⟨S, c, l⟩ := exists_lies x
  obtain ⟨j, off⟩ := exists_sites_embedding ((c.union (c.preimage even.injective)).preimage odd.injective)
  exact ⟨((Function.Embedding.sectR 0 Site).trans j).trans odd, fun _ => ⟨_, rfl⟩, l.mono (by rintro _ m ⟨s, rfl⟩; exact off _ (.inl m)), l.mono (by rintro _ m ⟨s, rfl⟩; exact off _ (.inr m))⟩

theorem fresh_comm (h : Lies (.range (j.trans even))ᶜ a) (z : R) : Commute a (ev (moveHom j z)) := by
  simpa only [ev, moveHom_apply, Variety.move_move'] using (fresh_apart h z).commute

end

variable (V) in
def level : V →+ ℝ × ℝ := .mk' (fun v => (v.1 0, ∫ x, v.1 x)) fun u v => Prod.ext rfl (MeasureTheory.integral_add u.1.integrable v.1.integrable)

omit [NeZero n] [NeZero (2 * frank n - 2)] in
theorem level_theta {u : V} (m : u.1 ∈ thetas n) (D : ℚ) : level V (D • u) = D • 1 := (map_rat_smul ..).trans (congrArg _ (Prod.ext m.2.1 m.2.2))

theorem exists_scalar (p : 0 < D) : ∃ s ∈ Sec D, IsScalar s := by
  obtain ⟨_, _, ⟨u, m, -⟩, -⟩ := M.scalars p.le ▸ M.X.tower.nonempty (a := fun _ => D) fun _ => p
  exact ⟨_, Layer.mono_sec p.le m, isScalar_mono _⟩

theorem exists_unit_near {a q : M.X.Lim} (p : 0 < D) (m : q ∈ Sec D) (u : IsUnit a) (h : ‖a - q‖ ≤ η) : ∃ s ∈ Sec D, IsUnit s ∧ ‖a - s‖ ≤ η + η := by
  obtain ⟨_, mθ, ⟨θ, rfl⟩, -⟩ := exists_scalar (M := M) p
  obtain ⟨c, mc, small, unit⟩ := exists_complete (θ⁻¹.1 * q)
  refine ⟨q + θ * c, add_mem m (mul_const_mem mθ mc), by simpa [mul_add] using θ.isUnit.mul unit, ?_⟩
  rw [← sub_sub]; refine norm_sub_le_of_le h ((rank_mul_le_right ..).trans ?_)
  linarith [rank_unit_mul θ⁻¹.isUnit q, isUnit_iff_rank.1 u, norm_sub_norm_le a q]

theorem exists_common {a : ι → M.X.Lim} (p : 0 < w) (h : ∀ l, ∃ σ ∈ Sec (w / (Fintype.card ι + 1)), ∃ τ ∈ Sec (w / (Fintype.card ι + 1)), IsUnit σ ∧ ‖ev (a l) * od σ - τ‖ ≤ η) :
    ∃ σ ∈ Sec w, IsUnit σ ∧ ∀ l, ∃ τ ∈ Sec w, ‖ev (a l) * od σ - τ‖ ≤ η := by
  suffices ∀ s : Finset ι, ∃ σ ∈ Sec ((s.card + 1) * (w / (Fintype.card ι + 1))), IsUnit σ ∧ ∀ l ∈ s, ∃ τ ∈ Sec ((s.card + 1) * (w / (Fintype.card ι + 1))), ‖ev (a l) * od σ - τ‖ ≤ η by
    simpa only [Finset.card_univ, mul_div_cancel₀ w (Nat.cast_add_one_ne_zero _), Finset.mem_univ, true_imp_iff] using this .univ
  intro s
  induction s using Finset.cons_induction with
  | empty => exact (exists_scalar (by positivity)).imp fun _ h => ⟨h.1, h.2.1, by simp⟩
  | cons l s n i =>
    obtain ⟨σ, m, u, i⟩ := i
    obtain ⟨σ', m', τ, mτ, u', near⟩ := h l
    rw [Finset.card_cons, Nat.cast_succ, add_one_mul]
    refine ⟨_, Graded.mul_mem _ m m', u.mul u', (Finset.forall_mem_cons ..).2 ⟨⟨_, Graded.mul_mem _ (Image.move_mem odd m) mτ, by simpa using! ratio_mul (ratio_one σ) near⟩, fun l k => ?_⟩⟩
    obtain ⟨τ, mτ, near⟩ := i l k
    exact ⟨_, Graded.mul_mem _ mτ (Image.move_mem odd m'), by simpa using! ratio_mul near (ratio_one σ')⟩

variable (M) in
theorem exists_tame {ψ : ι → V} (flat : ∀ l, level V (ψ l) = 0) : ∃ f : ι → ℕ → 𝔽, (∀ l, (∀ i, IsUnit (f l i)) ∧
    (UltraPower.mk late fun i => M.x (-ψ l) * Variety.emb 𝔽 M.X.F (f l i)) ∈ Blur.sec M.X.Lim 0) ∧ ∀ w > 0, ∀ η > 0, ∀ᶠ i in late, ∃ σ ∈ Sec w, IsUnit σ ∧
      ∀ l, ∃ τ ∈ Sec w, ‖ev (Diagonal.mono M (-ψ l) * UltraPower.diag late (Variety.emb 𝔽 M.X.F (f l i))) * od σ - τ‖ ≤ η := by
  have one (l) : ∃ f : ℕ → 𝔽, ((∀ i, IsUnit (f i)) ∧ (UltraPower.mk late fun i => M.x (-ψ l) * Variety.emb 𝔽 M.X.F (f i)) ∈ Blur.sec M.X.Lim 0) ∧ ∀ w > 0, ∀ η > 0, ∀ᶠ i in late,
      ∃ σ ∈ Sec w, ∃ τ ∈ Sec w, IsUnit σ ∧ ‖ev (UltraPower.diag late (M.x (-ψ l) * Variety.emb 𝔽 M.X.F (f i))) * od σ - τ‖ ≤ η := by
    obtain e | ne := eq_or_ne (ψ l) 0
    · refine ⟨1, ⟨fun _ => isUnit_one, by simpa [e, ← Pi.one_def] using Blur.const_mem (one_mem (consts M.X.Lim))⟩, fun w p η q => .of_forall fun _ => ?_⟩
      obtain ⟨s, m, c⟩ := exists_scalar (M := M) p
      exact ⟨s, m, s, m, c.1, by simpa [e, c.odd_eq_self] using q.le⟩
    let φ : Exponent n := ⟨ψ l, congrArg Prod.fst (flat l), congrArg Prod.snd (flat l)⟩
    replace ne : φ ≠ 0 := fun e => ne (Subtype.ext (congrArg Exponent.val e))
    exact ⟨fun i => Volume.ofMap (𝓖.u φ i).rep.1, ⟨fun i => (𝓖.u φ i).rep.isUnit.map Volume.ofMap, M.unit (ψ := φ) (ψ l).2 ne⟩, fun w p η q => M.tame (ψ := φ) (ψ l).2 ne p q⟩
  choose f unit tame using one
  exact ⟨f, unit, fun w p η q => (eventually_all.2 fun l => tame l (w / (Fintype.card ι + 1)) (by positivity) η q).mono fun i h => exists_common p (by
    simpa only [map_mul (UltraPower.diag late)] using! h)⟩

variable (M) in
structure Split (e : V) (D : ℚ) (v : P → V) (σ u z : M.X.Lim) (b q : P → M.X.Lim) : Prop where
  bare (p : P) : b p ∈ bare M
  mem (p : P) : q p ∈ Sec D
  dvd (p : P) : u ∣ ev (Diagonal.mono M e * (Diagonal.mono M (v p) * b p)) * od σ - q p
  sum : Diagonal.mono M e * ∑ p, Diagonal.mono M (v p) * b p = z

namespace Split
variable {e : V} {σ u z : M.X.Lim} {b q : P → M.X.Lim} (h : Split M e D v σ u z b q)
include h

theorem move (J) : Split M e D v σ (moveHom (Layer.lift J) u) (moveHom J z) (moveHom J <| b ·) (moveHom (Layer.lift J) <| q ·) :=
  ⟨fun p => move_bare J (h.1 p), fun p => Image.move_mem _ (h.2 p), fun p => by
    simpa only [map_sub, map_mul (moveHom _), lift_ev, moveHom_lift_od, move_scalar (isScalar_mono _)] using map_dvd (moveHom (Layer.lift J)) (h.3 p),
      by simp only [← h.4, map_mul, map_sum, move_scalar (isScalar_mono _)]⟩

theorem total : u ∣ ev z * od σ - ∑ p, q p := by
  rw [← h.4, Finset.mul_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.dvd_sum fun p _ => h.3 p

theorem shift (off : Lies (.range (j.trans even))ᶜ u) (S : P → M.X.Lim) :
    ‖ev (Diagonal.mono M e * ∑ p, moveHom j (S p) * (Diagonal.mono M (v p) * b p)) * od σ - ∑ p, ev (moveHom j (S p)) * q p‖ ≤ ‖u‖ := by
  choose c eq using h.3
  refine le_of_eq_of_le (congrArg _ ?_) (rank_mul_le_left u (∑ p, ev (moveHom j (S p)) * c p))
  rw [Finset.mul_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [(fresh_comm off _).left_comm, ← eq, ((isScalar_mono e).commute _).left_comm, map_mul ev, mul_sub, mul_assoc]

end Split

theorem pad_level (p : 0 < D) : ∀ᶠ i in late, ∀ s ∈ M.X.tower.pad (fun _ => D) i, ∃ v b, level V v = D • 1 ∧ M.x v * Variety.emb 𝔽 M.X.F b = s := by
  obtain ⟨_, _, _, _, i, H, -, val, Θ, _, _, B, f, -, ex, -, -, -, scalars, pad, narrow, -⟩ := M.made
  have flat (φ) : level V (i φ) = 0 := Prod.ext (by simp [level, val]) (by simp [level, val])
  obtain ⟨c, m⟩ := M.X.tower.nonempty (a := fun _ => D) fun _ => p
  obtain ⟨_, ⟨u, mu, rfl⟩, rfl⟩ := M.scalars p.le ▸ m
  obtain ⟨φ₀, -, e⟩ := scalars ▸ m
  refine (narrow 0).mono fun k ⟨g, _, _, sub, _⟩ s m => ?_
  rw [pad, True.Polar.pad, ite_eq_left (show True.Pos fun _ : Unit => D from fun _ => p)] at m
  obtain ⟨_, ⟨_, ⟨φ, -, rfl⟩, b, m, rfl⟩, rfl⟩ := m
  obtain ⟨a, -, eb⟩ := sub ⟨b, m, rfl⟩
  refine ⟨D • u + i (φ - φ₀ + a.1), g⁻¹ • a.2, by rw [map_add, flat, add_zero, level_theta mu], ?_⟩
  simp only [ex, AddChar.compAddMonoidHom_apply] at e eb ⊢
  rw [← inv_smul_eq_iff.2 eb, M.x.map_add_eq_mul, ← e, smul_mul', (M.scalar _).2, map_smul, mul_assoc (Θ _), ← M.x.map_add_eq_mul, ← map_add, ← add_assoc, add_sub_cancel, map_add,
    M.x.map_add_eq_mul]; simp only [mul_assoc]

variable (M) in
theorem exists_split {o : V} (mo : o.1 ∈ thetas n) (p : 0 < D) (pw : 0 < w) (pη : 0 < η) : ∀ᶠ i in late, ∃ σ ∈ Sec w, IsUnit σ ∧ ∀ (g : Laurent.Sym) e, level V e = D • 1 →
    ∃ (P : Type) (_ : Fintype P) (v : P → V) (u : _), ‖u‖ ≤ η ∧ (∀ p, level V (v p) = 0) ∧
      ∀ z ∈ Submodule.span (𝕂)ᵐᵒᵖ ((g • ·) '' (M.X.tower.pad (fun _ => D) i ∪ {M.x (D • o)})), ∃ b q, Split M e (D + w) v σ u (UltraPower.diag late z) b q := by
  filter_upwards [pad_level (M := M) p, ((M.X.tower.above_self.terms (a := fun _ => D) fun _ => p).union (Tower.terms_of_mem (z := fun _ => M.x (D • o))
    (Layer.mono_sec p.le mo))).exact (w := fun _ => w) (fun _ => (M.X.tower.finite ..).union (Set.finite_singleton _)) (fun _ => pw) (fun _ => add_pos p pw) pη]
    with i pad ⟨σ, m, unit, u, small, near⟩
  refine ⟨σ, m, unit, fun g e le => ?_⟩
  replace pad (s) (m : s ∈ M.X.tower.pad (fun _ => D) i ∪ {M.x (D • o)}) := m.elim (pad s) fun e => ⟨_, 1, level_theta mo D, by rw [e, map_one, mul_one]⟩
  have := ((M.X.tower.finite (fun _ => D) i).union (Set.finite_singleton (M.x (D • o)))).fintype
  generalize M.X.tower.pad (fun _ => D) i ∪ _ = N at *
  choose v b lv eq using fun s : N => pad s s.2
  choose q mq near using fun s : N => near s s.2
  refine ⟨N, this, (v · - e), moveHom (Layer.lift g.toEmbedding) u, (norm_hom ..).trans_le small, by simp [lv, le], fun z m => ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (Set.image_eq_range .. ▸ m)
  have term (s c) : Diagonal.mono M e * (Diagonal.mono M (v s - e) * (UltraPower.diag late (Variety.emb 𝔽 M.X.F (b s)) * c)) = UltraPower.diag late s.1 * c := by
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, add_sub_cancel, ← eq, map_mul, mul_assoc]; rfl
  have split : Split M e (D + w) (v · - e) σ u _ (fun s => UltraPower.diag late (Variety.emb 𝔽 M.X.F (b s)) * cst M (g⁻¹ • (c s).unop)) fun s => q s * ev (cst M (g⁻¹ • (c s).unop)) :=
    ⟨fun _ => mul_mem ⟨_, rfl⟩ (cst_bare _), fun s => mul_const_mem (mq s) (Layer.moveConsts even ⟨_, cst_const _⟩).2, fun s => by
      rw [term, map_mul ev, (Variety.commute_evenEmbedding_oddEmbedding ..).right_comm, ← sub_mul]; exact (near s).mul_right _, rfl⟩
  refine ⟨_, _, { split.move g.toEmbedding with sum := (split.move _).4.trans ((move_eq (g := g) _ (Nominal.lies _) fun _ _ => rfl).trans ?_) }⟩
  simp only [Finset.mul_sum, term, Finset.smul_sum, smul_mul', ← map_smul, smul_inv_smul, map_sum]
  exact Finset.sum_congr rfl fun _ _ => (map_mul (UltraPower.diag late) ..).symm

variable (M) in
structure UnitApproximation (w : ℚ) (η : ℝ) where
  (W s σ : M.X.Lim)
  mem : s ∈ Sec w ∧ IsUnit s
  den : σ ∈ Sec w ∧ IsUnit σ
  near : ‖ev W * od σ - s‖ ≤ η

theorem diag_mul {R : Type} [OpField R] [DecidableEq ι] {E : ι → ι → R} (units : Hall.IsUnits E) (f : ι → R) (a b c) :
    (∑ u, ev (E u u) * od (f u)) * (ev (E a b) * od c) = ev (E a b) * od (f a * c) ∧ ev (E a b) * od c * ∑ u, ev (E u u) * od (f u) = ev (E a b) * od (c * f b) := by
  have comm (a b c d : R) := (Variety.commute_evenEmbedding_oddEmbedding c b).symm.mul_mul_mul_comm (ev a) (od d)
  simp only [Finset.sum_mul, Finset.mul_sum, comm, ← map_mul, units.mul, apply_ite ev, map_zero, ite_mul, zero_mul]; simp

theorem exists_wing [DecidableEq ι] {E : ι → ι → M.X.Lim} (units : Hall.IsUnits E) (const : ∀ a b, E a b ∈ consts M.X.Lim) {ψ : ι → V} (flat : ∀ l, level V (ψ l) = 0) (pw : 0 < w)
    (pη : 0 < η) : ∃ (X : UnitApproximation M w η) (f : ι → bare M), X.W = ∑ u, ev (E u u) * od (Diagonal.mono M (-ψ u) * f u) := by
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt (half_pos pη) (Fintype.card ι)
  obtain ⟨f, unit, tame⟩ := exists_tame M flat
  obtain ⟨i, σ, mσ, uσ, tame⟩ := (tame w pw δ pδ).exists
  choose τ mτ near using tame
  choose t e using fun l => (isScalar_mono (M := M) (-ψ l)).1.mul ((((unit l).1 i).map (Variety.emb 𝔽 M.X.F)).map (UltraPower.diag late))
  have inv (t : ι → M.X.Limˣ) : (∑ u, ev (E u u) * od (t u).1) * ∑ u, ev (E u u) * od (t u)⁻¹.1 = 1 := by
    simp only [Finset.mul_sum, (diag_mul units _ _ _ _).1, Units.mul_inv, map_one, mul_one, ← map_sum, units.sum]
  obtain ⟨s, m, u, near⟩ := exists_unit_near (η := η / 2) (q := ∑ u, ev (ev (E u u)) * moveHom (Layer.lift odd) (τ u)) pw
    (sum_mem fun u _ => const_mul_mem (Layer.moveConsts even (Layer.moveConsts even ⟨_, const u u⟩)).2 (Image.move_mem _ (mτ u))) 
    (((Units.isUnit ⟨_, _, inv t, inv t⁻¹⟩).map ev).mul (uσ.map od)) (by
      dsimp only; rw [map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine (norm_sum_le_of_le _ (n := fun _ => δ) fun u _ => ?_).trans (by simpa using small.le)
      rw [map_mul ev, mul_assoc, ← mul_sub, e]
      refine (rank_mul_le_right ..).trans (le_of_eq_of_le ?_ ((norm_hom (moveHom (Layer.lift odd)) _).trans_le (near u)))
      rw [map_sub, map_mul (moveHom _), lift_ev, moveHom_lift_od]; rfl)
  exact ⟨⟨_, s, σ, ⟨m, u⟩, ⟨mσ, uσ⟩, near.trans_eq (add_halves η)⟩, fun u => ⟨_, f u i, rfl⟩, by simp only [e]; rfl⟩

variable (M) in
structure Shifts (v : P → V) (ε : ℝ) extends Box v ε where
  E : Fin (toBox.n + 1) → Fin (toBox.n + 1) → 𝕂
  units : Hall.IsUnits E
  wings : ∀ w > 0, ∀ η > 0, ∃ X Y : UnitApproximation M w η, ∀ p, X.W * (cst M (toBox.shift E p) * Diagonal.mono M (v p)) * Y.W ∈ bare M

theorem map_units {K R : Type} [OpField K] [OpField R] [DecidableEq ι] {E : ι → ι → K} (h : Hall.IsUnits E) (f : K →+* R) : Hall.IsUnits (f <| E · ·) :=
  ⟨by simp [← map_mul, h.mul, apply_ite f], by rw [← map_sum, h.sum, map_one]⟩

variable (M) in
theorem nonempty_shifts (flat : ∀ p, level V (v p) = 0) (pε : 0 < ε) : Nonempty (Shifts M v ε) := by
  obtain ⟨B⟩ := nonempty_box v pε
  obtain ⟨E, units, -⟩ := Models.exists_units (OpHom.id 𝕂) (Fin (B.n + 1)) ∅ Set.finite_empty
  have pos (u) : level V (B.pos u) = 0 := AddSubmonoid.closure_le (S := AddMonoidHom.mker (level V)).2 (Set.range_subset_iff.2 flat) (B.mem u)
  refine ⟨B, _, map_units units ev, fun w pw η pη => ?_⟩
  have units : Hall.IsUnits (cst M <| E · ·) := map_units units (cst M).toRingHom
  obtain ⟨X, f, x⟩ := exists_wing units (fun _ _ => cst_const _) pos pw pη
  obtain ⟨Y, g, y⟩ := exists_wing units (fun _ _ => cst_const _) (ψ := (-B.pos ·)) (by simp [pos]) pw pη
  refine ⟨X, Y, fun p => ?_⟩
  simp only [Box.shift, map_sum, Finset.sum_mul, Finset.mul_sum, Variety.map_ev]
  refine sum_mem fun j m => ?_
  rw [← (isScalar_mono (M := M) (v p)).odd_eq_self, x, (diag_mul units ..).1, y, (diag_mul units ..).2, ← ((isScalar_mono (v p)).commute _).right_comm,
    ((isScalar_mono (- -B.pos j)).commute _).symm.mul_mul_mul_comm, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, B.eq p j m, show -(B.pos j + v p) + v p + - -B.pos j = 0 by abel,
    AddChar.map_zero_eq_one, one_mul]
  exact mul_mem (move_bare _ (cst_bare _)) (move_bare _ (f _ * g j).2)

namespace UnitApproximation
variable (X Y : UnitApproximation M w η) (j)

def sec : M.X.Lim := moveHom (Layer.lift j) X.s

theorem sec_mem : X.sec j ∈ Sec w := Image.move_mem _ X.mem.1

theorem unit : IsUnit (X.sec j) := X.mem.2.map _

theorem ratio : ‖ev (moveHom j X.W) * od X.σ - X.sec j‖ ≤ η := by
  simpa only [map_sub, map_mul, lift_ev, moveHom_lift_od] using! (norm_hom (moveHom (Layer.lift j)) _).trans_le X.near

theorem apart {c : M.X.Lim} (off : Lies (.range j)ᶜ c) : X.sec j ⫫ ev c := (fresh_apart ((lies_move even off).mono (by
  rintro _ ⟨s, m, rfl⟩ ⟨t, e⟩; obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t <;> simp_all)) _).symm

theorem bare {S b : P → M.X.Lim} (h : ∀ p, X.W * (S p * Diagonal.mono M (v p)) * Y.W ∈ Slow.bare M) (mb : ∀ p, b p ∈ Slow.bare M) (off : Lies (.range j)ᶜ b) :
    moveHom j X.W * (∑ p, moveHom j (S p) * (Diagonal.mono M (v p) * b p)) * moveHom j Y.W ∈ Slow.bare M := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine sum_mem fun p _ => Set.mem_of_eq_of_mem ?_ (mul_mem (move_bare j (h p)) (mb p))
  simp only [← moveHom_apply, map_mul, move_scalar (isScalar_mono _), mul_assoc]
  rw [moveHom_apply j Y.W, (fresh_apart (off.apply p) _).commute]

end UnitApproximation
end FormsAsCovers.Summit.Robustness.Slow
