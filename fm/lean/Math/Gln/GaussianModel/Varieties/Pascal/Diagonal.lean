import Gln.GaussianModel.Varieties.Pascal.FramedLine

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations Filter Finset Matrix RankTwoForms.Planes
open RankTwoForms.Integers.Pascal.Intrinsic hiding step_eq_ker rk_step dist_step step_anti
open Maass (Scale AllFields)
open GaussianFoundations.Motives (Qbar)
open scoped Polynomial Kronecker

section
variable {I α β : Type*} [Lattice α] [OrderBot α] [Lattice β] [OrderBot β] (X Y : Option Qbar → ℕ → α) (n c : ℕ)

def diagonal : α := (range (n - 3)).sup fun w => stair X Y none none (w + 4) ⊓ stair X Y (some 0) (some 0) w ⊓ stair X Y (some 1) (some 1) (c + 5)

theorem diagonal_comm : diagonal X Y n c = diagonal Y X n c := by
  have (X Y : Option Qbar → ℕ → α) o w : stair X Y o o w ≤ stair Y X o o w :=
    Finset.sup_le fun k m => le_sup_of_le (b := w - k) (by grind) (by rw [Nat.sub_sub_self (by grind), inf_comm])
  simp only [diagonal, fun o w => (this X Y o w).antisymm (this ..)]

theorem diagonal_rel (P : (I → α) → β → Prop) {X Y : I → Option Qbar → ℕ → α} {X' Y'} (bot : P (fun _ => ⊥) ⊥)
    (sup : ∀ {x y x' y'}, P x x' → P y y' → P (fun i => x i ⊔ y i) (x' ⊔ y')) (inf : ∀ {x y x' y'}, P x x' → P y y' → P (fun i => x i ⊓ y i) (x' ⊓ y'))
    (h : ∀ o k, (o, 0) ∈ Pascal.tripod → P (X · o k) (X' o k) ∧ P (Y · o k) (Y' o k)) : P (fun i => diagonal (X i) (Y i) n c) (diagonal X' Y' n c) := by
  have sum {x : I → ℕ → α} {x' : ℕ → β} (s : Finset ℕ) (h : ∀ k, P (x · k) (x' k)) : P (fun i => s.sup (x i)) (s.sup x') := by
    induction s using Finset.cons_induction with
    | empty => exact bot
    | cons a s _ ih => simpa only [sup_cons] using sup (h a) ih
  have stair o w m : P (fun i => stair (X i) (Y i) o o w) (stair X' Y' o o w) := sum _ fun _ => inf (h o _ m).1 (h o _ m).2
  exact sum _ fun _ => inf (inf (stair _ _ (.inl rfl)) (stair _ _ (.inr (.inl rfl)))) (stair _ _ (.inr (.inr rfl)))

end

section
variable {B : Submodule Qbar Qbar[X][X]} {d n c : ℕ}

local notation "𝐗" => fst (RingHom.id Qbar) B d
local notation "𝐘" => snd (RingHom.id Qbar) B d

theorem inf_diagonal : 𝐗 none c ⊓ diagonal 𝐗 𝐘 n c ≤ ⊥ := by
  have : diagonal 𝐗 𝐘 n c ≤ blocks d (1 : Qbar) 0 1 fun i _ => c ≤ i := Finset.sup_le fun w _ f ⟨⟨p, q⟩, s⟩ => mem_terms.2 fun i j h => by
    obtain ⟨k, l, t, x, y, z, e⟩ := exists_terms one_ne_zero h
    have := Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right (c := d) e)
    have := mem_terms.1 (total_le p) _ _ z
    have := mem_terms.1 (order_le (r := 1) (m := 0) (by simp) q) _ _ y
    have := mem_terms.1 (order_le (r := 1) (m := 0) (by simp) s) _ _ x
    beta_reduce at *; omega
  have low : 𝐗 none c ≤ blocks d (1 : Qbar) 0 1 fun i _ => i < c := inf_le_right.trans (blocks_le (by grind [Has, RingHom.id_apply]))
  exact (inf_le_inf low this).trans (blocks_inf.le.trans (blocks_cover (by omega)))

variable (box : blocks d 0 0 0 (· < n ∧ · < n) ≤ B)
include box

theorem le_diagonal (b : Qbar) : (blocks d 1 0 b fun i j => c + 6 ≤ i ∧ i + j + 4 ≤ n) ≤ diagonal 𝐗 𝐘 n c :=
  le_trans (b := blocks d (1 : Qbar) 0 0 fun i j => c + 6 ≤ i ∧ i + j + 4 ≤ n) (blocks_le (by grind [Has, RingHom.id_apply])) <| blocks_cover fun i j _ => le_sup_of_le (b := i + j - 1) (by grind) <|
    le_inf (le_inf ((le_total (r := 1) (m := 0) (b := 0) box (by omega)).trans' (blocks_le (by grind [Has, RingHom.id_apply]))) ((le_order (r := 1) (m := 0) box (by simp)).trans' (blocks_le (by grind [Has, RingHom.id_apply]))))
      ((le_order (r := 1) (m := 0) box (by simp)).trans' (blocks_le (by grind [Has, RingHom.id_apply])))

theorem le_sup_diagonal (o a) :
    𝐗 o a ⊓ (𝐗 none (n - (c + 4)) ⊓ 𝐘 none c) ≤ 𝐘 o (o.elim (a + (c + 6)) fun _ => a - (c + 6)) ⊓ 𝐗 none (c + 6) ⊔ diagonal 𝐗 𝐘 n c := by
  have p : 𝐗 o a ≤ blocks d (0 : Qbar) (o.getD 0) (o.getD 0) fun i _ => Has o a i :=
    inf_le_right.trans (by cases o <;> exact blocks_le (by simp only [Has, Option.getD, Option.elim, RingHom.id_apply, zero_mul, one_mul, zero_add, add_zero]; grind))
  have q : 𝐗 none (n - (c + 4)) ⊓ 𝐘 none c ≤ blocks d (0 : Qbar) (o.getD 0) (o.getD 0) (· + c + 4 < n ∧ · < c) := (fst_inf_snd ..).trans (blocks_le (by grind [Has, RingHom.id_apply]))
  refine (inf_le_inf p q).trans (blocks_inf.le.trans ?_)
  refine le_trans (b := blocks d (1 : Qbar) 0 (o.getD 0) fun i j => i + j + 4 ≤ n ∧ o.elim (i + j < a + c) fun _ => a ≤ i + j + 1)
    (by cases o <;> exact blocks_le (by simp only [Has, Option.getD, Option.elim, RingHom.id_apply, zero_mul, one_mul, zero_add, add_zero]; grind)) (blocks_cover fun i j h => ?_)
  by_cases c + 6 ≤ i
  · exact le_sup_of_le_right ((le_diagonal box (o.getD 0)).trans' (blocks_le (by grind [Has, RingHom.id_apply])))
  cases o <;> simp only [Option.elim] at h <;>
    exact le_sup_of_le_left (le_inf (le_inf (le_trans (blocks_le (by grind [Has, RingHom.id_apply])) box) (blocks_le (by grind [Has, RingHom.id_apply]))) (le_inf (le_trans (blocks_le (by grind [Has, RingHom.id_apply])) box) (blocks_le (by grind [Has, RingHom.id_apply]))))

end

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {M : Width τ} [M.Linear] (F G : Frame W M) {n : ℕ}

def grid {α : Type} (A : Mark → α) (n : ℕ) (o : Option Qbar) (k : ℕ) : α := A (o, k / n)

theorem diagonal_step (dis : Disjoint F.sites G.sites) (n0 : (0 : ℝ) < n) (c) : let X := grid (step F.toActs) n; let Y := grid (step G.toActs) n
    X none c ⊓ diagonal X Y n c ≤ ⊥ ∧
      ∀ o a, X o a ⊓ (X none (n - (c + 4)) ⊓ Y none c) ≤ Y o (o.elim (a + (c + 6)) fun _ => a - (c + 6)) ⊓ X none (c + 6) ⊔ diagonal X Y n c := by
  intro X Y
  obtain ⟨H, prod⟩ := exists_product F G dis
  obtain ⟨d, r, fit⟩ : ∃ d, M.Ratio d (n : ℝ)⁻¹ ∧ ∀ i, n * d i ≤ M i :=
    ⟨_, M.ratio_len (by positivity), fun i => mod_cast (le_inv_mul_iff₀ n0).1 (Nat.floor_le (a := (n : ℝ)⁻¹ * M i) (by positivity))⟩
  have pos : ∀ᶠ i in τ.𝒰, 0 < d i := (r.eventually_const_lt (inv_pos.2 n0)).mono fun i h => Nat.pos_of_ne_zero fun e => by simp [e] at h
  let B i := LinearMap.range (poly (K := Qbar) (M i))
  let P (Y : τ → Submodule Qbar Qbar[X][X]) Z := (∀ i, Y i ≤ B i) ∧ H.Rep (plane M) (fun i => (Y i).comap (poly (M i))) Z
  have inf {x y x' y'} (h : P x x') (k : P y y') : P (fun i => x i ⊓ y i) (x' ⊓ y') := ⟨fun i => inf_le_left.trans (h.1 i), h.2.inf k.2⟩
  have sup {x y x' y'} (h : P x x') (k : P y y') : P (fun i => x i ⊔ y i) (x' ⊔ y') := ⟨fun i => sup_le (h.1 i) (k.1 i), (h.2.sup k.2).congr (.of_forall fun i => by
    refine (Submodule.comap_map_eq_self (f := poly (M i)) (le_sup_of_le_left (LinearMap.ker_le_comap _))).symm.trans ?_
    rw [Submodule.map_sup, Submodule.map_comap_eq_self (h.1 i), Submodule.map_comap_eq_self (k.1 i)])⟩
  have le {x y x' y'} (h : P x x') (k : P y y') (l : ∀ i, blocks (d i) 0 0 0 (· < n ∧ · < n) ≤ B i → x i ≤ y i) : x' ≤ y' :=
    h.2.le k.2 (pos.mono fun i p => Submodule.comap_mono (l i (blocks_le_range _ p (fit i))))
  have base o k : P (fun i => fst (.id Qbar) (B i) (d i) o k) (X o k) ∧ P (fun i => snd (.id Qbar) (B i) (d i) o k) (Y o k) := by
    have s (F : Frame W M) := step_eq_ker F o (n := (k * d ·)) (t := k / n) (by simpa [Width.Ratio, div_eq_mul_inv, mul_assoc] using r.const_mul (k : ℝ))
    have top : H.sub (plane M) = ⊤ := top_unique fun x _ => by
      have := (prod _ .one).1
      simp only [one_kronecker_one, F.act_one] at this
      simp [Acts.mem_sub, this]
    have ker {a b} (h : Entries Adm a) (h' : Entries Adm b) := Acts.Rep.ker H.toActs (plane M) (plane M) (h.kronecker h' fun _ _ => RingClosed.mul)
    have has {i} (p : 0 < d i) u : Has o (k * d i) u ↔ Has o k (u / d i) := by cases o <;> simp [Nat.div_lt_iff_lt_mul p, Nat.le_div_iff_mul_le p]
    have u := ker (s F).1 .one
    have v := ker .one (s F).1
    rw [(prod _ (s F).1).1, top, top_inf_eq, ← (s F).2] at u
    rw [(prod _ (s F).1).2, top, top_inf_eq, ← (s G).2] at v
    refine ⟨⟨fun _ => inf_le_left, u.congr (pos.mono fun i p => ?_)⟩, fun _ => inf_le_left, v.congr (pos.mono fun i p => ?_)⟩ <;>
      rw [← outside_zero, ker_outside] <;> simp only [fst, snd, blocks, has p, or_false, false_or, Submodule.comap_inf, B, ← Submodule.map_top,
        Submodule.comap_map_eq, top_sup_eq, top_inf_eq, RingHom.id_apply]
  have bot : P (fun _ => ⊥) ⊥ := by
    convert (base none 0).1
    · exact .symm (bot_unique (inf_le_right.trans (terms_le (by simp))))
    · simp [X, grid, step]
  have e := diagonal_rel n c P bot sup inf fun o k _ => base o k
  exact ⟨le (inf (base ..).1 e) bot fun _ _ => inf_diagonal,
    fun o a => le (inf (base ..).1 (inf (base ..).1 (base ..).2)) (sup (inf (base ..).2 (base ..).1) e) fun _ b => le_sup_diagonal b o a⟩

theorem linkError_diagonal (dis : Disjoint F.sites G.sites) {c : ℕ} (large : 3 ≤ c) (m) : let X := step F.toActs; let Y := step G.toActs
    linkError (c : ℝ)⁻¹ (diagonal (grid X (c ^ 2)) (grid Y (c ^ 2)) (c ^ 2) c) (X (none, (c : ℝ)⁻¹)) (Y (none, (c : ℝ)⁻¹)) (X m) (Y m) ≤ 24 / c * (c : ℝ)⁻¹ := by
  have big : (3 : ℝ) ≤ c := mod_cast large
  have fit : c + 4 ≤ c ^ 2 := by nlinarith
  have unit : (c / (c ^ 2 : ℕ) : ℝ) = (c : ℝ)⁻¹ := by push_cast; field_simp
  have small : ((2 * c + 12) / (c ^ 2 : ℕ) * (c : ℝ)⁻¹ + 6 / (c ^ 2 : ℕ) : ℝ) ≤ 12 / c * (c : ℝ)⁻¹ := by push_cast; field_simp; linarith
  have n0 : (0 : ℝ) < (c ^ 2 : ℕ) := by positivity
  generalize c ^ 2 = n at *
  have size (F : Frame W M) : rk (step F.toActs (none, (c : ℝ)⁻¹)) = (c : ℝ)⁻¹ := by simp [rk_step, clamp, inv_le_one_of_one_le₀ (a := (c : ℝ)) (by linarith)]
  suffices ∀ F G : Frame W M, Disjoint F.sites G.sites → let X := step F.toActs; let Y := step G.toActs; let D := diagonal (grid X n) (grid Y n) n c
      X (none, (c : ℝ)⁻¹) ⊓ D = ⊥ ∧ exc (X m ⊓ Y (none, (c : ℝ)⁻¹) ⊔ D) (Y m ⊓ X (none, (c : ℝ)⁻¹) ⊔ D) ≤ 12 / c * (c : ℝ)⁻¹ by
    have a := this F G dis; have b := this G F dis.symm
    simp only [diagonal_comm (grid (step G.toActs) n)] at a b
    simp only [linkError, size, a.1, b.1, dist_eq_excess_add_excess, sub_self, abs_zero, rk_bot]; linear_combination a.2 + b.2
  intro F G dis X Y D
  obtain ⟨inj, le⟩ := diagonal_step F G dis n0 c
  refine ⟨unit ▸ bot_unique inj, ?_⟩
  obtain ⟨o, t⟩ := m
  simp only [X, Y, ← step_clamp_eq_step _ o t]; have z := (clamp_mem t).1; generalize clamp t = t at *
  have near (F : Frame W M) o {k : ℕ} {t r : ℝ} (h : |k - t * n| ≤ r) : dist (grid (step F.toActs) n o k) (step F.toActs (o, t)) ≤ r / n :=
    (dist_step F o).trans (by rwa [le_div_iff₀ n0, ← abs_of_pos n0, ← abs_mul, abs_of_pos n0, sub_mul, div_mul_cancel₀ _ n0.ne'])
  obtain ⟨a, lo, hi⟩ : ∃ a : ℕ, a ≤ t * n ∧ t * n < a + 1 := ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have h₁ := near F o (k := a) (t := t) (r := 1) (by grind)
  have h₂ := near F none (k := n - (c + 4)) (t := 1) (r := c + 4) (by push_cast [fit]; grind)
  have h₃ := near G o (k := o.elim (a + (c + 6)) fun _ => a - (c + 6)) (t := t) (r := c + 7) <| by
    cases o <;> dsimp only [Option.elim]
    · push_cast; grind
    obtain l | l := le_total a (c + 6)
    · rw [Nat.sub_eq_zero_of_le l]; rify at l; push_cast; grind
    · push_cast [l]; grind
  have h₄ := near F none (k := c + 6) (t := c / n) (r := 6) (by simp [n0.ne'])
  have i m m' : Indep (step F.toActs m) (step G.toActs m') := On.indep (on_step F m) (on_step G m') dis
  specialize le o a
  rw [show step F.toActs (none, 1) = ⊤ from F.polys_eq_top (by simp)] at h₂
  rw [← inf_assoc] at le; change _ ≤ _ ⊔ D at le; simp only [grid, unit] at le h₁ h₂ h₃ h₄
  rw [dist_comm] at h₁ h₂
  have times {X X' Q : L.Sub Unit} (h : Indep X Q) (h' : Indep X' Q) : dist (X ⊓ Q) (X' ⊓ Q) = dist X X' * rk Q := by simpa using dist_inf_pow h h'
  have u := (times (i (o, t) (none, (c : ℝ)⁻¹)) ((i ..).inf_left (i ..))).trans_le
    (mul_le_mul_of_nonneg_right (by simpa using (dist_inf_inf ..).trans (add_le_add h₁ h₂) : dist _ (X (o, a / n) ⊓ X (none, (n - (c + 4) : ℕ) / n)) ≤ (n : ℝ)⁻¹ + (c + 4) / n) (rk_nonneg _))
  have v := (times (i (none, (c : ℝ)⁻¹) _).symm (i _ _).symm).trans_le (mul_le_mul_of_nonneg_right h₃ (rk_nonneg _))
  replace v := (dist_triangle ..).trans (add_le_add ((dist_inf_inf ..).trans (add_le_add (dist_self _).le h₄)) v)
  rw [size] at u v
  have := (excess_triangle₄ ..).trans (add_le_add ((excess_le_dist₂ ..).trans u) ((excess_mono₃ le le_rfl).trans ((excess_sup_right_le ..).trans ((excess_le_dist₂ ..).trans v))))
  grw [excess_sup_le₂, excess_eq_zero₂.2 (le_sup_right : D ≤ _), this, ← small]; apply le_of_eq; ring

end GaussianVarieties.Pascal
