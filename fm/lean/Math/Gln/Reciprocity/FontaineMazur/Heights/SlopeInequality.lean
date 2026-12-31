import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.HarmonicFibre

open Finset NumberField ParabolicBundle ValuedModule RankModule RealFiltration
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Heights

variable {K G ι κ : Type} [Field K] [NumberField K] [Monoid G] [Fintype ι] [Fintype κ]
  {M : RankModule K} {action : M.Action G} {L : GlobalLattices action}
  {𝒟 : M.toValuedModule.SubspaceFamily}

section Cuts

def Cuts (d : SubspaceHeight L 𝒟) (ϱ : κ → ℝ) (P Q : (κ → M.Carrier) → Prop) (δ x : ℝ) : Prop :=
  ∀ S : M.Sub κ, S ∈ 𝒟 κ → (∀ ξ ∈ S, P ξ) → ∃ Z : M.Sub κ, Z ∈ 𝒟 κ ∧ (∀ ξ ∈ Z, ξ ∈ S ∧ Q ξ) ∧
    dim S ≤ dim Z + δ ∧ (dim Z + δ ≤ dim S → d.boxDeg ϱ S ≤ d.boxDeg ϱ Z + x)

variable {d : SubspaceHeight L 𝒟} {ϱ : κ → ℝ} {P Q P' Q' : (κ → M.Carrier) → Prop} {δ δ' x x' : ℝ}

theorem Cuts.mono (h : Cuts d ϱ P Q δ x) (hP : ∀ ξ, P' ξ → P ξ) (hQ : ∀ ξ, P' ξ → Q ξ → Q' ξ) :
    Cuts d ϱ P' Q' δ x := fun S mem hS => by
  obtain ⟨Z, a, b, c⟩ := h S mem fun ξ m => hP _ (hS ξ m)
  exact ⟨Z, a, fun ξ m => ⟨(b ξ m).1, hQ _ (hS _ (b ξ m).1) (b ξ m).2⟩, c⟩

theorem Cuts.trans (h : Cuts d ϱ P Q δ x) (h' : Cuts d ϱ Q Q' δ' x') :
    Cuts d ϱ P (fun ξ => Q ξ ∧ Q' ξ) (δ + δ') (x + x') := fun S mem hS => by
  obtain ⟨Z, a, b, c, e⟩ := h S mem hS
  obtain ⟨Z', a', b', c', e'⟩ := h' Z a fun ξ m => (b ξ m).2
  refine ⟨Z', a', by grind, by linarith, fun le => ?_⟩
  linarith [e (by linarith), e' (by linarith)]

theorem Cuts.all (level : ι → ℤ) {Q : ι → (κ → M.Carrier) → Prop} {δ x : ι → ℝ}
    (h : ∀ k, Cuts d ϱ (fun ξ => P ξ ∧ ∀ j, level j < level k → Q j ξ) (Q k) (δ k) (x k)) :
    Cuts d ϱ P (fun ξ => ∀ k, Q k ξ) (∑ k, δ k) (∑ k, x k) := by
  classical
  suffices ∀ I : Finset ι, (∀ c ∈ I, ∀ c', level c' < level c → c' ∈ I) →
      Cuts d ϱ P (fun ξ => P ξ ∧ ∀ k ∈ I, Q k ξ) (∑ k ∈ I, δ k) (∑ k ∈ I, x k) from
    (this univ (by simp)).mono (by simp) (by simp)
  intro I lower
  induction I using induction_on_max_value level with
  | empty => exact fun S mem hS => ⟨S, mem, by simp +contextual [hS], by simp, by simp⟩
  | insert c I hc maximal ih =>
    have below (c') (lt : level c' < level c) : c' ∈ I :=
      mem_of_mem_insert_of_ne (lower c (by simp) c' lt) (by grind)
    rw [sum_insert hc, sum_insert hc, add_comm, add_comm (x c)]
    exact ((ih fun k hk c' lt => below c' (lt.trans_le (maximal k hk))).trans
      ((h c).mono (by grind) fun _ _ => id)).mono (by simp) (by grind)

theorem Cuts.row (pos : ∀ k, 0 < ϱ k) (r : κ → 𝓞 K) {N b : ℝ}
    (small : ∀ k, house (r k : K) * ϱ k ≤ N * Real.exp b) {U V : M.Sub Unit} (hU : U ∈ 𝒟 Unit)
    (le : U ≤ V) :
    Cuts d ϱ (fun ξ => ∑ k, (r k : K) • ξ k ∈ V.toSubmodule)
      (fun ξ => ∑ k, (r k : K) • ξ k ∈ U.toSubmodule) (dim V - dim U)
      (d.deg V - d.deg U + b * (dim V - dim U) + (4 + Real.log (1 + Fintype.card κ * N))) := by
  intro S mem hS
  let t : Matrix Unit κ (𝓞 K) := .of fun _ => r
  have image : S.mapSup (t.mapAlgebraMap K) U ≤ V := fun y hy => by
    obtain ⟨ξ, hξ, z, hz, rfl⟩ := Sub.mem_mapSup.1 hy
    exact add_mem (hS ξ hξ) (le hz)
  have dims := dim_infComap S (t.mapAlgebraMap K) U
  rw [← Sub.mapSup_eq] at dims
  refine ⟨S.infComap (t.mapAlgebraMap K) U, d.isClosedUnderMatrices.infComap mem _ hU,
    fun ξ m => Sub.mem_infComap.1 m, by linarith [dim_mono image], fun full => ?_⟩
  have slope := d.slope_inequality_row (s := ∅) (r := t) (n := Fintype.card κ * N) (b := b) mem hU
    pos (by simpa [mul_assoc] using! sum_le_card_nsmul univ _ _ fun k _ => small k)
    (L.mapsLattices_pow t S 0)
  rw [eq_of_le_of_dim_le image (by linarith)] at slope
  simp [GlobalLattices.degreeChange] at slope
  linarith

theorem Cuts.coord (pos : ∀ k, 0 < ϱ k) (k : κ) {N : ℝ} (hN : 1 ≤ N) {U V : M.Sub Unit}
    (hU : U ∈ 𝒟 Unit) (le : U ≤ V) :
    Cuts d ϱ (fun ξ => ξ k ∈ V.toSubmodule) (fun ξ => ξ k ∈ U.toSubmodule) (dim V - dim U)
      (d.deg V - d.deg U + Real.log (ϱ k) * (dim V - dim U) +
        (4 + Real.log (1 + Fintype.card κ * N))) := by
  classical
  have eq (ξ : κ → M.Carrier) : ∑ j, (((if j = k then 1 else 0) : 𝓞 K) : K) • ξ j = ξ k := by
    rw [sum_eq_single k] <;> simp +contextual
  have := Cuts.row (d := d) pos (fun j => if j = k then 1 else 0) (N := N) (b := Real.log (ϱ k))
    (fun j => by
      have := pos k
      split_ifs with h <;> simp [h, house, Real.exp_log this] <;> nlinarith) hU le
  simpa only [eq] using this

theorem Cuts.total (pos : ∀ k, 0 < ϱ k) (h : Cuts d ϱ (fun _ => True) Q δ x)
    (zero : ∀ ξ, Q ξ → ξ = 0) (full : δ = Fintype.card κ) :
    ∑ k, Real.log (ϱ k) ≤ x + 2 * Fintype.card κ := by
  classical
  have top : (⊤ : M.Sub κ) ∈ 𝒟 κ := by
    simpa using d.isClosedUnderMatrices.finset_inf d.top_mem (∅ : Finset (M.Sub κ)) (A := id) (by simp)
  obtain ⟨Z, -, b, -, e⟩ := h ⊤ top (by simp)
  obtain rfl : Z = ⊥ := bot_unique fun ξ m => by rw [zero ξ (b ξ m).2]; exact zero_mem _
  have := (d.sum_log_le_boxDeg_top pos).trans (e (by simp [dim_top, dim_bot, full]))
  simp [Real.log_div, (pos _).ne'] at this
  nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) (Fintype.card κ)]

end Cuts

section Sums
variable {x w : M.Filtration} {R N Q : ℕ}

theorem sum_tail (hx : x.HasIntegerJumps R) (le : 2 * R ≤ N) (f : ℕ → M.Sub Unit → ℝ)
    (top : ∀ j, f j ⊤ = 0) :
    ∑ j ∈ range N, f j (x.step (R - j)) = ∑ j ∈ range (2 * R), f j (x.step (R - j)) := by
  refine (sum_subset (by simpa) fun j _ hj => ?_).symm
  have : (2 * R : ℝ) ≤ j := by simp at hj; exact_mod_cast hj
  rw [hx.isBounded.top _ (by linarith), top]

theorem sum_first (hx : x.HasIntegerJumps R) (le : 2 * R ≤ N) (χ : M.Sub Unit → ℝ) (bot : χ ⊥ = 0) :
    ∑ j ∈ range N, (χ ⊤ - χ (x.step (R - j))) = R * χ ⊤ - lovasz χ x := by
  rw [sum_tail hx le (fun _ S => χ ⊤ - χ S) (by simp), hx.lovasz_eq_sum bot]
  simp; ring

theorem sum_codim (hx : x.HasIntegerJumps R) (le : 2 * R ≤ N) :
    ∑ j ∈ range N, (1 - dim (x.step (R - j))) = R - x.mean := by
  rw [sum_tail hx le (fun _ S => 1 - dim S) (by simp [dim_top]), hx.mean_eq_sum]
  simp; ring!

theorem sum_odd (N : ℕ) : ∑ j ∈ range N, (2 * j + 1 : ℝ) = N ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_second (hx : x.HasIntegerJumps R) (le : 2 * R ≤ N) :
    ∑ j ∈ range N, (2 * j + 1) * (1 - dim (x.step (R - j))) = R ^ 2 - 2 * R * x.mean + ‖x‖ ^ 2 := by
  rw [sum_tail hx le (fun j S => (2 * j + 1) * (1 - dim S)) (by simp [dim_top]), hx.mean_eq_sum,
    hx.norm_sq_eq_sum]
  have (j : ℕ) (t : ℝ) : (2 * j + 1) * (1 - t) = (2 * j + 1) - 2 * R * t + (2 * (R - j) - 1) * t := by
    ring
  simp only [this]
  rw [sum_add_distrib, sum_sub_distrib, sum_odd, ← mul_sum]
  simp; ring!

theorem abel (f χ : ℕ → ℝ) (zero : f 0 = 0) (N : ℕ) : ∑ c ∈ range N, f c * (χ (c + 1) - χ c) =
    ∑ j ∈ range N, (f (j + 1) - f j) * (χ N - χ (j + 1)) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  convert sum_range_sub (fun j => f j * (χ j - χ N)) N using 2
  · ring
  · simp [zero]

theorem sum_joint (hx : x.HasIntegerJumps R) (hw : w.HasIntegerJumps Q) :
    ∑ i ∈ range (2 * R), ∑ j ∈ range (2 * Q + 1), (1 - dim (x.step (R - i) ⊔ w.step (Q - j))) =
      R * Q - R * w.mean - Q * x.mean + ⟪x, w⟫ := by
  have inner (S : M.Sub Unit) : ∑ j ∈ range (2 * Q + 1), (1 - dim (S ⊔ w.step (Q - j))) =
      Q * (1 - dim S) - (w.mean - lovasz (fun T => dim (S ⊓ T)) w) := by
    have a := sum_first hw (Nat.le_succ _) (fun T => dim (S ⊓ T)) (by simp [dim_bot])
    have (T : M.Sub Unit) : 1 - dim (S ⊔ T) = (1 - dim T) - (dim (S ⊓ ⊤) - dim (S ⊓ T)) := by
      have : dim (S ⊔ T) + dim (S ⊓ T) = dim S + dim T := MetricLattice.val_sup_add_val_inf S T
      rw [inf_top_eq]; linarith
    simp only [this]
    rw [sum_sub_distrib, a, sum_codim hw (Nat.le_succ _), inf_top_eq]; ring
  have b := sum_first hx le_rfl (fun S => lovasz (fun T => dim (S ⊓ T)) w)
    (by rw [hw.lovasz_eq_sum] <;> simp [dim_bot])
  have top : lovasz (fun T => dim (⊤ ⊓ T)) w = w.mean := by simp; rfl
  simp only [inner, top] at b ⊢
  rw [sum_sub_distrib, b, ← mul_sum, sum_codim hx le_rfl, inner_eq_lovasz_lovasz]
  ring!

def logRadius (α β : ℝ) (ω e : ℕ) : ℝ := α * ((2 * e + 1) / 8) - β * max ((2 * e + 1) / 8 : ℝ) ω

theorem sum_logRadius (α β : ℝ) {ω E : ℕ} (le : 4 * ω ≤ E) :
    ∑ e ∈ range E, logRadius α β ω e = (α - β) * E ^ 2 / 8 - 2 * β * ω ^ 2 := by
  induction E, le using Nat.le_induction with
  | base =>
    rw [sum_congr rfl (g := fun e : ℕ => α / 8 * (2 * e + 1) - β * ω), sum_sub_distrib, ← mul_sum,
      sum_odd]
    · simp; ring
    · intro e he
      have : (e + 1 : ℝ) ≤ 4 * ω := by simp at he; exact_mod_cast he
      rw [logRadius, max_eq_right (by linarith)]; ring
  | succ E le ih =>
    rify at le
    rw [sum_range_succ, ih, logRadius, max_eq_left (by linarith)]; push_cast; ring

end Sums

theorem count (d : SubspaceHeight L 𝒟) {x : Fin 4 → M.Filtration} {y w : M.Filtration} {n s Q : ℕ}
    (hn : n = s * Q) (hx : ∀ v, (x v).HasIntegerJumps n) (hy : y.HasIntegerJumps (4 * n))
    (hw : w.HasIntegerJumps Q) (xin : ∀ v, (x v).StepsIn (𝒟 Unit)) (win : w.StepsIn (𝒟 Unit))
    (mean : y.mean = ∑ v, (x v).mean) {α β N : ℝ} (hN : 1 ≤ N)
    (J : Fin 4 → ℕ → (Fin (2 * Q + 1) × Fin (8 * n + 4) → M.Carrier) → M.Carrier)
    (marked : ∀ v (i c : ℕ), ∃ r : Fin (2 * Q + 1) × Fin (8 * n + 4) → 𝓞 K,
      (∀ k, house (r k : K) * Real.exp (logRadius α β (s * k.1) k.2) ≤
        N * Real.exp (α / 2 * (2 * i + 1) - β * s * c)) ∧
      ∀ (ξ : Fin (2 * Q + 1) × Fin (8 * n + 4) → M.Carrier) (U : Submodule K M.Carrier),
        (∀ k, k.1.1 < c → ξ k ∈ U) →
        (∀ j < i, J v j ξ ∈ U) → (∑ k, (r k : K) • ξ k ∈ U ↔ J v i ξ ∈ U))
    (t : Fin (8 * n + 4) → Fin (2 * Q + 1) × Fin (8 * n + 4) → 𝓞 K)
    (small : ∀ e k, house (t e k : K) * Real.exp (logRadius α β (s * k.1) k.2) ≤
      N * Real.exp ((α - β) / 8 * (2 * e.1 + 1)))
    (target : ∀ ξ e, (∀ v, ∀ i < 2 * n, J v i ξ ∈ ((x v).step (n - i)).toSubmodule) →
      (∀ j, e < j → ∑ k, (t j k : K) • ξ k = 0) →
      ∑ k, (t e k : K) • ξ k ∈ (y.step ((4 * n : ℕ) - e.1)).toSubmodule)
    (tri : ∀ e k, e < k.2 → t e k = 0) (diag : ∀ k, t k.2 k ≠ 0) :
    d.height y ≤ ∑ v, d.height (x v) + α / 2 * (∑ v, ‖x v‖ ^ 2 - ‖y‖ ^ 2 / 4) +
      β * (2 * s ^ 2 * ‖w‖ ^ 2 - s * ∑ v, ⟪x v, w⟫ + ‖y‖ ^ 2 / 8) +
      5 * ((2 * Q + 1) * (8 * n + 4)) * (4 + Real.log (1 + (2 * Q + 1) * (8 * n + 4) * N)) := by
  classical
  let κ := Fin (2 * Q + 1) × Fin (8 * n + 4)
  let ϱ (k : κ) := Real.exp (logRadius α β (s * k.1) k.2)
  have pos (k) : 0 < ϱ k := Real.exp_pos _
  have card : (Fintype.card κ : ℝ) = (2 * Q + 1) * (8 * n + 4) := by simp [κ]
  rw [← card]
  set ε := 4 + Real.log (1 + Fintype.card κ * N)
  obtain ⟨W, Wsucc, W0, Wtop, Wmono, Win⟩ : ∃ W : ℕ → M.Sub Unit, (∀ c : ℕ, W (c + 1) = w.step (Q - c)) ∧
      W 0 = ⊥ ∧ W (2 * Q + 1) = ⊤ ∧ Monotone W ∧ ∀ c, W c ∈ 𝒟 Unit :=
    ⟨fun c => w.step (Q + 1 - c), by simp, hw.isBounded.bot _ (by simp),
      hw.isBounded.top _ (by push_cast; linarith),
      fun a b le => w.antitone_step (by gcongr), fun _ => win _⟩
  let X (v) (i : ℕ) := (x v).step (n - i)
  let Y (e : ℕ) := y.step ((4 * n : ℕ) - e)
  have zero {z : M.Carrier} : z ∈ (⊥ : M.Sub Unit).toSubmodule ↔ z = 0 := by simp [funext_iff]
  let P1 (ξ : κ → M.Carrier) := ∀ k, ξ k ∈ (W (k.1 + 1)).toSubmodule
  let P2 (v) (ξ : κ → M.Carrier) := ∀ i : Fin (2 * n), J v i ξ ∈ (X v i).toSubmodule
  let P3 (ξ : κ → M.Carrier) := ∀ e, ∑ k, (t e k : K) • ξ k = 0
  have one : Cuts d ϱ (fun _ => True) P1 _ _ := .all 0 fun k =>
    (Cuts.coord pos k hN (Win (k.1 + 1)) le_top).mono (by simp) fun _ _ => id
  have jet (v) (i : ℕ) : Cuts d ϱ (fun ξ => P1 ξ ∧ ∀ j < i, J v j ξ ∈ (X v i).toSubmodule)
      (fun ξ => J v i ξ ∈ (X v i).toSubmodule) (1 - dim (X v i))
      ((d.deg ⊤ - d.deg (X v i)) + α / 2 * ((2 * i + 1) * (1 - dim (X v i))) -
        β * s * ∑ j ∈ range (2 * Q + 1), (1 - dim (X v i ⊔ w.step (Q - j))) + (2 * Q + 1) * ε) := by
    choose r bound iff using marked v i
    let Z (c) := X v i ⊔ W c
    have Zmono : Monotone Z := fun a b le => sup_le_sup_left (Wmono le) _
    have key (c c') (le : c ≤ c') (ξ) (h : P1 ξ ∧ ∀ j < i, J v j ξ ∈ (X v i).toSubmodule) :=
      iff c ξ (Z c').toSubmodule
        (fun k lt => (le_sup_of_le_right (Wmono (by omega)) : W (k.1 + 1) ≤ Z c') (h.1 k))
        fun j lt => (le_sup_left : X v i ≤ Z c') (h.2 j lt)
    have loop : Cuts d ϱ (fun ξ => P1 ξ ∧ ∀ j < i, J v j ξ ∈ (X v i).toSubmodule)
        (fun ξ => ∀ c : Fin (2 * Q + 1), J v i ξ ∈ (Z c).toSubmodule)
        (∑ c ∈ range (2 * Q + 1), (dim (Z (c + 1)) - dim (Z c)))
        (∑ c ∈ range (2 * Q + 1), (d.deg (Z (c + 1)) - d.deg (Z c) +
          (α / 2 * (2 * i + 1) - β * s * c) * (dim (Z (c + 1)) - dim (Z c)) + ε)) := by
      rw [sum_range, sum_range]
      refine .all (fun c => -(c.1 : ℤ)) fun c => (Cuts.row pos (r c) (bound c)
        (d.isClosedUnderMatrices.sup (xin v _) (Win c)) (Zmono (Nat.le_succ c))).mono
          (fun ξ h => (key c _ (Nat.le_succ _) ξ h.1).2 ?_) fun ξ h => (key c c le_rfl ξ h.1).1
      by_cases last : c.1 = 2 * Q
      · simp [Z, last, Wtop]
      · exact h.2 ⟨c + 1, by omega⟩ (by simp)
    have tele := sum_range_sub (fun c => dim (Z c)) (2 * Q + 1)
    have ab := abel (fun c => c) (fun c => dim (Z c)) (by simp) (2 * Q + 1)
    simp only [sum_add_distrib, sub_mul _ (β * s * _), mul_assoc (β * s)] at loop
    rw [sum_range_sub fun c => d.deg (Z c), tele, sum_sub_distrib, ← mul_sum, ← mul_sum, tele, ab] at loop
    have Z0 : Z 0 = X v i := by simp [Z, W0]
    have Z1 : Z (2 * Q + 1) = ⊤ := by simp [Z, Wtop]
    rw [Z0, Z1] at loop
    convert loop.mono (Q' := fun ξ => J v i ξ ∈ (X v i).toSubmodule) (fun _ => id)
      (fun ξ _ h => Z0 ▸ h 0) using 1
    · simp [dim_top]
    · simp [dim_top, Z, Wsucc]; ring
  have two (v) : Cuts d ϱ P1 (P2 v) (n - (x v).mean)
      (d.height (x v) + α / 2 * (n ^ 2 - 2 * n * (x v).mean + ‖x v‖ ^ 2) -
        β * s * (n * Q - n * w.mean - Q * (x v).mean + ⟪x v, w⟫) + 2 * n * ((2 * Q + 1) * ε)) := by
    have loop : Cuts d ϱ P1 (P2 v) _ _ := .all (fun i => (i.1 : ℤ)) fun i => (jet v i).mono
      (fun ξ h => ⟨h.1, fun j lt => (x v).antitone_step (a := n - i.1) (b := n - j) (by gcongr)
        (h.2 ⟨j, by omega⟩ (by simpa))⟩) fun _ _ => id
    have height : d.height (x v) = ∑ i ∈ range (2 * n), (d.deg ⊤ - d.deg (X v i)) := by
      rw [sum_first (hx v) le_rfl _ d.deg_bot]; simp [d.deg_top, SubspaceHeight.height]
    rw [← sum_codim (hx v) le_rfl, ← sum_second (hx v) le_rfl, ← sum_joint (hx v) hw, height]
    simp only [sum_range (n := 2 * n)]
    rw [sum_add_distrib, sum_sub_distrib _ (fun i : Fin (2 * n) => β * s * ∑ j ∈ range (2 * Q + 1),
      (1 - dim (X v i ⊔ w.step (Q - j)))), sum_add_distrib, ← mul_sum,
      ← mul_sum] at loop
    convert loop using 2
    simp
  have three : Cuts d ϱ (fun ξ => P1 ξ ∧ ∀ v, P2 v ξ) P3 (4 * n + 4 + y.mean)
      (-d.height y + (α - β) / 8 * ((8 * n + 4) ^ 2 - (16 * n ^ 2 - 8 * n * y.mean + ‖y‖ ^ 2)) +
        (8 * n + 4) * ε) := by
    have loop : Cuts d ϱ (fun ξ => P1 ξ ∧ ∀ v, P2 v ξ) P3 _ _ := .all (fun e => -(e.1 : ℤ)) fun e =>
      (Cuts.row pos (t e) (small e) (d.isClosedUnderMatrices.bot _) (bot_le (a := Y e))).mono
        (fun ξ h => target ξ e (fun v i lt => h.1.2 v ⟨i, lt⟩) fun j lt => h.2 j (by simpa))
        fun _ _ => zero.1
    have le : 2 * (4 * n) ≤ 8 * n + 4 := by omega
    have a := sum_codim hy le
    have b := sum_second hy le
    have c := sum_first hy le _ d.deg_bot
    simp only [mul_one_sub, sum_sub_distrib, sum_odd] at b
    rw [sum_range] at a b c
    convert loop using 1
    · simp [dim_bot, Y] at a ⊢; linarith
    · simp only [sum_add_distrib, mul_assoc ((α - β) / 8), ← mul_sum]
      simp [dim_bot, Y, d.deg_bot, d.deg_top, SubspaceHeight.height, ε] at b c ⊢
      linear_combination (α - β) / 8 * b - c
  have four : Cuts d ϱ (fun ξ => (P1 ξ ∧ ∀ v, P2 v ξ) ∧ P3 ξ) (fun ξ => ∀ k, ξ k = 0) _ _ :=
    .all (fun k => (k.2.1 * (2 * Q + 1) - k.1.1 : ℤ)) fun k =>
    (Cuts.coord pos k hN (d.isClosedUnderMatrices.bot _) (bot_le (a := W k.1))).mono
      (fun ξ h => by
        have eq := h.1.2 k.2
        rw [← add_sum_erase _ _ (mem_univ k), add_eq_zero_iff_eq_neg] at eq
        rw [← Submodule.smul_mem_iff _ (show (t k.2 k : K) ≠ 0 by simpa using diag k), eq]
        refine neg_mem (sum_mem fun j hj => ?_)
        obtain lt | eq | gt := lt_trichotomy j.2 k.2
        · have : (j.2.1 + 1 : ℤ) ≤ k.2.1 := by omega
          have : (k.1.1 : ℤ) ≤ 2 * Q := by omega
          rw [h.2 j (by nlinarith [Int.natCast_nonneg j.1.1, Int.natCast_nonneg Q]), smul_zero]
          exact zero_mem _
        · obtain lt | gt := lt_or_gt_of_ne fun e : j.1 = k.1 => ne_of_mem_erase hj (Prod.ext e eq)
          · exact Submodule.smul_mem _ _ (Wmono (by omega) (h.1.1.1 j))
          · rw [h.2 j (by simpa [eq]), smul_zero]; exact zero_mem _
        · rw [tri _ _ gt]; simp only [_root_.map_zero, _root_.zero_smul]; exact zero_mem _)
      fun _ _ => zero.1
  have tele (χ : M.Sub Unit → ℝ) :
      ∑ k : κ, χ (W (k.1 + 1)) - ∑ k : κ, χ (W k.1) = (8 * n + 4) * (χ ⊤ - χ ⊥) := by
    rw [← W0, ← Wtop, ← sum_range_sub (fun c => χ (W c)), sum_range]
    simp [κ, Fintype.sum_prod_type_right, mul_sub]
  have total := (((one.trans (Cuts.all 0 fun v => (two v).mono (fun _ h => h.1) fun _ _ => id)).trans
    three).trans four).total pos (fun ξ h => funext h.2) (by
      have := tele dim
      simp [dim_top, dim_bot] at this ⊢
      linarith)
  have radii : ∑ k : κ, Real.log (ϱ k) * (dim (W (k.1 + 1)) - dim (W k.1)) =
      (α - β) * (8 * n + 4) ^ 2 / 8 - 2 * β * s ^ 2 * (Q ^ 2 - 2 * Q * w.mean + ‖w‖ ^ 2) := by
    calc _ = ∑ c ∈ range (2 * Q + 1), ((α - β) * (8 * n + 4) ^ 2 / 8 * (dim (W (c + 1)) - dim (W c)) -
          2 * β * s ^ 2 * (c ^ 2 * (dim (W (c + 1)) - dim (W c)))) := by
          rw [sum_range, Fintype.sum_prod_type]
          refine sum_congr rfl fun c _ => ?_
          simp only [← sum_mul, ϱ, Real.log_exp]
          rw [← sum_range, sum_logRadius _ _ (by nlinarith [c.2])]
          push_cast; ring
      _ = _ := by
          rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_range_sub fun c => dim (W c),
            abel (fun c => c ^ 2) (fun c => dim (W c)) (by simp), Wtop, W0,
            ← sum_second hw (Nat.le_succ _)]
          congr 1
          · simp [dim_top, dim_bot]
          · congr 1; exact sum_congr rfl fun j _ => by rw [Wsucc, dim_top]; simp; left; ring
  have degs := tele d.deg
  have four_le : 4 ≤ ε := le_add_of_nonneg_right (Real.log_nonneg (by simp; positivity))
  have errors : 2 * (Fintype.card κ : ℝ) + (8 * n * (2 * Q + 1) + (8 * n + 4)) * ε ≤
      3 * Fintype.card κ * ε := by
    obtain ⟨u, hu, eq⟩ := exists_nonneg_add_of_le four_le
    rw [card, ← eq, ← sub_nonneg]; ring_nf; positivity
  rw [show 4 + Real.log (1 + Fintype.card κ * N) = ε from rfl] at total
  simp only [Fin.sum_univ_four] at total mean ⊢
  simp only [mul_sub, sum_add_distrib, sum_sub_distrib, dim_top, dim_bot, d.deg_top, d.deg_bot,
    sum_const, card_univ, nsmul_eq_mul, Fintype.card_unit, Nat.cast_one, mul_one, mul_zero, mean]
    at total radii degs
  rw [show (n : ℝ) = s * Q from mod_cast hn] at total radii errors
  linear_combination total + errors - radii - degs

end FontaineMazurTheory.Heights
