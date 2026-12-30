import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.SquareEquations

set_option maxHeartbeats 400000
noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Fixed
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur.True Diagonal Set
open QuaternionForms (Gauge)
open Grand.Variety (late ev od)
open scoped ENNReal NNReal FormsAsCovers.Blur.True

theorem len_blur {R R₂ Λ : Type} [Sections R] [Ring R₂] [Ring Λ] {N : SubquotientModule₂ ℚ R Λ} {y : R → R₂} (one : y 1 = 1) (Φ 𝔞 G T t) : (N.blur Φ y 𝔞 T).len G t = ((N.box Φ).cut 𝔞).len G (t, T) := by
  have (B : SubquotientModule₂ (ℚ × ℚ) R₂ Λ) : (B.slice y T).len G t = B.len G (t, T) := by simp only [SubquotientModule₂.len, SubquotientModule₂.part, one]
  exact this _

theorem quot_eq {R R₂ Λ : Type} [Ring R] [Ring R₂] [Ring Λ] {N : SubquotientModule₂ ℚ R Λ} {π : ℚ → ℚ → R → R} {𝓡 T} {Φ : ℚ × ℚ → ℚ × ℚ → R₂ → R} {y : R → R₂} {I : ℚ → Submodule Λ N.V}
    {J : ℚ × ℚ → Submodule Λ N.V} (h : (N.pull (fun _ => T) π).Over 𝓡) (stable : (N.pull (fun _ => T) π).Stable 𝓡 I) (e : ∀ t, J (t, T) = I t) (one : y 1 = 1)
    (agree : ∀ a b, ∀ s ∈ 𝓡.sec (b - a), Φ (a, T) (b, T) (y s) = π a b s) : (∀ G t, ((N.box Φ).quot J).len G (t, T) = ((N.pull (fun _ => T) π).quot I).len G t) ∧
      ((N.box Φ).slice y T).Stable 𝓡 (fun t => J (t, T)) ∧ ∀ ρ, IsRank 𝓡 ρ → ρ (((N.box Φ).quot J).slice y T) = ρ ((N.pull (fun _ => T) π).quot I) := by
  obtain rfl := funext e
  refine ⟨fun G t => ?_, fun a b s m ξ x => ?_, fun ρ r => r.congr (h.quot stable) (act := fun a b s => N.act T T (Φ (a, T) (b, T) (y s))) fun m => congrArg (N.act T T) (agree _ _ _ m)⟩
  · exact congrArg (fun s => G ((N.top T).map (N.act T T s)) (N.bot T ⊔ J (t, T))) (one ▸ agree t t 1 (𝓡.one_mem' t) : Φ (t, T) (t, T) 1 = π t t 1)
  exact Set.mem_of_eq_of_mem (congrArg (N.act T T · ξ) (agree a b s m)) (stable m ξ x)

theorem sheaf_eq {R R₂ Λ : Type} [Sections R] [Ring R₂] [Ring Λ] {k} {P : Stencil R k} {N : SubquotientModule₂ ℚ R Λ} {π 𝓡 𝓡₀ 𝓡' Φ} {y x : R → R₂} (T : ℚ) (f : P.Fits π 𝓡₀ 𝓡') (h : N.Over 𝓡)
    (const : 𝓡.HasConsts) (sub : P.coeffs ⊆ 𝓡.all) (one : y 1 = 1) (agree : ∀ a b T : ℚ, ∀ s ∈ 𝓡'.sec (b - a), Φ (a, T) (b, T) (y s) = (π a b s).1)
    (row : ∀ t T r, Φ ((t, T) - (P.deg r, P.deg' r)) (t, T) (P.eqn y x r) = P.row π t r) : (∀ G t, ((N.box Φ).cut (P.eqns y x)).len G (t, T) = (P.sheaf N π T).len G t) ∧
      ((N.box Φ).slice (y <| ev ·) T).Stable 𝓡₀ (fun t => (N.box Φ).ideal (P.eqns y x) (N.box Φ).top (t, T)) ∧
        ∀ ρ, IsRank 𝓡₀ ρ → ρ (((N.box Φ).cut (P.eqns y x)).slice (y <| ev ·) T) = ρ (P.sheaf N π T) := by
  have e (t) : (N.box Φ).ideal (P.eqns y x) (N.box Φ).top (t, T) = P.rels N π T t := by
    rw [SubquotientModule₂.ideal, Stencil.eqns, iSup_range, Stencil.rels]; exact iSup_congr fun r => by rw [← row t T r]; rfl
  exact quot_eq (π := fun a b s => (π a b (ev s)).1) (y := (y <| ev ·)) (I := P.rels N π T) (f.free T h const) (f.stable T h const sub) e (by rw [map_one, one])
    fun a b s m => agree a b T _ (f.mem_ev m)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} [NeZero (2 * frank n - 2)]
  (Q : HodgeSquare M) {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n) {𝔎 ℒ : Type} [Group 𝔎] [Preorder ℒ] [OrderBot ℒ]
local notation "𝕊" => Q.square mem

def Presents (𝓒 : Cells n 𝔎 ℒ) {k} (P : Stencil M.X.Lim k) (s T : ℚ) (𝓓 𝒢 : Finset ℚ) (Δ : ℝ≥0∞) : Prop := ∀ 𝓡₀ ≤ sections M.X.Lim, 𝓡₀.all.Countable →
  ∀ᶠ 𝓢 in (𝕊).graded.large, ∀ ⦃ν τ Φ π 𝓡 𝓡'⦄, IsDirect Q mem true ν τ 𝓢 Φ → (∀ t ∈ 𝓓, t ≤ τ) → P.Fits π 𝓡₀ 𝓡' →
    (∀ a b T, ∀ f ∈ 𝓡'.sec (b - a), Φ (a, T) (b, T) ((𝕊).fst f) = π a b f) → 𝓢.Maps 𝓡 Prod.snd Φ → 𝓡.HasConsts → P.coeffs ⊆ 𝓡.all →
      ∀ ⦃Λ : Type⦄ [Ring Λ] ⦃G m⦄ ⦃N : SubquotientModule₂ ℚ M.X.Lim Λ⦄, N.Thick 𝓡 G M.X.geometry.toSpace 𝒢 m → ∀ l,
        (∀ t ∈ 𝓓, ∑ i, (N.blur Φ (fun f => (𝕊).fst f) ((𝕊).eqs 𝓢 (𝓒.coset l i)) T).len G t ≤ (P.sheaf N π T).len G t + Δ * .ofReal (ν / M.X.tower.v) * (m * 𝒢.card)) ∧
        ∀ ρ, IsLipschitz 𝓡₀ G 𝓓 ρ → ρ (P.sheaf N π T) ≤ ∑ i, ρ ((N.blur Φ (fun f => (𝕊).fst f) ((𝕊).eqs 𝓢 (𝓒.coset l i)) (T - s)).along (· - s) id) +
          𝓓.card * (Δ * .ofReal (ν / M.X.tower.v) * (m * 𝒢.card))

theorem presents [Countable ℒ] {𝓒 : Cells n 𝔎 ℒ} {k} {P : Stencil M.X.Lim k} {s T : ℚ} {𝓓 𝒢 C Δ} (small : 𝓒.IsSmall 𝕊 C) (lt : C + C < s)
    (fine : ∀ t ∈ 𝓓, ∀ g ∈ 𝒢, IsFine 𝕊 (𝓒.set ⊥) C s Δ (P.eqns ((𝕊).fst ·) ((𝕊).snd ·)) (t, T - g)) : Presents Q mem 𝓒 P s T 𝓓 𝒢 (2 * Δ) := fun 𝓡₀ le count => by
  filter_upwards [compare (R := M.X.Lim) (y := (𝕊).fst) (isPure Q mem) (models Q mem).solves (NeZero.ne (2 * frank n - 2)) (fun _ _ => side_mem Q mem true) small lt fine le count,
    eventually_row Q mem P] with 𝓢 key row ν τ Φ π 𝓡 𝓡' h top f agree maps const sub Λ _ G m N thick l
  obtain ⟨len, stable, rank⟩ := sheaf_eq (R := M.X.Lim) (y := ((𝕊).fst ·)) (x := ((𝕊).snd ·)) T f thick.toOver const sub (map_one (𝕊).fst) agree (row.2 h f agree)
  obtain ⟨a, b⟩ := key h.le row.1 (G := G) (B := N.box Φ) (m * .ofReal (ν / M.X.tower.v)) (thick.pull maps) (fun 𝔞 a 𝔟 b t x =>
    box_le (S := 𝕊) (t := t) (T := T) (c := .ofReal (ν / M.X.tower.v)) thick maps a b
      (fun p m T' => h.shift (Graded.mem_sub m _) (Graded.mem_sub m _) rfl rfl) fun T _ _ m => h.len (a := (t, T)) m (top t x)) l
  have e (a b : ℝ≥0∞) : 2 * (a * b * ∑ _ ∈ 𝒢, Δ) = 2 * Δ * b * (a * 𝒢.card) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [e] at a b
  refine ⟨fun t x => ?_, fun ρ r => (rank ρ r.toIsRank).ge.trans ((b ρ r stable).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; rfl))⟩
  rw [← len]
  exact le_of_eq_of_le (Finset.sum_congr rfl fun i _ => len_blur (R := M.X.Lim) (y := fun f => (𝕊).fst f) (map_one (𝕊).fst) Φ _ G T t) (a t x)

variable (𝔎) in
theorem exists_presents (B : ℚ) {c : ℝ} (pos : 0 < c) : ∃ κ₀ < (1 : ℝ), ∀ {ℒ : Type} [Preorder ℒ] [OrderBot ℒ] [Countable ℒ] (𝓒 : Cells n 𝔎 ℒ) {K C ρ κ}, 𝓒.IsSmall 𝕊 C →
    (𝕊).IsSharp K (𝓒.set ⊥) ρ κ → 0 < ρ → κ₀ ≤ κ → ∃ s > (0 : ℚ), ∀ᶠ b : ℚ in atTop, ∀ (T : ℚ) (𝓓 𝒢 : Finset ℚ), (∀ t ∈ 𝓓, t ∈ Icc b (B * b)) → (∀ g ∈ 𝒢, T - g ∈ Icc b (B * b)) →
      ∃ k, ∀ η > 0, ∃ P : Stencil M.X.Lim k, P.IsFixed (range (UltraPower.diag late)) η ∧ (∀ r, P.deg r ∈ Icc 0 (|B| * b + 3)) ∧
        Presents Q mem 𝓒 P s T 𝓓 𝒢 (.ofReal (ρ * (c * b ^ (2 * frank n - 2)))) := by
  obtain ⟨κ₀, lt, h⟩ := exists_sharp 𝕊 (abs_nonneg (B : ℝ)) (half_pos pos)
  refine ⟨κ₀, lt, fun {ℒ _ _ _} 𝓒 K C ρ κ small sharp ρ0 le => ?_⟩
  obtain ⟨s, big⟩ := exists_rat_gt (C + C)
  refine ⟨s, Rat.cast_pos.1 ((add_nonneg small.nonneg small.nonneg).trans_lt big), ?_⟩
  filter_upwards [(tendsto_ratCast_atTop_iff.2 tendsto_id).eventually (h sharp ρ0 le C small.nonneg s), eventually_gt_atTop s, eventually_gt_atTop 0] with b thin bs b0 T 𝓓 𝒢 x y
  have top : B * b ≤ |B| * b := mul_le_mul_of_nonneg_right (le_abs_self B) b0.le
  obtain ⟨k, near⟩ := exists_near Q mem (𝓒.set ⊥) (B := |B| * b) (by positivity) (Finset.image₂ (·, T - ·) 𝓓 𝒢) (Finset.forall_mem_image₂.2 fun t m _ _ => (x t m).2.trans top)
    (Δ := .ofReal (ρ * (c / 2 * b ^ (2 * frank n - 2)))) (ENNReal.ofReal_pos.2 (by positivity))
  refine ⟨k, fun η p => (near η p).imp fun P h => ⟨h.1, h.2.1, ?_⟩⟩
  rw [show ρ * (c * b ^ (2 * frank n - 2)) = 2 * (ρ * (c / 2 * b ^ (2 * frank n - 2))) by ring, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  refine presents Q mem small big fun t i g j => ?_
  have near := (h.2.2 _ (Finset.mem_image₂_of_mem i j)).le
  have cast {u : ℚ} (h : u ≤ B * b) : (u : ℝ) ≤ |(B : ℝ)| * b := mod_cast h.trans top
  exact ⟨⟨Rat.cast_lt.2 (bs.trans_le (x t i).1), Rat.cast_lt.2 (bs.trans_le (y g j).1), thin (realDeg (t, T - g)) ⟨⟨Rat.cast_le.2 (x t i).1, Rat.cast_le.2 (y g j).1⟩, cast (x t i).2, cast (y g j).2⟩⟩,
    le_self_add.trans near, le_add_self.trans near⟩

end FormsAsCovers.Blur.ModuleRanks.Fixed
