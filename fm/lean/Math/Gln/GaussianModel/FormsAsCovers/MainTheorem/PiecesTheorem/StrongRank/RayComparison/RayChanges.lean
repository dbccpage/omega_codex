import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.RaysOnLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.SmallSlopes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory Filter Topology Transport RamanujanBound Robustness.Link
open Grand.Limit (Divisors IsConvex majorant)
open Fibres (polars sharp)
open Products.Rough (shift)
open Robustness.Covers (Cvx)
open Robustness.Degrees (IsLean)
open FormsAsCovers.Shear (tw)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex}
variable {N S E E' i j J : ℕ} {z W U : Deg H} {t : Generic.Test (X.self.all.axes H)} {Θ : Set P} {𝓦 : Set (P → ℝ)} {K a σ κ δ ε l Δ x : ℝ} {Λ : SlopedWallSystem N z W t Θ U 𝓦 K a σ S} {n : ℕ → ℕ}
  {h : ℕ → Deg H} {s g : ℕ → Deg Λ.H'} {Y : X.Over} {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange Y} {𝒰 : Ultrafilter ℕ}

open Rays (lag)

theorem SlopedWallSystem.Bears.pulled (b : Bears E i j κ δ Λ n h s) (m) : Cvx (h m) ∧ 0 ≤ (h m).1 :=
  ⟨(b.low X.self m).nef, b.eff.elim fun _ k => (smul_nonneg k.1.le Λ.big.nonneg).trans (k.2 m)⟩

theorem SlopedWallSystem.Bears.flat (b : Bears E i j κ δ Λ n h s) {e : ℕ → Deg H} (cv : ∀ m, Cvx (e m) ∧ 0 ≤ (e m).1) : Bears E i j κ δ Λ n (h + e) (s + fun m => Λ.k.up (e m)) :=
  add_zero δ ▸ b.add le_rfl fun m => ⟨Λ.k.convex_up₂ (cv m).1, (mul_zero (n m : ℝ)).symm ▸ IsLean.flat (e m).1, rfl, (cv m).2⟩

variable (d) in
set_option maxHeartbeats 1000000 in
theorem exists_leg (J o : ℕ) {L} (one : L ∈ Set.Icc (lag d) (lag d + 1)) : ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} [Fact (X.IsBig H.1)] {z W U : Deg H} {t Θ 𝓦 K a σ S}
    {Λ : SlopedWallSystem (X := X) N z W t Θ U 𝓦 K a σ S} {E i i' j j' κ κ' δ δ' n h e s c g g' l Δ} {ε x k : ℝ} {𝒰 : Ultrafilter ℕ} {Y : X.Over} {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange Y}
    {T : ∀ m, ShiftRepresentation (𝕋 m).base.flat} {ρ ρ'}, SlopedWallSystem.Bears E i j κ δ Λ n h s → SlopedWallSystem.Bears E i' j' κ' δ' Λ n (h + e) (s + c) → Λ.Work U 𝓦 K a κ l Δ E i →
    0 < E ∧ i' ≤ i ∧ δ ≤ δ' ∧ 2 * (L + o + 1) * δ' ≤ ε * E → ε ≤ 1 ∧ |x| * a ≤ 1 ∧ (𝒰 : Filter ℕ) ≤ atTop → 0 ≤ k ∧ k + L ≤ K →
    (∀ m, Dom (X.line.self.all.rich Λ.H') (k • Λ.ray E n s m) (g m)) → (∀ m, (Cvx (c m) ∧ Cvx (e m)) ∧ (Λ.k.up (e m)).1 ≤ (c m).1 ∧ letI v := o • (s m - Λ.k.up (h m))
      Cvx (s m + c m + (L • (c m - Λ.k.up (e m)) + v)) ∧ g' m = g m + (L • Λ.k.up (e m) - v)) →
    SlopedWallSystem.Reads E i J Λ n h s 𝒰 T (x • Λ.test E n g) ρ → SlopedWallSystem.Reads E i' J Λ n (h + e) (s + c) 𝒰 T (x • Λ.test E n g') ρ' →
      Rays.Agrees 𝒰 (H := fun _ => H) N L h e (fun m => Λ.k.mid (n m • (Λ.w i).K)) 1 ε ρ ρ' := by
  filter_upwards [Rays.exists_rays_agree_of_small_slopes d (Rays.opened d) J (L + o) one, eventually_gt_atTop 0] with N main N0
  intro P _ X H _ z W U t Θ 𝓦 K a σ S Λ E i i' j j' κ κ' δ δ' n h e s c g g' l Δ ε x k 𝒰 Y 𝕋 T ρ ρ' b b' work ⟨E0, deeper, more, slight⟩ ⟨ε1, unit, late⟩ ⟨k0, few⟩ dom each short long
  have := Divisors.nonempty P; have δ0 := b'.pos.2; have L0 := L.cast_nonneg (α := ℝ); have o0 := o.cast_nonneg (α := ℝ)
  have two : 2 * δ' ≤ ε * E := slight.trans' (by gcongr; linarith only [L0, o0])
  have sum : Λ.ray E n (s + c) = Λ.ray E n s + c := funext fun _ => add_right_comm ..
  have both : SlopedWallSystem.Bears E i j κ δ' Λ n (h + e) (s + c) := { b' with pos := ⟨b.pos.1, δ0⟩, past := fun m => ((b.past m).add (each m).1.1).congr (sub_add_eq_add_sub ..) }
  have tips (m) := Λ.k.convex_tips₂.smul (x := E * n m) (by positivity)
  have wide (m) : Dom (X.line.self.all.rich Λ.H') (k • Λ.ray E n (s + c) m) (g m) := (dom m).mono (nef_of <| ((each m).1.1.smul k0).congr (by rw [sum, Pi.add_apply]; module))
  have n₁ := b.normed (b.deep work late unit (by linarith only [few, L0]) dom) (fun _ => rfl) rfl
  have n₂ := both.normed (both.deep work late unit (by linarith only [few, L0]) wide) (fun _ => rfl) sum
  have n₃ := deep_congr (both.deep (g := fun m => g m + L • c m) work late unit few fun m => (add_smul k L (Λ.ray E n (s + c) m)).symm ▸ (wide m).add ((Dom.refl (nsmul_mem (nef_of (each m).1.1) L)).mono
    (nef_of <| (((b.nef m).add (tips m)).smul L0).congr (by rw [sum, Pi.add_apply]; module)))) (SlopedWallSystem.test_shift (x := x) (E := E) (n := n) g (L • c ·)) sum
  rw [show g' = fun m => g m + (L • c m - (L • (c m - Λ.k.up (e m)) + o • (s m - Λ.k.up (h m)))) from funext fun m => (each m).2.2.2.trans (by module)] at long
  replace long := meter_congr long.2 (SlopedWallSystem.test_shift (x := x) (E := E) (n := n) g fun m => L • c m - (L • (c m - Λ.k.up (e m)) + o • (s m - Λ.k.up (h m)))) sum
  obtain ⟨⟨r, r0, large⟩, small⟩ := And.intro (b'.large E0) (b'.small E)
  rw [sum] at large small
  refine main (H := fun _ => H) (H' := fun _ => Λ.H') (p := Λ.ray E n s) (c := c) (f := (Λ.k.up <| e ·)) (b := fun m => L • (c m - Λ.k.up (e m)) + o • (s m - Λ.k.up (h m)))
    (V := fun m => n m • (Λ.w i').K) (t := x • Λ.test E n g) (b.linePolarisation ⟨N0, E0⟩ ⟨by linarith only [two, more], ε1⟩ · rfl) T (nonneg_of_mul_nonneg_left (two.trans' (by positivity)) (mod_cast E0))
    (fun m => ?_) n₁ n₂ n₃ short.2 long (.of_forall fun m => ⟨⟨r, r0, large m⟩, nsmul_le_nsmul_right (Λ.deeper deeper) _, small m⟩)
  clear main n₁ n₂ n₃ short long
  obtain ⟨⟨cc, ce⟩, above, wall, -⟩ := each m
  have zero (u : Deg H) : slopes (Λ.k.up u) = 0 := (HasSlopes.of_eq (w := 0) u.1 fun _ _ _ => by simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]; exact ⟨rfl, rfl⟩ :
    HasSlopes (Λ.k.up u).1 _).eq
  have flat (u : Deg H) : StrongRankDescent.breadth (Λ.k.up u) = 0 := by simp [StrongRankDescent.breadth, zero]
  have mid : Λ.k.mid (c m) = e m := by simpa only [Pi.add_apply, map_add, b.mid, add_right_inj] using b'.mid m
  have all := b'.slight ⟨N0, E0⟩ (by positivity) slight m; have u := StrongRankDescent.breadth_nonneg cc; have v := StrongRankDescent.breadth_nonneg (b.nef m)
  rw [Pi.add_apply, map_add] at all
  let top := b'.linePolarisation ⟨N0, E0⟩ ⟨two, ε1⟩ m (congrFun sum m).symm
  refine ⟨cc, fun _ => rfl, zero _, ⟨above, fun y => congr($(mid).1 y)⟩, ⟨top.slight, all.trans' (by gcongr <;> linarith only [o0, v])⟩, top.short,
    ⟨add_nonneg (nsmul_nonneg (sub_nonneg.2 above) _) (nsmul_nonneg (sub_nonneg.2 (b.above m)) _), fun y => ?_, all.trans' ?_⟩, isConvex_val <| (wall.add (tips m)).congr,
    isConvex_val <| (((((b.nef m).add (tips m)).add (Λ.k.convex_up₂ ce)).smul L0).add (((cc.add (tips m)).add (Λ.k.convex_up₂ (b.pulled m).1)).smul o0)).congr⟩
  · change L • ((Λ.k.mid (c m)).1 y - (e m).1 y) + o • ((Λ.k.mid (s m)).1 y - (h m).1 y) = 0
    simp only [mid, b.mid, sub_self, smul_zero, add_zero]
  simp only [map_add, map_nsmul, map_sub, flat, sub_zero, nsmul_eq_mul]
  rw [abs_of_nonneg (by positivity)]; nlinarith only [u, v, L0, o0]

variable (N ε 𝒰) in
def Joined (o : ℕ) (R A e₁ e₂ V W : ℕ → Deg H) (ρ τ : Robustness.Values.Ground (fun _ => H) 𝕋 → ℝ) : Prop :=
  letI f := (lag d + o) • (A + R)
  ∃ ρ₁ ρ₂ ρ₃ : Robustness.Values.Ground (fun _ => H) 𝕋 → ℝ, (∀ q ∈ [(R + e₁, ρ₁), (A + e₂, ρ₂), (R + e₁ + (A + (e₂ + f)), ρ₃)], ∀ am : ∀ m, IsAmple (Y.all.rich H) (q.1 m),
    Robustness.Ranks.IsRank 𝒰 (L := fun m => Robustness.Values.stage (𝕋 m) (am m) (Robustness.Values.kind Y H ∅)) N q.2) ∧
    (Rays.Agrees 𝒰 N (lag d + 1) R e₁ V 1 ε ρ ρ₁ ∧ Rays.Agrees 𝒰 N (lag d) (R + e₁) (A + (e₂ + f)) V 1 ε ρ₁ ρ₃) ∧
      Rays.Agrees 𝒰 N (lag d + 1) A e₂ W 1 ε τ ρ₂ ∧ Rays.Agrees 𝒰 N (lag d) (A + e₂) (R + (e₁ + f)) W 1 ε ρ₂ ρ₃

variable (E Λ n) in
abbrev SlopedWallSystem.twist (o : ℕ) (g : Deg H) (h : ℕ → Deg H) (m : ℕ) : Deg Λ.H' := (o * (E * n m) : ℝ) • Λ.k.tips + Λ.k.up (g - (2 * d + 3) • h m)

theorem SlopedWallSystem.Bears.dom_twist (b : Bears E i j κ δ Λ n h s) (half : ∀ m, Cvx ((2 : ℝ) • s m - Λ.k.up (h m))) (o : ℕ) {k : ℝ} (k0 : 0 ≤ k) {g} (dom : ∀ m, Dom (X.self.all.rich H) (k • h m) g)
    {E₀} (le : E₀ ≤ E') (m) : Dom (X.line.self.all.rich Λ.H') ((2 * (k + (2 * d + 3)) + o) • Λ.ray E' n s m) (Λ.twist E₀ n o g h m) := by
  have gap : (0 : ℝ) ≤ E' - E₀ := sub_nonneg.2 (mod_cast le)
  have most := (((half m).smul (x := k + (2 * d + 3)) (by positivity)).add ((b.nef m).smul o.cast_nonneg)).add
    (Λ.k.convex_tips₂.smul (x := (2 * (k + (2 * d + 3)) * E' + o * (E' - E₀)) * n m) (by positivity))
  exact ⟨nef_of <| ((most.add (Λ.k.convex_up₂ (of_nef (dom m).1))).add (Λ.k.convex_tips₂.smul (x := 2 * o * E₀ * n m) (by positivity))).congr (by simp only [twist, map_add, map_sub, map_smul, map_nsmul]; module),
    nef_of <| ((most.add (Λ.k.convex_up₂ (of_nef (dom m).2))).add ((Λ.k.convex_up₂ (b.pulled m).1).smul (x := 2 * (2 * d + 3)) (by positivity))).congr
      (by simp only [twist, map_sub, map_smul, map_nsmul]; module)⟩

variable (d) in
abbrev twistStepBound (o : ℕ) (k : ℝ) : ℝ := 2 * (k + (2 * d + 3)) + o + (3 * lag d + 2) + (2 * (d + 1) + 3 + Rays.delay d : ℕ)

variable (d) in
set_option maxHeartbeats 1000000 in
theorem exists_joined : ∀ᶠ J : ℕ in atTop, ∀ o : ℕ, ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} [Fact (X.IsBig H.1)] {z W U g G : Deg H} {e₁ e₂ : ℕ → Deg H} {t Θ 𝓦 k a σ S}
    {Λ : SlopedWallSystem (X := X) N z W t Θ U 𝓦 (twistStepBound d o k) a σ S} {E i i' j j' κ κ' δ n R A r s l l' Δ Δ'} {ε x : ℝ} {𝒰 : Ultrafilter ℕ} {Y : X.Over} {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange Y}
    {T : ∀ m, ShiftRepresentation (𝕋 m).base.flat} {ρ τ}, SlopedWallSystem.Bears E i j κ δ Λ n R r → SlopedWallSystem.Bears E i' j' κ' δ Λ n A s → Λ.Work U 𝓦 (twistStepBound d o k) a κ l Δ E i → Λ.Work U 𝓦 (twistStepBound d o k) a κ' l' Δ' E i' →
    0 < E ∧ 0 ≤ k ∧ 4 * (lag d + o + 2) * δ ≤ ε * E → ε ≤ 1 ∧ |x| * a ≤ 1 ∧ (𝒰 : Filter ℕ) ≤ atTop → (∀ m, Cvx ((2 : ℝ) • r m - Λ.k.up (R m))) →
    (∀ m, Dom (X.self.all.rich H) (k • R m) g ∧ Dom (X.line.self.all.rich Λ.H') (k • Λ.ray E n s m) (Λ.k.up G)) →
    (∀ m, (Cvx (e₁ m) ∧ 0 ≤ (e₁ m).1) ∧ (Cvx (e₂ m) ∧ 0 ≤ (e₂ m).1) ∧ e₁ m = e₂ m + o • A m - lag d • A m + (lag d + (2 * d + 3)) • R m + G - g) →
    SlopedWallSystem.Reads E i J Λ n R r 𝒰 T (x • Λ.test E n (Λ.twist E n o g R)) ρ →
    SlopedWallSystem.Reads E i' J Λ n A s 𝒰 T (x • Λ.test E n (o • Λ.ray E n s · + Λ.k.up G)) τ →
      Joined N ε 𝒰 o R A e₁ e₂ (fun m => Λ.k.mid (n m • (Λ.w i).K)) (fun m => Λ.k.mid (n m • (Λ.w i').K)) ρ τ := by
  filter_upwards [exists_reads d] with J reads o
  filter_upwards [reads, exists_leg d J 0 (L := lag d + 1) (by simp), exists_leg d J 0 (L := lag d) (by simp), exists_leg d J o (L := lag d) (by simp)] with N reads flat bent last
  intro P _ X H _ z W U g G e₁ e₂ t Θ 𝓦 k a σ S Λ E i i' j j' κ κ' δ n R A r s l l' Δ Δ' ε x 𝒰 Y 𝕋 T ρ τ bR bA wR wA ⟨E0, k0, slight⟩ fine half dom steps first second
  have δ0 := bR.pos.2; have o0 := o.cast_nonneg (α := ℝ); have d0 := d.cast_nonneg (α := ℝ); have od := mul_nonneg o0 δ0
  have one : (1 : ℝ) ≤ lag d := Nat.one_le_cast.2 (Rays.lag_def d ▸ (Rays.exists_line (d + 1)).choose_spec.choose_spec.1.1.pos)
  choose dom extra using dom
  obtain ⟨f, q₃⟩ : ∃ f, (lag d + o) • (A + R) = f := ⟨_, rfl⟩
  unfold Joined; rw [q₃]
  replace q₃ (m) : f m = (lag d + o) • (A m + R m) := (congrFun q₃ m).symm; have q₁ (m) := (steps m).2.2
  let good : AddSubmonoid (Deg H) := ⟨⟨{u | Cvx u ∧ 0 ≤ u.1}, fun x y => ⟨x.1.add y.1, add_nonneg x.2 y.2⟩⟩, IsConvex.zero, le_rfl⟩
  have pR (m) : R m ∈ good := bR.pulled m; have pA (m) : A m ∈ good := bA.pulled m
  have p₁ (m) : e₁ m ∈ good := (steps m).1; have p₂ (m) : e₂ m ∈ good := (steps m).2.1
  have p₃ (m) : f m ∈ good := q₃ m ▸ nsmul_mem (add_mem (pA m) (pR m)) _
  have b₁ := bR.flat p₁; have b₂ := bA.flat p₂; have c₃ := bA.flat (e := e₂ + f) fun m => add_mem (p₂ m) (p₃ m); have c₄ := bR.flat (e := e₁ + f) fun m => add_mem (p₁ m) (p₃ m)
  have same : R + e₁ + (A + (e₂ + f)) = A + e₂ + (R + (e₁ + f)) := by abel
  have also : (r + fun m => Λ.k.up (e₁ m)) + (s + fun m => Λ.k.up ((e₂ + f) m)) = (s + fun m => Λ.k.up (e₂ m)) + (r + fun m => Λ.k.up ((e₁ + f) m)) :=
    funext fun _ => by simp only [Pi.add_apply, map_add]; abel
  obtain ⟨_, _, _, _, _, deeper, b₃, w₃⟩ : ∃ i₀ j κ l Δ, (i₀ ≤ i ∧ i₀ ≤ i') ∧
      SlopedWallSystem.Bears E i₀ j κ (δ + δ) Λ n (R + e₁ + (A + (e₂ + f))) ((r + fun m => Λ.k.up (e₁ m)) + (s + fun m => Λ.k.up ((e₂ + f) m))) ∧ Λ.Work U 𝓦 (twistStepBound d o k) a κ l Δ E i₀ := by
    obtain le | le := le_total i i'
    · exact ⟨i, j, κ, l, Δ, ⟨le_rfl, le⟩, b₁.add δ0 fun m => ⟨c₃.nef m, c₃.lean m, c₃.mid m, (c₃.pulled m).2⟩, wR⟩
    rw [same, also]
    exact ⟨i', j', κ', l', Δ', ⟨le, le_rfl⟩, b₂.add δ0 fun m => ⟨c₄.nef m, c₄.lean m, c₄.mid m, (c₄.pulled m).2⟩, wA⟩
  obtain ⟨y, ey⟩ : ∃ y : ℝ, y = 2 * (k + (2 * d + 3)) + o + (2 * lag d + 1) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [ey]; positivity
  have room {L : ℕ} (le : L ≤ lag d + 1) : 0 ≤ y ∧ y + L ≤ twistStepBound d o k := ⟨y0, le_add_of_le_of_nonneg (by rify at le; linarith only [ey, le]) (Nat.cast_nonneg _)⟩
  have grow {s c : ℕ → Deg Λ.H'} {g u m} (dom : Dom (X.line.self.all.rich Λ.H') (y • Λ.ray E n s m) g) (L : ℕ) (cv : Cvx u) (le : Cvx (y • c m - L • Λ.k.up u)) :
      Dom (X.line.self.all.rich Λ.H') (y • Λ.ray E n (s + c) m) (g + L • Λ.k.up u) :=
    (dom.add ((Dom.refl (nsmul_mem (nef_of (Λ.k.convex_up₂ cv)) L)).mono (nef_of le))).congr (by simp only [Ribs.ray, Pi.add_apply]; module) rfl
  have step {u} (cv : Cvx u) : Cvx (y • Λ.k.up u - (lag d + 1) • Λ.k.up u) := ((Λ.k.convex_up₂ cv).smul (x := y - (lag d + 1)) (by linarith only [ey, k0, o0, d0, one])).congr
  have dR (m) := (bR.dom_twist half o k0 dom le_rfl m).of_le (bR.ample E m).nef (show _ ≤ y by linarith only [ey, one])
  have dA (m) : Dom (X.line.self.all.rich Λ.H') (y • Λ.ray E n s m) (o • Λ.ray E n s m + Λ.k.up G) := .of_le (bA.ample E m).nef
    (((Dom.refl (nsmul_mem (bA.ample E m).nef o)).add (extra m)).congr (by module) rfl) (show o + k ≤ y by linarith only [ey, k0, d0, one])
  have d₁ (m) := grow (c := fun m => Λ.k.up (e₁ m)) (dR m) _ (p₁ m).1 (step (p₁ m).1); have d₂ (m) := grow (c := fun m => Λ.k.up (e₂ m)) (dA m) _ (p₂ m).1 (step (p₂ m).1)
  have d₃ (m) := grow (c := s + fun m => Λ.k.up ((e₂ + f) m)) (d₁ m) (lag d) (c₃.pulled m).1 (((((bA.nef m).smul y0).add (step (p₃ m).1)).add 
    (Λ.k.convex_up₂ (add_mem (nsmul_mem (pA m) o) (nsmul_mem (pR m) (lag d + o))).1)).add ((Λ.k.convex_up₂ (p₂ m).1).add (step (p₂ m).1)) |>.congr (by simp only [Pi.add_apply, map_add, q₃, map_nsmul]; module))
  have two : 2 * (δ + δ) ≤ ε * E := by nlinarith only [slight, od, δ0, one]
  obtain ⟨⟨σ₁, r₁⟩, ⟨σ₂, r₂⟩, σ₃, r₃⟩ := And.intro (reads b₁ E0 ⟨by linarith only [two, δ0], fine.1⟩ 𝒰 T)
    (And.intro (reads b₂ E0 ⟨by linarith only [two, δ0], fine.1⟩ 𝒰 T) (reads b₃ E0 ⟨two, fine.1⟩ 𝒰 T))
  replace r₁ := r₁.reads (b₁.deep wR fine.2.2 fine.2.1 (by simpa using (room (Nat.zero_le _)).2) d₁)
  replace r₂ := r₂.reads (b₂.deep wA fine.2.2 fine.2.1 (by simpa using (room (Nat.zero_le _)).2) d₂)
  replace r₃ := r₃.reads (b₃.deep w₃ fine.2.2 fine.2.1 (by simpa using (room (Nat.zero_le _)).2) d₃)
  refine ⟨_, _, _, List.forall_mem_cons.2 ⟨r₁.1, List.forall_mem_cons.2 ⟨r₂.1, List.forall_mem_singleton.2 r₃.1⟩⟩,
    ⟨flat bR b₁ wR ⟨E0, le_rfl, le_rfl, ?_⟩ fine (room le_rfl) dR (fun m => ⟨⟨Λ.k.convex_up₂ (p₁ m).1, (p₁ m).1⟩, le_rfl, (b₁.nef m).congr ?_, ?_⟩) first r₁,
      bent b₁ b₃ wR ⟨E0, deeper.1, le_add_of_nonneg_right δ0, ?_⟩ fine (room le_self_add) d₁ (fun m => ⟨⟨c₃.nef m, (c₃.pulled m).1⟩, c₃.above m,
        (((b₁.nef m).add (b₂.nef m)).add (((bA.nef m).smul (lag d).cast_nonneg).add (Λ.k.convex_up₂ (add_mem (nsmul_mem (pA m) o) (nsmul_mem (pR m) (lag d + o))).1))).congr ?_, ?_⟩) r₁ r₃⟩,
    flat bA b₂ wA ⟨E0, le_rfl, le_rfl, ?_⟩ fine (room le_rfl) dA (fun m => ⟨⟨Λ.k.convex_up₂ (p₂ m).1, (p₂ m).1⟩, le_rfl, (b₂.nef m).congr ?_, ?_⟩) second r₂,
    last b₂ (same ▸ also ▸ b₃) wA ⟨E0, deeper.2, le_add_of_nonneg_right δ0, ?_⟩ fine (room le_self_add) d₂ (fun m => ⟨⟨c₄.nef m, (c₄.pulled m).1⟩, c₄.above m,
      (((b₁.nef m).add (b₂.nef m)).add ((((bR.nef m).add (Λ.k.convex_up₂ (pA m).1)).smul (lag d).cast_nonneg).add (((bA.nef m).add (Λ.k.convex_up₂ (pR m).1)).smul o0))).congr ?_, ?_⟩) r₂
      (by rw [← same, ← also]; exact r₃)⟩
  all_goals first | (push_cast; nlinarith only [slight, od, δ0, one]) | (simp only [Pi.add_apply, map_add, map_sub, map_nsmul, SlopedWallSystem.twist, Ribs.ray, q₁, q₃]; module)

end FormsAsCovers.Summit.Prime.Strong
