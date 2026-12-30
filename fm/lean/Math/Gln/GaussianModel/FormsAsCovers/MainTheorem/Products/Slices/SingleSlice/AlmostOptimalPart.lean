import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SingleSlice.LowSlopeSpans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Transport.Main

noncomputable section
namespace FormsAsCovers.Summit.Products.Lat.SingleSlice
open Grand.Limit Filter Topology Finset Stage Flight
open Order.Ideal (principal)
set_option linter.unusedSectionVars false

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W W' : Stage F} {𝒟 : Family W} {𝒟' : Family W'}
  {K : Rounding F.first} {K' : Rounding F.second} {E E' E'' : Stage F} {Δ : Deform F} {g o : Point}
  {w : Weight} {R q : ℕ} {f : ℚ≥0} {C μ ν η τ β : ℝ} {A B : Part (K.on (K'.on E))} {c : Lat.Copy E E'}

structure Choice (c : Lat.Copy E E') (g : Point) (q R : ℕ) (f : ℚ≥0) (A B : Part (K.on (K'.on E))) (η τ : ℝ) where
  b : Bridge (K.both K' E') R (Dir.fast.by (R * f))
  Y : Part (K.on (K'.on E'))
  left : (K.both K' E).Def g A
  right : (K.both K' E).Def g B
  le : A ≤ B
  prep : c.IsPrepared
  carries : b.Carries g q ((c.both K K').map g A) ((c.both K K').map g B) ((c.both K K').map g ⊤) η τ
  inside : Inside b g ((c.both K K').map g A) ((c.both K K').map g B) Y

theorem Inside.copy {c : Lat.Copy W W'} {π} (m : c.Maps π 𝒟 𝒟') (prep : c.IsPrepared) {b : Bridge 𝒟 R (Dir.fast.by (R * f))} {b' : Bridge 𝒟' R (Dir.fast.by (R * f))} {A B Y A' B'}
    (h : Inside b g A B Y) (light : Light b g q B C) (x : Twin m.transfer g A A') (y : Twin m.transfer g B B') (le : A' ≤ B') (r : Twin m.transfer g b.roof b'.roof) (p : 0 ≤ μ)
    (moved : ∀ ⦃I I'⦄, Twin m.transfer g I I' → Same (g + Dir.fast.by (R * f)) (b'.moved I') (m.transfer.map (g + Dir.fast.by (R * f)) (b.moved I))) :
    ∃ Y', Inside b' g A' B' Y' ∧ Light b' g q B' C ∧ Twin m.transfer (g + Dir.fast.by (R * f)) (b.moved Y) (b'.moved Y') ∧
      ∀ (Δ : Deform F) [Δ.Fits 𝒟] [Δ.Fits 𝒟'], score Δ b' w μ g q Y' ≤ score Δ b w μ g q Y := by
  have twin := ((Twin.of m.transfer h.isDef).sup x).inf ((r.inf y).sup x)
  rw [sup_of_le_left h.lower, inf_of_le_left h.upper] at twin
  have up {I I'} (t : Twin m.transfer g I I') : Twin m.transfer _ (b.moved I) (b'.moved I') := ⟨Slices.moved_def b t.left, Slices.moved_def b' t.right, moved t⟩
  exact ⟨_, ⟨x.right, y.right, r.right, le, twin.right, le_inf le_sup_right le_sup_right, inf_le_right⟩,
    ⟨(y.mass m.fine m.fine').trans_le light.1, fun o k => (((up y).span m.fine m.fine' (plain_rows k)).mass m.fine m.fine').trans_le (light.2 o k)⟩, up twin, fun Δ _ _ =>
    add_le_add (twin.value_le prep w) (mul_le_mul_of_nonneg_left (sum_le_sum fun o k => ((up twin).span m.fine m.fine' (plain_rows k)).value_le prep _) p)⟩

theorem definable_roof₂ {b : Bridge (K.both K' E) R (Dir.fast.by (R * f))} {T} (h : b.Carries g q A B T η τ) : (K.both K' E).Def g b.roof := by
  have := (h.held _ (.head _) 0 (Nat.zero_le _) 0 (Nat.zero_le _)).respects.isDef
  rwa [Flight.grid_nil, add_zero] at this

theorem concave_score_of_nonneg {𝓢 : Profiles} {Δ : 𝓢.Ψ → Deform F} (fine : 𝒟.IsFine) (h : ∀ ⦃g I⦄, 𝒟.Def g I → 𝓢.Concave fun ψ => (Δ ψ).φ 𝒟 g I) (p : 0 ≤ μ)
    (b : Bridge 𝒟 R (Dir.fast.by (R * f))) {Y} (y : 𝒟.Def g Y) : 𝓢.Concave fun ψ => score (Δ ψ) b w μ g q Y :=
  have key (w) {g I} (i : 𝒟.Def g I) : 𝓢.Concave fun ψ => value (Δ ψ) 𝒟 w g I := by simp only [value, add_sub_assoc]; exact ((h i).mul w.m_nonneg).add (.const _)
  (key w y).add ((Profiles.Concave.sum _ fun _ m => key _ ((Slices.moved_def b y).span fine (plain_rows m).1)).mul p)

variable (U : Setup F) [∀ E, U.Fits (K.both K' E)]
include U

theorem Choice.exists_next (x : Choice c g q R f A B η τ) (light : Light x.b g q ((c.both K K').map g B) C) {c' : Lat.Copy E' E''} (prep : c'.IsPrepared) (w) (p : 0 ≤ μ) :
    ∃ y : Choice (c.trans c') g q R f A B η τ, Light y.b g q (((c.trans c').both K K').map g B) C ∧
      Twin (c'.both K K') (g + Dir.fast.by (R * f)) (x.b.moved x.Y) (y.b.moved y.Y) ∧
      ∀ (Δ : Deform F) [Δ.Fits (K.both K' E')] [Δ.Fits (K.both K' E'')], score Δ y.b w μ g q y.Y ≤ score Δ x.b w μ g q x.Y := by
  have l := Twin.step c c' x.left; have r := Twin.step c c' x.right; have t := Twin.step c c' (.top x.left.has)
  obtain ⟨b, carries, roof, moved⟩ := x.carries.copy U c' (A' := ((c.trans c').both K K').map g A) (B' := ((c.trans c').both K K').map g B) (T' := ((c.trans c').both K K').map g ⊤)
    (List.forall_mem_cons.2 ⟨⟨l.1, l.2, l.3⟩, List.forall_mem_cons.2 ⟨⟨r.1, r.2, r.3⟩, List.forall_mem_singleton.2 ⟨t.1, t.2, t.3⟩⟩⟩)
  obtain ⟨Y, inside, rest⟩ := x.inside.copy (w := w) (b' := b) (c'.maps_both K K') ((prep.pow _).pow _) light l r (Transfer.mono _ g x.le) ⟨x.inside.roof, definable_roof₂ carries, roof⟩ p
    fun _ _ t => moved t.1 t.2 t.3
  exact ⟨⟨b, Y, x.left, x.right, x.le, x.prep.trans c', carries, inside⟩, rest⟩

theorem Choice.exists_best {𝓢 : Profiles} {Q} (Δ : 𝓢.Ψ → Deform F) [∀ ψ E, (Δ ψ).Fits (K.both K' E)] (x : Choice c g q R f A B η τ) (slice : 𝓢.Slice (1 / 2) Q)
    (concave : ∀ E ⦃g I⦄, (K.both K' E).Def g I → 𝓢.Concave fun ψ => (Δ ψ).φ (K.both K' E) g I) (slope : 0 ≤ w.l) (νp : 0 < ν) (τp : 0 < τ) (βp : 0 < β) :
    ∃ (D : Stage F) (c : Lat.Copy E D) (x : Choice c g q R f A B η τ), 𝓢.Slice β fun χ => Q χ ∧ Best (Δ χ) x.b w g q ((c.both K K').map g A) ((c.both K K').map g B) x.Y ν τ ∧
      ∀ ⦃D'⦄ (c' : Lat.Copy D D'), c'.IsPrepared → ∃ y : Choice (c.trans c') g q R f A B η τ, Twin (c'.both K K') (g + Dir.fast.by (R * f)) (x.b.moved x.Y) (y.b.moved y.Y) ∧
        Best (Δ χ) y.b w g q (((c.trans c').both K K').map g A) (((c.trans c').both K K').map g B) y.Y ν τ := by
  obtain ⟨C, light⟩ := exists_light x.b g q ((c.both K K').map g B)
  obtain ⟨μ, μp, t, tp, slack⟩ := exists_slack F R q f C slope νp τp
  let Ω := (D : Stage F) × (c : Lat.Copy E D) × {x : Choice c g q R f A B η τ // Light x.b g q ((c.both K K').map g B) C}
  have : Nonempty Ω := ⟨_, c, x, light⟩
  obtain ⟨⟨D, c, x, light⟩, s⟩ := slice.best (C := Ω) (v := fun x ψ => score (Δ ψ) x.2.2.1.b w μ g q x.2.2.1.Y)
    (B := #(rows R f q) * (w.up.norm * (2 * C)) * μ + w.norm * (2 * C)) (fun x => concave_score_of_nonneg (K.isFine_both ..) (concave _) μp.le _ x.2.2.1.inside.isDef)
    (fun ⟨_, _, x, l⟩ ψ => (sub_le_iff_le_add.1 (abs_sub_abs_le_abs_sub ..)).trans
      (add_le_add (x.inside.abs_score_sub_value_le (Δ ψ) l w μp.le) (abs_value x.inside.isDef (x.inside.light l).1 w))) tp βp
  refine ⟨D, c, x, s.mono fun χ ⟨hQ, best⟩ => ⟨hQ, slack x.inside light fun N n => best ⟨_, c, { x with Y := N, inside := n }, light⟩, fun D' c' prep => ?_⟩⟩
  obtain ⟨y, light, twin, le⟩ := x.exists_next U light prep w μp.le
  exact ⟨y, twin, slack y.inside light fun N n => (le _).trans (best ⟨_, _, { y with Y := N, inside := n }, light⟩)⟩

end FormsAsCovers.Summit.Products.Lat.SingleSlice
