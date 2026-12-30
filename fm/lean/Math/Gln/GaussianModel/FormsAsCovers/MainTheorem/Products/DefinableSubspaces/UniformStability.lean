import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.SmallTwistBound

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage
open Summit.Model.Over (Kernels)
open Roofs (Cv)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {g e : Point} {ε : ℝ} {W : Stage F}

theorem eventually_iff_le {p : ℚ≥0 → Prop} : (∀ᶠ t in 𝓝 0, p t) ↔ ∃ v > 0, ∀ t ≤ v, p t := nhds_bot_basis_Iic.eventually_iff

theorem tendsto_raise (g : Point) : Tendsto (g + Dir.fast.by ·) (𝓝 0) (𝓝 g) :=
  (continuous_const.add (continuous_single (A := fun _ => ℚ≥0) Dir.fast)).tendsto' _ _ (by simp)

theorem size_le_map (z : W.Scalar e) (u : ∀ n, IsUnit (z.1 n).1) (h : ∀ᶠ n in F.𝒰, Kernels (W.M n) (F.deg g n) (F.deg e n) (ε * W.unit n)) (I : W.Part) :
    I.size g ≤ (z.endo.map I).size (g + e) + ε := by
  have k : exc g (z.endo.comap ⊥) ⊥ ≤ ε := by
    rw [← Order.Ideal.principal_bot, Endo.comap_principal]
    refine le_of_tendsto (tendsto_excess₂ ..) (h.mono fun n h => (div_le_iff₀ (W.pos n)).2 ?_)
    have := sub_le_iff_le_add'.2 (h _ (z.2 n) (u n))
    rwa [← Model.ker_eq (Rk_finite ⊤ ⊥), add_sub_cancel_left] at this
  have bot g : Part.size (⊥ : W.Part) g = 0 := by rw [← Order.Ideal.principal_bot, Sub.size_principal, Sub.size_bot]
  have := excess_triangle₃ g I (z.endo.comap ⊥) ⊥
  rw [← z.scalar_excess_map_eq_comap, excess_eq_size_sub_size_of_le (I := I) bot_le, excess_eq_size_sub_size_of_le (I := z.endo.map I) bot_le, bot, bot] at this; linarith

theorem eventually_kernels (W : Stage F) (g : Point) (pos : 0 < ε) : ∀ᶠ t in 𝓝 0, ∀ g' ≤ g, ∀ᶠ n in F.𝒰, ∃ δ > (0 : ℝ),
    Kernels (W.M n) (F.deg g' n) (F.deg (Dir.fast.by t) n + δ • (convex P).polar H) (ε * W.unit n) := by
  obtain ⟨K, l⟩ := Finite.exists_le fun i => (g i : ℝ)
  obtain ⟨θ, p, h⟩ := exists_kernels W K pos
  refine (eventually_mul_lt 2 p).mono fun t small g' le => h.mono fun n h => ?_
  obtain ⟨δ, z, c⟩ := (isAmpleDegree_deg F (g := 1) (fun _ => one_pos) n).mono (half_pos p) (convex_smul_deg_sub_deg F (K := θ / 2) (g := Dir.fast.by t) (e := 1)
    (fun i => by cases i <;> simp <;> linarith) n) rfl
  exact ⟨δ, z, h (cv_frame_deg ..) (convex_smul_deg_sub_deg F (fun i => (NNRat.cast_le.2 (le i)).trans (by simpa using l i)) n) c.is⟩

theorem exists_pow (m : Mult ι) (pos : 0 < ε) : ∃ δ > 0, ∀ {W : Stage F} {n a v}, Kernels (W.M n) a v (δ * W.unit n) → Kernels ((W.pow m).M n) a v (ε * (W.pow m).unit n) := by
  obtain ⟨C, c⟩ := m.le
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt pos C
  refine ⟨δ, p, fun {W n _ _} h => (kernels_power _ h).mono ?_⟩
  have := W.pos n; have := m.pos n
  grw [Fintype.card_fin, c n]; nlinarith [mul_pos (m.pos n) (W.pos n)]

theorem excess_kernel (z : W.Scalar e) (g) (I B : W.Part) : exc g (I ⊓ z.endo.comap B) B = exc g I B - exc (g + e) (z.endo.map I) B := by
  rw [z.scalar_excess_map_eq_comap, eq_sub_iff_add_eq', ← excess_inf_right₂, inf_of_le_right (z.endo.gc.le_u (z.map_le B))]

theorem kernel_le (z : W.Scalar e) {I J B : W.Part} (s : Sits g I (J ⊔ B)) :
    exc g I B - exc (g + e) (z.endo.map I) B ≤ exc g J B - exc (g + e) J B + (J.size (g + e) - (z.endo.map J).size (g + e)) := by
  have := (s.inf (.of_le (le_refl (z.endo.comap B)))).excess_le_excess₂ (.of_le (le_refl B))
  rw [excess_kernel, excess_kernel, excess_sup_self₂] at this
  linarith [excess_eq_size_sub_size_of_le (z.map_le J) (g + e), excess_triangle₃ (g + e) J (z.endo.map J) B, excess_mono₂ (z.endo.gc.monotone_l (le_sup_left (a := J) (b := B))) (le_refl B) (g + e)]

theorem exists_corner {W' : Stage F} {c : Lat.Copy W W'} {π 𝒟 𝒟'} (m : c.Maps π 𝒟 𝒟') : ∃ B, ∀ {g}, 𝒟.Has g → Sits g (m.transfer.map g ⊤) (B ⊔ 𝒟'.bot) ∧
    exc g B 𝒟'.bot = Sub.size (⊤ : W.Sub) g - 𝒟.base.size g ∧ B.size g = Sub.size (⊤ : W.Sub) g := ⟨π.map (.principal ⊤), fun p =>
  have all := Copy.Tracks.principal (Copy.Holds.top (c := c) p.pos)
  ⟨by simpa using! m.sits_map all, (all.excess_map_corner_eq (.principal (m.base p)) m.corner).trans (by rw [excess_principal, top_sup_eq]), (all.size m.corner).trans (Sub.size_principal ..)⟩⟩

variable (K : Rounding F.first) (K' : Rounding F.second) {E : Stage F}

set_option maxHeartbeats 500000 in
theorem eventually_injective (p : (K.both K' E).Has g) (pos : 0 < ε) : ∀ᶠ t in 𝓝 0, ∀ (D) (c : Lat.Copy E D), c.IsThin →
    ∀ z : (K.on (K'.on D)).Scalar (Dir.fast.by t), (∀ n, IsUnit (z.1 n).1) → (∀ I, Part.size I g ≤ (z.endo.map I).size (g + Dir.fast.by t) + ε) ∧
      ∀ I, Sits g I ((c.both K K').map g ⊤) → exc g I (K.both K' D).bot ≤ exc (g + Dir.fast.by t) (z.endo.map I) (K.both K' D).bot + ε := by
  have third : 0 < ε / 3 := by positivity
  obtain ⟨δ, q, one⟩ := exists_pow (F := F) K.toMult third
  obtain ⟨γ, q, two⟩ := exists_pow (F := F) K'.toMult q
  obtain ⟨_, tame, rfl⟩ := (((Family.Def.bot p).isTame (K.isFine_both K' E)).and_eventually (Union.large_principal (K.both K' E).base ▸ eventually_pure.2 rfl :
    ∀ᶠ N in Union.large (.principal _), N = (K.both K' E).base)).exists
  have top := (continuousAt_size (Sub.IsTame.top (W := K.on (K'.on E)) p.pos)).tendsto.comp (tendsto_raise g)
  filter_upwards [eventually_kernels E g q, top.eventually_lt_const (lt_add_of_pos_right _ third),
    (top.sub ((continuousAt_size (add_zero g ▸ tame 0)).tendsto.comp (tendsto_raise g))).eventually_const_lt (sub_lt_self _ third)] with t ker up down D c thin z u
  have size := size_le_map z u (((ker g le_rfl).and thin).mono fun n ⟨⟨_, p, k⟩, h⟩ => one (two (h (F.convex_deg ..) (F.convex_deg ..) p k)))
  refine ⟨fun I => by linarith [size I], fun I s => ?_⟩
  obtain ⟨B, b⟩ := exists_corner (c.maps_both K K')
  simp only [Function.comp_apply] at up down
  linarith only [kernel_le z (s.trans (b p).1), (b p).2, (b (p.add (Dir.fast.by t))).2, size B, up, down]

theorem eventually_steady {I} (h : (K.both K' E).Def g I) (calm : (K.both K' E).HasSmallDefect g I) (pos : 0 < ε) : ∀ᶠ v in 𝓝 0, ∀ (D) (c : Lat.Copy E D), c.IsThin →
    (K.both K' D).Steady g ((c.both K K').map g I) ((c.both K K').map g ⊤) v ε := by
  obtain ⟨w, p, k⟩ := eventually_iff_le.1 ((eventually_iff_le.2 (calm _ (half_pos pos))).and (eventually_injective K K' h.has (half_pos pos)))
  refine eventually_iff_le.2 ⟨w, p, fun v l D c thin => ?_⟩
  have bot {g I} (h : (K.both K' E).Def g I) {J} (e : gap g ((c.both K K').map g I) J = 0) :=
    ((c.both K K').exc h (.bot h.has)).symm.trans (excess_congr_of_gap_eq_zero e ((c.both K K').bot h.has))
  have grow {t} (m : t ≤ v) := (bot (h.span (e := Dir.fast.by t) (K.isFine_both ..) (by simp)) ((c.both K K').span (by simp) (by simp) (by simp) h)).ge.trans (k t (m.trans l)).1
  rw [bot h (J := (c.both K K').map g I) (by simp [gap])] at grow
  have le := (c.both K K').mono g (le_top (a := I))
  have low := ((c.both K K').isDef h).bot_le (K.isFine_both ..)
  generalize (c.both K K').map g I = J at *
  refine ⟨fun {t} z m u => ?_, fun {t} z m u => ?_⟩ <;> have ker := ((k t (m.trans l)).2 D c thin z u.isUnit).2 <;>
    have sub : z.endo.map J ≤ (K.both K' D).span _ J := le_sup_of_le_left (map_le_span z J)
  · have := excess_sup_left₂ (g + Dir.fast.by t) ((K.both K' D).span (Dir.fast.by t) J) (z.endo.map J) (K.both K' D).bot
    rw [sup_of_le_left sub] at this; linarith [grow m, ker J (.of_le le)]
  · have := ker (_ ⊓ z.endo.comap ((K.both K' D).span (Dir.fast.by t) J)) (.of_le inf_le_left)
    rw [excess_eq_size_sub_size_of_le (low.trans (le_inf le (z.endo.gc.le_u sub)))] at this
    rw [excess_eq_size_sub_size_of_le (le_inf le (z.endo.gc.le_u sub))]
    linarith [grow m, excess_eq_size_sub_size_of_le low g, excess_mono₂ (z.endo.gc.l_le (inf_le_right (a := (c.both K K').map g ⊤) (b := z.endo.comap ((K.both K' D).span (Dir.fast.by t) J))))
      (le_refl (K.both K' D).bot) (g + Dir.fast.by t)]

end FormsAsCovers.Summit.Products.Bridges
