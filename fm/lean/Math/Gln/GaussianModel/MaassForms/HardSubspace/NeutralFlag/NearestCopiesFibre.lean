import Gln.GaussianModel.Foundations.Cube.Centre.ViewFromLattice
import Gln.GaussianModel.MaassForms.HardSubspace.NeutralFlag.LayersShortSubspaces
import Gln.GaussianModel.MaassForms.HardSubspace.NeutralFlag.ModuleLimit
import Gln.GaussianModel.MaassForms.HardSubspace.NeutralFlag.NearestLattice

noncomputable section
namespace Maass.HardSubspace₂.View
open Filter Topology MeasureTheory Matrix GaussianFoundations GaussianFoundations.Cost GaussianFoundations.Cube.CubeVolumes GaussianFoundations.Cube.Space Maass.HardSubspace₂.View.Lat Maass.HardSubspace₂.View.Model
open GaussianFoundations.Cube (Acts Lengths image const)
variable {K A s P : Type} [Field K] [Ring A] [Fintype s] [DecidableEq s] [Fintype P] {Φ : Coeffs K A} {T : Letters s} {v : P → AbsoluteValue K ℝ} {D B : ℝ}

variable (Φ T v D B) in
structure Fibre where
  L : Lin
  [ranked : Ranked L]
  [module : Module (Matrix s s A) L.M]
  [acts : Acts (Matrix s s A) L]
  y : GaussianFoundations.Flag (L.Sub Unit)
  top : y (-B) = ⊤
  bot : y B = ⊥
  obeys : ∀ p ∈ T, ∀ t, ∀ x ∈ y t, p.1.map (Int.cast : ℤ → A) • x ∈ y (t - p.2)
  keeps (a : A) (t) : ∀ x ∈ y t, scalar s a • x ∈ y t
  far : 2 * D ≤ displacement (y.map (turning A s)) unimodular_swap ^ 2
  J : Type
  c : J → L.Sub Unit
  top_mem : ⊤ ∈ Set.range c
  step_mem (t) : y t ∈ Set.range c
  lengths : Lengths (fun p : Option P => order s Φ (p.elim (zero K) v)) fun _ _ _ _ f C => rk (image f (const fun k => c (C k)))

attribute [instance] Fibre.ranked Fibre.module Fibre.acts

theorem eps_zero : Tendsto eps 𝒩 (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left 𝒩_le

namespace Centre
variable {G : Given Φ T v D} (c : Centre G) (Λ : Limit (Matrix s s A) 𝒩₂ c.prerank)

def view : Cube.Space.View (Λ.K.Sub Unit) c.M where
  top X := Λ.lim fun i => c.top i (X.1 i.2)
  top_inf X := congrArg Λ.lim <| funext fun i => Lin.Sub.ext fun x => by
    simp only [Centre.mem_top]; exact exists_congr fun y => and_congr_left' (and_iff_left y.2)
  top_sup h h' := (congrArg Λ.lim (funext fun i => c.top_sup i (h i.2) (h' i.2))).trans (Λ.sup _ _)
  one := by simp
  tendsto X := by
    have t := tendsto_ultra (U := 𝒩) (f := fun k => (ex (tw (-eps k) X) c.M - ex X c.M) / eps k) 0 1 <| .of_forall fun k => by
      have l := le_tw X (neg_nonpos.2 (eps_pos k).le)
      refine ⟨div_nonneg (sub_nonneg.2 (ex_mono l le_rfl)) (eps_pos k).le, (div_le_one (eps_pos k)).2 ?_⟩
      linarith [ex_triangle (tw (-eps k) X) X c.M, ex_swap X (tw (-eps k) X), ex_of_le l, volume_twist₂ (-eps k) X]
    rw [tendsto_nhds_unique (Λ.tendsto _) ((tendsto_twice (fun k => ((tendsto_ex (tw (-eps k) X) c.M).sub (tendsto_ex X c.M)).div_const (eps k)) t).congr
      fun i => (c.rank_top i (X.1 i.2)).symm)]
    simpa using tendsto_slope (convex_ex X c.M) (by simpa using t)

theorem stable {C : ℝ} (hC : 0 ≤ C) (min : ∀ n k N, Fixed N → tw (eps k) (c.M.1 n) ≤ N →
      ∫ a in -C..C, ex (tw a (unit G) ⊓ N) (tw (eps k) (c.M.1 n)) ≤ C * ex N (tw (eps k) (c.M.1 n)) + (2 * eps n + eps k ^ 2))
    {Z} (h : Λ.cls c.short Z) : ∫ a in -C..C, rk ((Λ.lim fun i => c.top i (tw a (unit G))) ⊓ Z) ≤ C * rk Z := by
  obtain ⟨X, p, rfl⟩ := h
  choose N fx above below e using fun i => c.exists_top i (p i)
  obtain rfl := funext e
  have r a : Tendsto (fun i => ex (tw a (unit G) ⊓ N i) (tw (eps i.1) (c.M.1 i.2)) / eps i.1) 𝒩₂
      (𝓝 (rk ((Λ.lim fun i => c.top i (tw a (unit G))) ⊓ Λ.lim fun i => c.top i (N i)))) := by
    convert Λ.tendsto fun i => c.top i (tw a (unit G)) ⊓ c.top i (N i) using 2 with i
    · rw [← c.top_inf i (above i), c.rank_top_of_le i (inf_le_right.trans (below i))]
    · rw [Λ.inf]
  have anti (i : ℕ × ℕ) : Antitone fun a => ex (tw a (unit G) ⊓ N i) (tw (eps i.1) (c.M.1 i.2)) / eps i.1 :=
    fun _ _ l => div_le_div_of_nonneg_right (ex_mono (inf_le_inf_right _ (tw_anti _ l)) le_rfl) (eps_pos _).le
  have t := tendsto_integral anti (fun a b l => le_of_tendsto_of_tendsto' (r b) (r a) fun i => anti i l) r (neg_le_self hC)
  have e := tendsto_twice (f := fun k n => 2 * eps n / eps k + eps k)
    (fun k => by simpa using ((eps_zero.const_mul 2).div_const (eps k)).add_const (eps k)) eps_zero
  refine (le_of_tendsto_of_tendsto' t (((Λ.tendsto fun i => c.top i (N i)).const_mul C).add e) fun i => ?_).trans_eq (add_zero _)
  have := eps_pos i.1
  rw [intervalIntegral.integral_div, c.rank_top_of_le i (below i), div_le_iff₀ this]
  exact (min i.2 i.1 _ (fx i) (above i)).trans_eq (by field_simp)

end Centre

namespace Given
variable (G : Given Φ T v D)

theorem vol_unit (ι : Type) [Fintype ι] : (base G).measure.vol (sum (fun _ : ι => unit G) (base G).spot) = 0 := by
  classical
  let V (ι : Type) [Fintype ι] := (base G).measure.vol (sum (fun _ : ι => unit G) (base G).spot)
  have o (ι : Type) [Fintype ι] [DecidableEq ι] : (base G).spot.order.Open (1 : Matrix ι ι (Entry A s)) ∧ V ι = (base G).measure.fn (1 : Matrix ι ι (Entry A s)) := by
    have e : sum (fun _ : ι => unit G) (base G).spot = (base G).spot.order.span (1 : Matrix ι ι (Entry A s)) := by ext; simp [Order.mem_span]
    have o := (isLat ..).thick.mono e.le
    exact ⟨o, (congrArg _ e).trans ((base G).measure.vol_span o)⟩
  have add (μ ι κ : Type) [Fintype μ] [Fintype ι] [Fintype κ] (h : Fintype.card μ = Fintype.card (ι ⊕ κ)) : V μ = V ι + V κ := by
    rw [(o μ).2, (o ι).2, (o κ).2, ← (base G).measure.add _ _ (o ι).1 (o κ).1, fromBlocks_one]
    exact ((base G).measure.congr (o _).1 (Fintype.equivOfCardEq h) (Fintype.equivOfCardEq h) (by simp [one_apply])).2
  have z n : V (Fin n) = 0 := by
    induction n with
    | zero => linarith [add (Fin 0) (Fin 0) (Fin 0) rfl]
    | succ n h => rw [add _ (Fin n) Unit (by simp), h, zero_add]; exact (o Unit).2.trans G.isVolume.one
  exact (add ι (Fin (Fintype.card ι)) (Fin 0) (by simp)).trans (by simp [z])

theorem vol_merge (a : ℝ) :
    G.vol (merge A (Equiv.prodPUnit s).symm a) = (base G).len (pi A s a • (exchange A s).map θ) (fun _ => unit G) (unit G) := by
  rw [show merge A (Equiv.prodPUnit s).symm a = fromCols 1 (pi A s a • (exchange A s).map θ) from Matrix.ext <| by
    rintro i (j | j) <;> simp [merge, exchange, θ_apply, single, eq_comm]]
  generalize pi A s a • (exchange A s).map θ = m
  have e : (sum (fun _ => unit G) (base G).spot).map (act m) ⊔ sum (fun _ => unit G) (base G).spot = (base G).spot.order.span (fromCols (1 : Matrix s s _) m) := by
    ext y; rw [AddSubgroup.mem_sup, Order.mem_span]; constructor
    · rintro ⟨_, ⟨x, h, rfl⟩, z, k, rfl⟩; exact ⟨Sum.elim z x, Sum.rec (mem_box.1 k) (mem_box.1 h), by simp [add_comm]⟩
    · rintro ⟨x, h, rfl⟩; exact ⟨_, ⟨x ∘ .inr, mem_box.2 fun _ => h _, rfl⟩, x ∘ .inl, mem_box.2 fun _ => h _, by simp [add_comm]⟩
  rw [len, vol_unit, sub_zero, e]
  exact ((base G).measure.vol_span ((isLat ..).thick.mono (le_sup_right.trans e.le))).symm

def origin : Lim (Lat G) := ⟨fun _ => unit G, IsCau.mk (by simpa [gap, ex, Vanishes] using tendsto_const_nhds)⟩

theorem le_dsq_origin [Nonempty s] {M : Lim (Lat G)} (f : ∀ n, Fixed (M.1 n)) (h : Cube.Space.Near G.origin M) : D ≤ auxiliarySquare G.origin M := by
  have k a : G.vol (merge A (Equiv.prodPUnit s).symm (2 * a)) ≤ Fintype.card s * (ex (tw a G.origin) M + ex (tw a M) G.origin) := by
    refine ge_of_tendsto' (((tendsto_ex ..).add (tendsto_ex ..)).const_mul _) fun n => ?_
    have := (base G).len_sub (pi A s (2 * a) • (exchange A s).map θ) (fun _ => unit G) (fun _ => tw (-a) (M.1 n)) (unit G) (tw a (M.1 n))
    rw [← vol_merge, len_eq, kept, inf_eq_left.2] at this
    · simpa [ex_tw_right, origin, mul_add] using this
    refine fun x hx => mem_box.2 fun i => ?_
    have : act ((exchange A s).map θ) x i ∈ (tw (-a) (M.1 n)).on _ := sum_mem fun j _ => (f n).tw _ _ j i ⟨_, mem_box.1 hx j, rfl⟩
    rw [mem_tw] at this ⊢; simpa [smul_smul, ← shift_add, two_mul] using this
  have := integral_mono_of_nonneg (.of_forall fun a => (len_nonneg _).trans (G.vol_merge (2 * a)).ge) ((Integrable.add h.1 h.2).const_mul _) (.of_forall k)
  rw [integral_comp_mul_left_Ioi (fun a => G.vol (merge A (Equiv.prodPUnit s).symm a)) 0 two_pos, mul_zero, integral_const_mul, smul_eq_mul] at this
  refine le_of_mul_le_mul_right (G.far.trans ?_) (by positivity)
  simp only [auxiliarySquare, Pi.add_apply] at this ⊢; linarith

theorem fibre [Nonempty s] (G : Given Φ T v D) (hc : Φ.Covers v) (hB : 1 ≤ B) (w : ∀ i j, ∃ l : ℕ, l ≤ B ∧ T.Word (single i j 1) l) :
    Nonempty (Fibre Φ T v D (B + 1)) := by
  obtain ⟨H, f, u, l⟩ := exists_hull (unit G)
  have l : H ≤ tw (-B) (unit G) := le_def.2 fun ω => l ω _ fun i j => by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, b, w⟩ := w i j
    refine mem_tw.2 (shift_mem (a := n) ?_ (by simpa))
    have e : (single i j 1).map Int.cast = single i j (1 : A) := by ext; simp [single_apply]
    simpa [smul_smul, e] using ω.order.smul_mem (Volume.word_mem w) hx
  obtain ⟨M, h⟩ := exists_nearest (S := Fixed) Fixed.sup Fixed.inf Fixed.tw f hB (by simpa using tw_mono (le_refl B) l) u
  choose f lo hi vol min using h
  let c : Centre G := ⟨M, f, hc⟩
  obtain ⟨Λ⟩ := nonempty_limit (Matrix s s A) 𝒩₂ c.prerank
  let W : Cube.Space.View _ M := c.view Λ
  have near : Cube.Space.Near G.origin M := ⟨under_tw (c := B) lo, under_tw (c := B) hi⟩
  have mean : (W.flag near).mean = 0 :=
    (W.mean_flag near).trans (tendsto_nhds_unique ((tendsto_volume₂ _).sub (tendsto_volume₂ M)) (squeeze_zero_norm vol eps_zero))
  have top {t} (h : t ≤ -B) : W.flag near t = ⊤ :=
    (congrArg Λ.lim (funext fun i => c.top_eq_top i (by simpa [origin] using tw_mono h (hi i.2)))).trans Λ.top
  have bot {t} (h : B + 1 ≤ t) : W.flag near t = ⊥ := (congrArg Λ.lim (funext fun i => c.top_eq_bot i <| by
    have : eps i.1 ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    simpa [origin] using tw_mono (by linarith : eps i.1 ≤ t - B) (lo i.2))).trans Λ.bot
  have stable Z (h : Λ.cls c.short Z) : (W.flag near).meanOn Z ≤ 0 := by
    rw [meanOn_eq (by positivity : 0 ≤ 2 * B) (top (by linarith)) (bot (by linarith)), sub_nonpos]
    exact c.stable Λ (by positivity) min h
  have far := far_turning (A := A) (s := s) stable
    (fun t => ⟨_, fun i => c.short_turn i (tw t (unit G)), (Λ.lim_image ..).trans (congrArg _ (Λ.lim_const fun _ i => c.top i (tw t (unit G))))⟩) mean
  have ρ : c.ρ = @fun ι κ (_ : Fintype ι) (_ : Fintype κ) (f : Matrix ι κ (Matrix s s A)) (X : κ → c.J) => rk (image f (const fun k => W.top (X k).1)) := by
    funext ι κ _ _ f X
    have := (Λ.tendsto _).congr fun i => c.rank_image i f X
    rw [Λ.lim_image, Λ.lim_const] at this
    exact tendsto_nhds_unique (c.tendsto_approx ..) this
  refine ⟨{ L := Λ.K, y := W.flag near, top := top (by linarith), bot := bot le_rfl, J := c.J, c := fun X => W.top X.1, lengths := ρ ▸ c.lengths
            far := by linarith [W.norm_flag near, G.le_dsq_origin f near]
            obeys p h t := Λ.maps fun i => c.smul_mem_top i (Subring.subset_closure (.inr ⟨p, h, by simp⟩)) t
            keeps a t := Λ.maps fun i => ?_
            top_mem := ⟨⟨M, le_rfl⟩, (congrArg Λ.lim (funext fun i => c.top_eq_top i le_rfl)).trans Λ.top⟩
            step_mem t := ⟨⟨tw t G.origin ⊓ M, inf_le_right⟩, W.top_inf _⟩ }⟩
  have := c.smul_mem_top i (Subring.subset_closure (.inl ⟨a, 0, small_zero a (by simp), rfl⟩)) t
  rwa [sub_zero] at this

end Given
end Maass.HardSubspace₂.View
