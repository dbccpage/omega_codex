import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Smith.LayerWeights
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.InvertibleConstants
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub MeasureTheory Filter Topology
open Grand.Volume (Exact)
open scoped NNReal
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {G : Type} [Group G] [TopologicalSpace G] {m : ℕ}

namespace Banded
variable {Z : Type} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] [MulAction G Z] (B : Banded k Z G)

theorem exists_pair (a b : B.ring) : ∃ z, ∀ (ρ : B.ring →+* Op Ω) {X}, (∀ x, Keeps (ρ x) X) → exc ((ρ a).range ⊔ (ρ b).range) X = 2 * exc (ρ z).range X := by
  obtain ⟨e, mul, sum, comm⟩ : ∃ e : Fin 2 → Fin 2 → B.ring, (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧ e 0 0 + e 1 1 = 1 ∧
      ∀ i j, Commute (e i j) a ∧ Commute (e i j) b := by
    obtain ⟨e, h, mem⟩ := FormsAsCovers.Blur.ModuleRanks.Models.exists_units (Grand.Variety.emb (Op k.lin) (Op Ω)) (Fin 2) {a.1, b.1} (by simp)
    exact ⟨fun i j => ⟨e i j, (mem i j).1.elim fun c e => e ▸ (B.con c).2⟩, fun _ _ _ _ => Subtype.ext ((h.mul ..).trans (by split <;> rfl)), Subtype.ext (by simpa using h.sum),
      fun i j => ⟨Subtype.ext ((mem i j).2 a (by simp)).symm, Subtype.ext ((mem i j).2 b (by simp)).symm⟩⟩
  refine ⟨e 0 0 * a + e 0 1 * b, fun ρ X keeps => ?_⟩
  replace mul (i j k l v) : ρ (e i j) (ρ (e k l) v) = if j = k then ρ (e i l) v else 0 := by rw [← Op.mul_apply, ← map_mul, mul]; split <;> simp
  replace comm (i j v) : ρ a (ρ (e i j) v) = ρ (e i j) (ρ a v) ∧ ρ b (ρ (e i j) v) = ρ (e i j) (ρ b v) := by
    simp only [← Op.mul_apply, ← map_mul, (comm i j).1.eq, (comm i j).2.eq, and_self]
  have half {W} (h : ∀ i j, Keeps (ρ (e i j)) W) : rk W = 2 * rk (img (ρ (e 0 0)) W) := by
    have le (i j) : rk (img (ρ (e i i)) W) ≤ rk (img (ρ (e j j)) W) := by
      have : ρ (e i i) = ρ (e i j) * (ρ (e j j) * ρ (e j i)) := Op.ext fun _ => by simp [mul]
      rw [this, img_mul, rk_img (a := ρ (e i j)), img_mul]; exact (excess_le_rk₂ ..).trans (rk_mono (img_mono (h j i)))
    have eq : W ⊓ (ρ (e 0 0)).ker = img (ρ (e 1 1)) W := by
      refine le_antisymm (fun v m => ?_) (le_inf (h 1 1) fun v m => ?_)
      exacts [mem_img.2 ⟨v (), m.1, by simpa [Op.mem_ker.1 m.2] using congrArg (ρ · (v ())) sum⟩, (mem_img.1 m).elim fun _ h => Op.mem_ker.2 (by simp [← h.2, mul])]
    have := rk_img (a := ρ (e 0 0)) (X := W)
    rw [excess_eq_rank_sub_rank_inf₂, eq] at this; linarith [le 0 1, le 1 0]
  have range : (ρ (e 0 0 * a + e 0 1 * b)).range = img (ρ (e 0 0)) ((ρ a).range ⊔ (ρ b).range) := by
    ext v
    simp only [img_sup, ← img_top, ← img_mul]; simp only [img_top, Lin.Sub.mem_sup, Op.mem_range]
    refine ⟨fun ⟨u, h⟩ => ⟨fun _ => ρ (e 0 0) (ρ a u), ⟨u, rfl⟩, fun _ => ρ (e 0 1) (ρ b u), ⟨ρ (e 0 1) u, by simp [comm, mul]⟩, funext fun _ => by simpa using h⟩, ?_⟩
    rintro ⟨_, ⟨x, p⟩, _, ⟨y, q⟩, rfl⟩
    exact ⟨ρ (e 0 0) x + ρ (e 1 0) y, by simp [comm, mul, ← p, ← q]⟩
  have kept (i j) : Keeps (ρ (e i j)) ((ρ a).range ⊔ (ρ b).range) := by
    have {x : Op Ω} (h : ∀ v, x (ρ (e i j) v) = ρ (e i j) (x v)) : Keeps (ρ (e i j)) x.range := by
      rw [Keeps, ← img_top, ← img_mul, ← show x * ρ (e i j) = ρ (e i j) * x from Op.ext h, img_mul]; exact img_mono le_top
    exact (this (comm i j · |>.1)).sup (this (comm i j · |>.2))
  rw [range]; generalize (ρ a).range ⊔ (ρ b).range = W at kept
  have meet : img (ρ (e 0 0)) W ⊓ X = img (ρ (e 0 0)) (W ⊓ X) := by
    refine le_antisymm (fun v m => ?_) (le_inf (img_mono inf_le_left) ((img_mono inf_le_right).trans (keeps _)))
    obtain ⟨u, -, h⟩ := mem_img.1 m.1
    exact mem_img.2 ⟨v (), ⟨kept 0 0 m.1, m.2⟩, by simp [← h, mul]⟩
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, meet, half kept, half fun i j => (kept i j).inf (keeps _), mul_sub]

theorem tail_standard (m) (t : ℝ≥0) : tail (B.box m).ρ t = (B.box m).K t := Tendsto.limUnder_eq <| Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p =>
  (eventually_generates m (show 0 < ε / 3 by linarith)).mono fun u h => by
    obtain ⟨a, b⟩ := Residues.Box.generates_one.1 h
    replace a := a 0 le_rfl
    rw [(B.box m).K_zero (by positivity), img_top, zero_add] at a; rw [Metric.mem_closedBall, dist_eq_excess_add_excess]
    have : rk ((B.box m).K t) ≤ rk ((B.box m).ρ u).range + ε / 3 := by
      obtain l | l := le_total (t : ℝ) (m + 1)
      · exact ((B.box m).rk_K ⟨t.2, l⟩).trans_le (sub_le_iff_le_add.1 b)
      grw [(B.box m).anti l, (B.box m).rk_K ⟨by positivity, le_rfl⟩, div_self (by positivity)]; linarith [rk_nonneg ((B.box m).ρ u).range]
    linarith [excess_swap₂ ((B.box m).K t) ((B.box m).ρ u).range]

theorem exists_isBox {X} (x : (B.standard m).IsSub X) (φ : C(Z, ℝ)) (pos : 0 < integral B.μ φ) (top : exc ⊤ X = integral B.μ φ)
    (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → letI w σ := min (φ σ) (t / (m + 1)) - min (φ σ) (s / (m + 1)); exc ((B.box m).K s) ((B.box m).K t ⊔ X) = integral B.μ w ∧
      ∀ a, integral B.μ (fun σ => w σ * ‖B.res σ a‖) ≤ exc (img ((B.box m).ρ a) ((B.box m).K s ⊔ X)) ((B.box m).K t ⊔ X)) :
    ∃ N : B.Rep Ω, N.IsBox m φ ∧ ∀ a, exc ((B.box m).ρ a).range X = integral B.μ φ * ‖N.ρ a‖ := by
  obtain ⟨N, rank⟩ := x.exists_rep ⟨Class.top _, fun _ => le_top⟩ le_top (top ▸ pos)
  replace rank (a) : exc ((B.box m).ρ a).range X = integral B.μ φ * ‖N.ρ a‖ := by rw [← top, ← rank, img_top]; rfl
  have below : B.Below (integral B.μ φ)⁻¹ m (‖N.ρ ·‖) := fun a => by
    rw [le_inv_mul_iff₀ pos, le_inv_mul_iff₀ pos, mul_sub, ← rank, mul_one, ← top]
    exact ⟨excess_le_rk₂ .., by simpa [exc] using! sub_le_sub_left (rk_mono (le_sup_left (a := ((B.box m).ρ a).range) (b := X))) 1⟩
  have pair (a b) : integral B.μ φ * exc (N.ρ a).range (N.ρ b).range = exc ((B.box m).ρ a).range (((B.box m).ρ b).range ⊔ X) := by
    obtain ⟨z, h⟩ := B.exists_pair a b
    have u := h (B.box m).ρ x.2; have v := h N.ρ (X := ⊥) fun _ => (rk_eq_zero.1 (by simp [rk_img, exc])).le
    have r (a) : exc _ X = _ * rk (N.ρ a).range := rank a
    rw [r, exc] at u; rw [excess_bot₂, excess_bot₂] at v; simp only [exc, ← sup_assoc] at r ⊢
    linear_combination integral B.μ φ * v - u + r b
  have layer (s t : ℝ≥0) (a) : integral B.μ φ * rankAt N.ρ s t a = exc (img ((B.box m).ρ a) ((B.box m).K s)) ((B.box m).K (s + t) ⊔ X) := by
    have u := ((by fun_prop : Continuous fun p : Ω.Sub Unit × _ => integral B.μ φ * exc p.1 p.2).tendsto _).comp ((below.tendsto_img (N.ρ a) s).prodMap (below.tendsto (s + t)) |>.mono_right nhds_prod_eq.ge)
    have v := ((by fun_prop : Continuous fun p : Ω.Sub Unit × _ => exc p.1 (p.2 ⊔ X)).tendsto _).comp
      (((B.below_box m).tendsto_img ((B.box m).ρ a) s).prodMap ((B.below_box m).tendsto (s + t)) |>.mono_right nhds_prod_eq.ge)
    rw [tail_standard, tail_standard] at v
    exact tendsto_nhds_unique u (v.congr fun p => by simpa only [map_mul, ← img_top, img_mul] using! (pair (a * p.1) p.2).symm)
  refine ⟨N, ⟨fun _ => below, fun s t F => ?_⟩, rank⟩
  obtain ⟨total, le⟩ := h s (s + t) s.2 (le_add_of_nonneg_right t.2)
  let w : C(Z, ℝ) := ⟨fun σ => (min (φ σ) ((s + t) / (m + 1)) - min (φ σ) (s / (m + 1))) / integral B.μ φ, by fun_prop⟩
  have int (f : Z → ℝ) : integral B.μ φ * integral (B.μ.withDensity (.ofReal <| w ·)) f = integral B.μ fun σ => (min (φ σ) ((s + t) / (m + 1)) - min (φ σ) (s / (m + 1))) * f σ := by
    rw [integral_withDensity_eq_integral_toReal_smul w.continuous.measurable.ennreal_ofReal (by simp), ← integral_const_mul]
    congr with σ
    rw [ENNReal.toReal_ofReal (show 0 ≤ w σ from div_nonneg (sub_nonneg.2 (by gcongr; simp)) pos.le), smul_eq_mul, ← mul_assoc]
    exact congrArg (· * _) (mul_div_cancel₀ _ pos.ne')
  rw [← int, (below.isPart_iff (ℓ := B.μ.withDensity (.ofReal <| w ·)) (below.isSub_tail (s + t)) (below.isSub_tail s) (below.anti le_self_add)).1]
  refine ⟨isFiniteMeasure_withDensity_ofReal (Residues.integrable w.continuous).2, mul_left_cancel₀ pos.ne' (.trans ?_ (layer s t 1).symm), fun a =>
    le_of_mul_le_mul_left ((((int _).trans_le (le a)).trans ?_).trans_eq (layer s t a).symm) pos⟩
  · simpa [total] using int fun _ => 1
  grw [img_sup, excess_sup_le₂, excess_eq_zero₂.2 (le_sup_of_le_right (show img ((B.box m).ρ a) X ≤ X from x.2 a)), add_zero]
end Banded

open Rules in
theorem ContainsCurveConstants.exists_isBox {L L' : Lin} [World L] [Grand.Arith L] [World L'] [Sheaves L'] [Places L'] [IsTopologicalGroup G] {R : Integers.Realisation (absolute L) L'} {σ}
    (H : ContainsCurveConstants R k σ) (z : Zone (Weil L) G) (m : ℕ) (φ : C(z.Space, ℝ)) {χ} (p : IsProfile χ) (pos : 0 < mass χ) (le : χ ≤ (m + 1 : ℝ) • z.ψ)
    (eq : ∀ u : z.Space, χ u.1 = (m + 1) * z.ψ u.1 * φ u) : letI b : z.OddSiteBox R.curve m := Classical.ofNonempty
    ∃ N : (H.banded z).Rep Ω, N.IsBox m φ ∧ ∀ a, b.k * exc (Bound.Base.value (b.val H.doubled) a.1).range (H.doubled.leg false (b.ideal χ)) = mass χ * ‖N.ρ a‖ := by
  set b : z.OddSiteBox R.curve m := Classical.ofNonempty
  rw [← b.eq] at le
  have mean {ξ : Weil L → ℝ} {w : z.Space → ℝ} (l : ∀ u, z.ψ u = 0 → ξ u = 0) (e : ∀ u, ξ u.1 = b.ψ u.1 * w u) : ∫ u, ξ u = b.k * integral z.μ w := by
    obtain ⟨f, rfl⟩ : ∃ f : Weil L → ℝ, (f ·.1) = w := ⟨_, Function.extend_comp z.embedding.injective w 0⟩
    rw [z.integral_μ, ← integral_const_mul]; congr with u
    obtain h | h := eq_or_ne (z.ψ u) 0
    exacts [by simp [h, l], by simpa [b.eq, b.width, mul_assoc] using e ⟨u, subset_tsupport _ h⟩]
  have zero {ξ} (q : IsProfile ξ) (l : ξ ≤ b.ψ) (u) (h : z.ψ u = 0) : ξ u = 0 := (q.1 u).antisymm' (by simpa [b.eq, h] using l u)
  replace eq (u : z.Space) : χ u.1 = b.ψ u.1 * φ u := by rw [eq, b.eq]; rfl
  have total : mass χ = b.k * integral (H.banded z).μ φ := mean (zero p le) eq
  have size {ξ} (q : IsProfile ξ) (l : ξ ≤ b.ψ) := (congrArg _ ((perm b.g).rk_eq _)).trans (b.rk_ideal H.doubled q l)
  obtain ⟨N, box, rank⟩ := (H.banded z).exists_isBox (m := m) (X := perm b.g (H.doubled.leg false (b.ideal χ)))
    ⟨On.mono (on_image_perm.2 ((H.leg false).on (b.on_ideal _))) b.odd, fun a => (b.keeps H.doubled (H.doubled.integral le_rfl b a) p le).smul _⟩ φ
    (pos_of_mul_pos_right (pos.trans_eq total) b.pos.le) (mul_left_cancel₀ b.pos.ne' (by rw [← total, excess_of_ge₂ le_top, mul_sub, size p le]; simp)) fun s t s0 l => by
    have q (t) := (Doubled.level_spec b t).1.inf p; have low (t) : Doubled.level b t ⊓ χ ≤ b.ψ := inf_le_right.trans le
    have sum (t) : ((H.banded z).box m).K t ⊔ perm b.g (H.doubled.leg false (b.ideal χ)) = perm b.g (H.doubled.leg false (b.ideal (Doubled.level b t ⊓ χ))) := by
      have x := Doubled.level_spec b t
      rw [show b.ideal (_ ⊓ χ) = b.ideal (Doubled.level b t) ⊔ b.ideal χ from (funs R.curve).incl.eq_iff.1 (by
        simpa only [Hom.map_sup, b.incl_ideal] using! b.factor.K_inf x.1 p ((mass_mono (x.1.sup p) b.profile (sup_le x.2 le)).trans_eq b.mass_eq)), Hom.map_sup, Hom.map_sup]; rfl
    have cut {t} (t0 : 0 ≤ t) (u : z.Space) : (Doubled.level b t ⊓ χ) u.1 = b.ψ u.1 * min (φ u) (t / (m + 1)) := by
      rw [mul_min_of_nonneg _ _ (b.profile.1 _), ← eq]
      simp only [Pi.inf_apply, Doubled.level, Pi.smul_apply, Set.coe_projIcc, smul_eq_mul]
      rw [max_eq_right (by positivity), min_mul_of_nonneg _ _ (b.profile.1 _)]; have := le u.1; grind
    have int (f : Weil L → ℝ) := mean (ξ := fun u => (Doubled.level b t ⊓ χ - Doubled.level b s ⊓ χ) u * f u)
      (w := fun u => (min (φ u) (t / (m + 1)) - min (φ u) (s / (m + 1))) * f u.1) (fun u h => by rw [Pi.sub_apply, zero (q t) (low t) u h, zero (q s) (low s) u h]; simp)
      fun u => by rw [Pi.sub_apply, cut s0, cut (s0.trans l)]; ring
    refine ⟨mul_left_cancel₀ b.pos.ne' ?_, fun a => le_of_mul_le_mul_left ?_ b.pos⟩
    · have := int fun _ => 1
      simp only [mul_one] at this
      rw [exc, ← sup_assoc, sup_of_le_left (((H.banded z).box m).anti l), sum, sum, mul_sub, size (q s) (low s), size (q t) (low t),
        sub_sub_sub_cancel_left, ← mass_sub (q t) (q s)]; exact this
    have mem := H.doubled.integral le_rfl b a
    have := b.le_layer H.doubled a.1.graph .snd (q s) (q t) (inf_le_inf_right _ (smul_le_smul_of_nonneg_right (Set.monotone_projIcc _ (by gcongr)) b.profile.1)) (low t)
    rw [Bound.Base.has_value (b.integral _ mem)] at this; rw [sum, sum]
    refine (((int (fun u => ‖Bound.Base.value (H.doubled.val u) a.1‖)).symm.trans (congrArg _ (funext fun u => ?_))).trans_le this).trans (mul_le_mul_of_nonneg_left ?_ b.pos.le)
    · obtain h | h := eq_or_ne (z.ψ u) 0
      · rw [Pi.sub_apply, zero (q t) (low t) u h, zero (q s) (low s) u h]; simp
      rw [Bound.Base.has_value (Doubled.mem_ring (le := le_rfl) |>.1 a.2 u (subset_tsupport _ h))]; rfl
    refine (excess_mono₃ (Lin.Sub.map_le_iff.2 fun w m => ?_) (pow_unit ..).ge).trans_eq (((perm b.g).excess_hom_eq ..).symm.trans (congrArg (exc · _) (img_smul b.g).symm))
    exact mem_img.2 ⟨_, Lin.Sub.mem_pow.1 m.2 (.inl ()), by simpa using! mem_graph_iff.1 m.1⟩
  exact ⟨N, box, fun a => by rw [total, mul_assoc, ← rank, ← (perm b.g).excess_hom_eq, ← Op.range_smul]; rfl⟩

end FormsAsCovers.Summit.Prime
