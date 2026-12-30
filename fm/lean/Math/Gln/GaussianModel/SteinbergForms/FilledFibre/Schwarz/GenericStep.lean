import Gln.GaussianModel.SteinbergForms.FilledFibre.Schwarz.GenericNeighbourhood
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.Basic

noncomputable section
namespace SteinbergForms.Filling
open SteinbergRankThree.Datum (ℓ)
open Filter Set SteinbergForms.Leaf SteinbergForms.Leaf.Potential SteinbergForms.Filling.Schwarz
open SteinbergForms.Leaf.Grids (growth growth_le growth_eq Primitive)
open scoped NNReal Topology MatrixGroups
variable [SteinbergRankThree.Datum] {m : ℕ}

structure Suits (A₀ : Leaf.Annulus) (V₀ : Finset Rim) (μ : ℝ) (A : Leaf.Annulus) (V : Finset Rim) (β : Rim →₀ ℝ) : Prop where
  cases : A = A₀ ∧ V = V₀ ∨ A.set 0 ⊆ A₀.set 0 ∧ A.holes = ∅ ∧ V.card = 1
  apart : (V : Set Rim).Pairwise Rim.Apart
  holds : ∀ c ∈ V, A.Holds μ c ∧ 0 ≤ β c
  flat : ∀ c ∈ β.support, c ∈ V ∨ A.Misses c ∨ ∀ y ∈ A.set 0, ‖y - c.centre‖₊ ≤ pw c.depth

variable {A₀ A : Leaf.Annulus} {V₀ V : Finset Rim} {μ : ℝ} {β : Rim →₀ ℝ} {c c' : Rim}

theorem Suits.subset (h : Suits A₀ V₀ μ A V β) : A.set 0 ⊆ A₀.set 0 := h.cases.elim (·.1 ▸ .rfl) (·.1)

namespace Schwarz
variable (v : Leaf.Vertex m) {K P T : Set (Pt (m + 1))} {𝒜 : Set (Set (Pt (m + 1)))} {W : Finset (Fin 2 × (Fin (m + 1) → ℚ_[ℓ]))} {D : Divisor (m + 1)}

theorem exists_piece (h : T ∈ v.generic) : ∃ F, Primitive F ∧ v.piece F 0 ⊆ T := (Grids.exists_poly h).imp fun F => .imp_right fun h z i =>
  have l (j) : ‖v.coord j z‖₊ ≤ 1 := by simpa using (i.2.1 j).2
  h z i.1 _ l (by simp) ((Grids.aeval_near (t := (v.coord · z)) l (by simp) F).1.antisymm (by simpa using i.2.2))

theorem eventually_side (h : c.Apart c') : ∀ᶠ μ in 𝓝 0, (∀ y : Roots ℂ_[ℓ], pw μ * c.size c'.centre ≤ ‖y - c'.centre‖₊ → pw c'.depth ≤ ‖y - c'.centre‖₊) ∨
    ∀ y : Roots ℂ_[ℓ], ‖y - c.centre‖₊ ≤ pw (-μ) * pw c.depth → ‖y - c'.centre‖₊ ≤ pw c'.depth := by
  obtain l | l := lt_or_ge (pw c'.depth) (c.size c'.centre)
  · exact (((Grids.tendsto_negPower_mul 1).mul_const (c.size c'.centre)).eventually_const_le (by simpa using l)).mono fun μ k => .inl fun _ => le_trans (by simpa using k)
  rw [Rim.size, max_le_iff, ← nnnorm_neg, neg_sub] at l
  have o := l.2.lt_of_ne fun e => (h (mod_cast (negPower_le_negPower.1 e.ge).antisymm (negPower_le_negPower.1 e.le))).not_ge (e ▸ l.1)
  exact (((Grids.tendsto_negPower_mul (-1)).mul_const (pw c.depth)).eventually_le_const (by rwa [one_mul])).mono fun μ k => .inr fun y j => by
    simpa using nn_add_le (j.trans (by simpa using k)) l.1

def rise (c : Rim) (e : Option (Fin 2) → ℝ) (z : Pt (m + 1)) : ℝ := ∑ k, e k * lg (growth v (c.side k) z)

theorem rise_eq {F z} (i : z ∈ (v.over c).piece F 0) (e) : rise v c e z = 0 := by simp [rise, growth_eq i]

variable {v} in
theorem Readable.bound {r} (h : Readable v P) (p : 0 < r) (zone : P ⊆ A.zone 0 W r) (piece : P ⊆ (v.over c).piece 1 μ) (poles : HasPoles W D)
    (side : ∀ c' ∈ β.support, c' ≠ c → (∀ z ∈ P, pw c'.depth ≤ ‖z.base - c'.centre‖₊) ∨ ∀ z ∈ P, ‖z.base - c'.centre‖₊ ≤ pw c'.depth) :
    (fun z => lg (v.bound D β z) - rise v c (Sum.elim (Divisor.deg D) β ∘ c.side) z) ∈ logs P := by
  classical
  have a (l) (i : l ∈ D.support) : (fun z => lg (z.wall l.side l.form / ‖v.form l.side 0 z‖₊)) ∈ logs P := by
    obtain ⟨R, k⟩ := (form_bdd h.1 l.side (v.row l.side 0)).exists
    exact mem_logs ⟨_, h.2 l.side (algebraMap ℚ_[ℓ] _ ∘ l.form), fun z i => by simp [z.wall_eq (piece i).1]⟩ ⟨_, div_pos p (negPower_pos (-R)), fun z j =>
      div_le_div₀ zero_le ((zone j).2 _ (poles.mem l i)) (nnnorm_pos.2 (Grids.form_ne (piece j) _)) ((Grids.nnnorm_row (piece j).1 ..).ge.trans (k z j))⟩
  have b (c') (i : c' ∈ β.support.erase c) : (fun z => lg (c'.size z.base)) ∈ logs P := by
    obtain k | k := side c' (Finset.mem_of_mem_erase i) (Finset.ne_of_mem_erase i)
    · exact logs_congr (mem_logs (h.dist _) ⟨_, negPower_pos _, k⟩) fun z i => congrArg _ (max_eq_left (k z i))
    · exact logs_congr (const_mem_logs _) fun z i => congrArg _ (max_eq_right (k z i))
  refine logs_congr (sub_mem (add_mem (sum_mem fun c i => Submodule.smul_mem _ (β c) (b c i)) (const_mem_logs (β c * lg (pw c.depth))))
    (sum_mem fun l i => Submodule.smul_mem _ (D l) (a l i))) fun z j => ?_
  have w (l i) := p.trans_le ((zone j).2 _ (poles.mem l i))
  have f (k) : ‖v.form k 0 z‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 (Grids.form_ne (piece j) k)
  have e : ∑ l ∈ D.support, D l * v.green (l.side, l.form) z + ∑ l ∈ D.support, D l * lg (z.wall l.side l.form / ‖v.form l.side 0 z‖₊) =
      ∑ k, Divisor.deg D k * lg (growth v (.inl k) z) := by
    rw [← Grids.sum_deg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l i => ?_
    have o := (Grids.metric_pos v (piece j).1 l.side).ne'
    rw [Vertex.green, growth, log_div₂ o (w l i).ne', log_div₂ o (f _), log_div₂ (w l i).ne' (f _)]; ring
  have k := Finsupp.add_sum_erase' β c (fun c e => e * lg (c.size z.base)) (by simp)
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_congr (Finsupp.support_erase ..) fun x i => by rw [Finsupp.erase_ne (Finset.ne_of_mem_erase i)]] at k
  rw [Grids.bound_eq v (piece j).1 w, log_negPower, neg_neg, rise, Fintype.sum_option]
  simp only [Grids.level, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rim.side, Option.elim, Sum.elim_inl, Sum.elim_inr]
  rw [growth, log_div₂ (c.size_pos _).ne' (negPower_pos _).ne']; linarith

theorem exists_gain (b : Leaf.Bounded K) (a : ∀ k, Above K (‖v.form k 0 ·‖₊)) (fine : 𝒜 ∈ fine K) (A₀ V₀) (pμ : 0 < μ) : ∃ C ≥ 0, ∀ W, ∀ r > 0, ∃ r' > 0,
    ∀ A V β, Suits A₀ V₀ μ A V β → ∀ c ∈ V, ∃ F, Primitive F ∧ ∀ X : Grid v V, X.classes c ⊆ (v.over c).piece F 0 →
      ∀ (ν e : Option (Fin 2) → ℝ) (d : Side → ℝ), ∀ l > 0, ∀ t > 0, ∀ γ ≥ 0, (∀ k, 0 < ν k) → (∀ k, 0 < d k) →
        (∀ k, e k + (C + 8 / ν k) * γ < l * d (c.side k)) → ∀ x ∈ K ∩ (v.over c).piece F 0, (∀ w ∈ W, r ≤ x.wall w.1 w.2) →
          ∃ P ∈ 𝒜, x ∈ P ∧ Affinoid P ∧ P ⊆ A.zone 0 W r' ∧ (∀ z ∈ P, ∀ k, lg (growth v (c.side k) z) ∈ Icc 0 (ν k)) ∧
            (∀ D, HasPoles W D → (fun z => lg (v.bound D β z) - rise v c (Sum.elim (Divisor.deg D) β ∘ c.side) z) ∈ logs P) ∧ ∀ f E M, Peaks P f E →
              (∀ z ∈ P, f z ≤ M + rise v c e z ∧ (z ∈ (v.over c).piece F 0 ∩ X.tubes d t → f z ≤ M - 4 * γ - l * t)) → f x ≤ M - γ + E := by
  classical
  have T : Tendsto (Rat.cast : ℚ → ℝ) (𝓝[>] 0) (𝓝 0) := (Rat.continuous_coe_real.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨q, ⟨δ, pδ, H⟩, (pq : 0 < q), le, side⟩ := ((exists_fence v b a (fine_forall fine) (A₀.holes.card + V₀.card + 2)).and (.and self_mem_nhdsWithin
    (T.eventually ((eventually_le_nhds pμ).and (V₀.eventually_all.2 fun c _ => V₀.eventually_all.2 fun c' _ =>
      eventually_imp_distrib_left.2 (eventually_side (c := c) (c' := c'))))))).exists
  replace pq : (0 : ℝ) < q := mod_cast pq
  refine ⟨δ⁻¹, by positivity, fun W r pr => (H W r pr).imp fun r' ⟨pr', H⟩ => ⟨pr', fun A V β S c mc => ?_⟩⟩
  obtain ⟨T, gen, H⟩ := H c (insert A.centre (A.holes.image Prod.fst ∪ V.image Rim.centre)) (by
    grw [Finset.card_insert_le, Finset.card_union_le, Finset.card_image_le, Finset.card_image_le]
    obtain ⟨rfl, rfl⟩ | ⟨-, x, y⟩ := S.cases; exacts [by omega, by simp [x, y]])
  obtain ⟨F, prim, sub⟩ := exists_piece _ gen
  refine ⟨F, prim, fun X cls ν e d l pl t pt γ pγ pν pd lt x ⟨xK, xF⟩ wx => ?_⟩
  obtain ⟨Φ, U, cover, zero, low, out, ch⟩ := X.exists_barrier (F := 1) (μ := q) (ι := Empty) (a := 0) (b := 0) mc pd pl pt lt rfl nofun
  have one := Grids.piece_dvd (v.over c) (one_dvd F)
  obtain ⟨i, xU⟩ := cover x ⟨⟨xF.1, fun j => Icc_subset_Icc (negPower_anti pq.le) (negPower_anti (by linarith)) (xF.2.1 j), by simpa using pq.le⟩, nofun⟩
  obtain ⟨sU, ⟨Ψ, span, eq⟩, ch⟩ := ch i
  obtain ⟨Q, mem, xQ, sQ, read, h, lh, hT, bd, cusp⟩ := H x (sub xF) xK wx _ _ ch xU
  have piece {z} (i : z ∈ Q) := (sU (sQ i)).1
  have up {z} (i : z ∈ Q) := ((piece i).2.1 none).2
  have zone : Q ⊆ A.zone 0 W r' := fun z i => ⟨⟨by grw [dist_le_size (piece i) pq.le (up i), (S.holds c mc).1.1, ← pw_add, negPower_le_negPower]; linarith, fun y j => by
    grw [← (bd z i).2.2 y.1 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ j))), ← (S.holds c mc).1.2 y j, ← pw_add, negPower_le_negPower]
    linarith⟩, (bd z i).2.1⟩
  choose s lo hi using fun k => exists_rat_btwn (half_lt_self (pν k))
  have ps (k) := (half_pos (pν k)).trans (lo k)
  replace cusp := cusp.cut (fun j => (Modulus.pw 0).div (Readable.coord (v := v.over c) read j) ⟨_, negPower_pos q, fun z i => ((piece i).2.1 j).1⟩)
    fun j => s (j.map Prod.fst)
  refine ⟨_, mem _ (sep_subset ..), ⟨xQ, fun j => ?_⟩, cusp.affinoid, (sep_subset ..).trans zone, fun z ⟨i, o⟩ k => ⟨lg_growth_side_nonneg (piece i) k, ?_⟩,
    fun D poles => logs_anti (sep_subset ..) (read.bound pr' zone @piece poles fun c' i n => ?_), fun f E M peaks top => ?_⟩
  · simpa [show ‖(v.over c).coord j x‖₊ = 1 by simpa using xF.2.1 j] using (ps _).le
  · grw [← hi, log_le_iff_le_powNeg (one_pos.trans_le (Grids.one_le_growth (piece i) k)).ne', growth_le (piece i), ← negPower_zero, negPower_le_negPower]
    exact ⟨by linarith [ps k], fun j e => by rw [negPower_neg, le_inv_comm₀ (coord_pos (piece i) j) (negPower_pos _)]; simpa [e] using o j⟩
  · obtain k | k | k := S.flat c' i; rotate_left
    · exact .inl fun z i => k _ (zone i).1
    · exact .inr fun z i => k _ (zone i).1
    obtain rfl := (S.cases.resolve_right fun h => n (Finset.card_le_one.1 h.2.2.le _ k _ mc)).2
    exact (side c mc c' k (S.apart mc k n.symm)).imp (fun h z i => h _ ((bd z i).2.2 _ (by simp [Finset.mem_image_of_mem _ k, -Finset.mem_image])))
      fun h z i => h _ ((Grids.centre_eq (v.over c) z).trans_le (mul_le_mul_left (up i) _))
  have lΦ : Φ ∈ logs Q := logs_congr (Submodule.span_le.2 (forall_mem_image.2 fun g k => mem_logs (Readable.monomial (v := v.over c) read k.1) (k.2.subset sQ)) span)
    fun z i => eq z (sQ i)
  obtain ⟨η, pη, rfl⟩ : ∃ η ≥ 0, γ = η * δ := ⟨γ / δ, by positivity, by field_simp⟩
  obtain ⟨z, zP, k, peak⟩ := cusp.peak (x := x) peaks (logs_anti (sep_subset ..) (sub_mem lΦ (Submodule.smul_mem _ η lh)))
    ⟨xQ, fun j => by simpa [show ‖(v.over c).coord j x‖₊ = 1 by simpa using xF.2.1 j] using (ps _).le⟩
  have i := zP.1
  replace peak : f x - E ≤ f z - Φ z + η * h z := by dsimp at peak; linarith [zero x (one xF), mul_nonneg pη (hT x xQ (sub xF))]
  have le := mul_le_mul_of_nonneg_left (bd z i).1 pη
  replace k : z ∈ X.classes c ∩ X.tubes d t ∨ h z ≤ spread v c z - δ ∨ ∃ k, ν k / 2 ≤ lg (growth v (c.side k) z) := by
    obtain (⟨k | k | ⟨⟨⟩, -⟩, ν, x, y⟩ | k) | ⟨j, k⟩ := k
    exacts [.inl k, (k ν x y).elim, .inr (.inl k), .inr (.inr ⟨_, (lo (j.map Prod.fst)).le.trans (le_of_eq_of_le (by simpa using congr(lg $k.symm))
      (log_le_log₂ (coord_pos (piece i) j) (((growth_le (piece i)).1 le_rfl).2 j rfl)))⟩)]
  by_cases n : z ∈ X.classes c
  · simp only [spread, growth_eq (cls n), log_one₂, Finset.sum_const_zero] at k le
    obtain k | k | ⟨j, k⟩ := k; exacts [by linarith [(top z zP).2 ⟨cls n, k.2⟩, low z], by linarith [hT z i (sub (cls n))], by linarith [pν j]]
  replace out : rise v c e z + η * spread v c z + 4 * (η * δ * ∑ k, lg (growth v (c.side k) z) / (ν k / 2)) ≤ Φ z :=
    le_of_eq_of_le (by simp only [rise, spread, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by field_simp; ring)
      ((out z (sU (sQ i))).resolve_left n)
  have pos (k) (_ : k ∈ Finset.univ) := div_nonneg (lg_growth_side_nonneg (piece i) k) (half_pos (pν k)).le
  obtain k | ⟨j, k⟩ := k.resolve_left (n ·.1)
  · linarith [(top z zP).1, mul_le_mul_of_nonneg_left k pη, mul_nonneg pγ (Finset.sum_nonneg pos)]
  · linarith [(top z zP).1, mul_le_mul_of_nonneg_left (((one_le_div (half_pos (pν j))).2 k).trans (Finset.single_le_sum pos (Finset.mem_univ j))) pγ]

theorem exists_cocompact (A : Leaf.Annulus) : ∃ K, Leaf.Bounded K ∧ (∀ k, Above K (‖v.form k 0 ·‖₊)) ∧
    ∀ c, ∀ᶠ z in (v.over c).generic, z.base ∈ A.set 0 → ∃ γ : SL(m + 1, ℚ_[ℓ]), γ • z ∈ K := by
  have s := Grids.zone_steady (m := m) A ∅ 0
  obtain ⟨r, one, a, pa, h⟩ := s.1
  obtain ⟨e, pe, low⟩ := Roots.exists_le_norm ℂ_[ℓ] (C := ⟨a, pa.le⟩) pa
  obtain ⟨R, o, H⟩ := Vertex.exists_bounded v.basis ‖fun k i => (v.height k i : ℝ)‖ (c := ⟨e, pe.le⟩) (d := r.toNNReal) pe (by simpa)
  refine ⟨{z ∈ A.zone 0 ∅ 0 | ‖z.entry‖ ≤ R ∧ ∀ k, ‖v.form k 0 z‖₊ = v.metric k z}, ⟨R, o, a, pa, fun z i => ⟨i.2.1, (h z i.1).2⟩⟩,
    fun k => ((Grids.above_metric v s k).subset (sep_subset ..)).mono fun z i => (i.2.2 k).ge, fun c => ?_⟩
  filter_upwards [eventually_imp_distrib_left.2 (H (v.over c) rfl fun k i => (norm_le_pi_norm (fun i => (v.height k i : ℝ)) i).trans
    (norm_le_pi_norm (fun k i => (v.height k i : ℝ)) k)), (v.over c).generic_base, eventually_all.2 fun k => (v.over c).generic_form k 0] with z H b f i
  have j : z ∈ A.zone 0 ∅ 0 := ⟨i, by simp⟩
  exact (H (b ▸ ⟨low _ (le_trans (h z j).2 (Roots.nnnorm_log_le _)), NNReal.le_toNNReal_of_coe_le (h z j).1⟩)).imp fun γ l =>
    ⟨s.2 γ z j, l, fun k => by rw [Grids.metric_smul v (s.log_ne j), Vertex.form_sl_smul]; exact f k⟩

end Schwarz
end SteinbergForms.Filling
