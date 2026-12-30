import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.HallLemma
import Gln.GaussianModel.AllRanks.Families.FilteredAlgebra
import Gln.GaussianModel.Ramanujan.Field.Spaces.Rank

noncomputable section

namespace FormsAsCovers.Sheaf.Ring

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Filter Topology
open Grand.Toric (seg points)
open Submodule (span)
open scoped ENNReal Pointwise

variable {K E ι : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} (X : Variety K E d) {D W H : Val E → ℝ} {t r ε : ℝ}

@[simp] theorem vol_nonneg (D) : 0 ≤ X.vol D := ENNReal.toReal_nonneg

theorem Rk_le_vol {Z} (l : Z ≤ X.Γ D) (Y) : Rk Z Y ≤ .ofReal (X.vol D) := (Rk.mono l bot_le).trans (X.Rk_Γ D).le

theorem Rk_ne_top {Z} (l : Z ≤ X.Γ D) (Y) : Rk Z Y ≠ ∞ := ne_top_of_le_ne_top (by simp) (Rk_le_vol X l Y)

@[gcongr] theorem vol_mono (l : D ≤ W) : X.vol D ≤ X.vol W := ENNReal.toReal_mono (Rk_ne_top X le_rfl _) (Rk.mono_left (X.Γ_mono l))

theorem vol_smul (p : IsPolytope D) {q : ℚ} (h : 0 ≤ q) : X.vol ((q : ℝ) • D) = q ^ d * X.vol D := by
  rw [X.vol_eq (p.ratCast_smul h), X.vol_eq p, Chow.of_ratCast_smul p.toric, smul_pow, map_smul, smul_eq_mul, mul_div_assoc]

theorem vol_nat_smul (p : IsPolytope D) (n : ℕ) : X.vol ((n : ℝ) • D) = n ^ d * X.vol D := by simpa using vol_smul X p (q := n) (by simp)

theorem vol_add_smul_le (p : IsPolytope D) (w : IsPolytope W) {q : ℚ} (h : 0 ≤ q) (l : q ≤ 1) :
    X.vol (D + (q : ℝ) • W) ≤ X.vol D + q * (X.vol (D + W) - X.vol D) := by
  rw [X.vol_eq (p.add (w.ratCast_smul h)), X.vol_eq p, X.vol_eq (p.add w), Chow.of_add p.toric (w.ratCast_smul h).toric, Chow.of_add p.toric w.toric,
    Chow.of_ratCast_smul w.toric, ← sub_div, ← mul_div_assoc, ← add_div]
  gcongr
  have e (t : ℝ) : X.numbers.num ((Chow.of D + t • Chow.of W) ^ d) = X.numbers.num (Chow.of D ^ d) +
      ∑ j ∈ .range d, t ^ (j + 1) * (d.choose (j + 1) * X.numbers.num (Chow.of W ^ (j + 1) * Chow.of D ^ (d - (j + 1)))) := by
    rw [add_comm, add_pow, Finset.sum_range_succ', map_add, map_sum, add_comm]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun j _ => by rw [← nsmul_eq_mul', map_nsmul, smul_pow, smul_mul_assoc, map_smul]; simp only [smul_eq_mul, nsmul_eq_mul]; ring
  have one := e 1
  simp only [one_smul, one_pow, one_mul] at one
  rw [e, one, add_sub_cancel_left, Finset.mul_sum]
  gcongr with j
  · exact mul_nonneg (by simp) (by simpa using X.numbers.prod_nonneg (s := .univ) (F := Sum.elim (fun _ : Fin (j + 1) => W) fun _ : Fin (d - (j + 1)) => D) (by simp) (by simp [p, w]))
  · exact pow_le_of_le_one (mod_cast h) (mod_cast l) (by simp)

theorem vol_add_le (p : IsPolytope D) (w : IsPolytope H) {n : ℕ} (b : D ≤ (n : ℝ) • H) {q : ℚ} (h : 0 ≤ q) (l : q ≤ 1) :
    X.vol (D + (q : ℝ) • H) ≤ X.vol D + q * ((n + 1) ^ d * X.vol H) := by
  have := (vol_mono X (D := D + H) (W := ((n + 1 : ℕ) : ℝ) • H) (by simpa [add_smul] using b)).trans (vol_nat_smul X w _).le
  grw [vol_add_smul_le X p w h l, sub_le_self _ (vol_nonneg X D), this]; simp

theorem injective_act {s : X.Lim} (u : IsUnit s) : Injective (X.act s) := fun _ _ => u.smul_left_cancel.1

theorem map_act_le {s} (m : s ∈ X.𝒜 D) (W) : (X.Γ W).map (X.act s) ≤ X.Γ (D + W) := Submodule.map_le_iff_le_comap.2 (m W)

theorem map_act_mul (s t : X.Lim) (Z : Submodule _ X.Amb) : Z.map (X.act (s * t)) = (Z.map (X.act t)).map (X.act s) := by
  rw [← Submodule.map_comp]; congr 1; exact LinearMap.ext (mul_smul s t)

theorem Rk_const (c : UltraPower K late) (D) : Rk ((X.Γ D).map (X.act (emb _ X.Lim c))) ⊥ = .ofReal (X.vol D * ‖c‖) := by
  let N (c : UltraPower K late) := (X.Γ D).map (X.act (emb _ X.Lim c))
  have le c : N c ≤ X.Γ D := by simpa using map_act_le X (X.const_mem c) D
  have fin c := Rk_ne_top X (le c) ⊥
  have mul x y : N (x * y) = (N y).map (X.act (emb _ X.Lim x)) := by simp only [N, map_mul, map_act_mul]
  refine (ENNReal.ofReal_toReal (fin c)).symm.trans (congrArg _ ((RamanujanBound.rank_unique (r := fun c => (Rk (N c) ⊥).toReal)
    (fun x y => ENNReal.toReal_mono (fin x) (mul x y ▸ Rk.mono_left (Submodule.map_mono (le y))))
    (fun x y => ENNReal.toReal_mono (fin y) (mul x y ▸ gauge_map_le ..)) (fun {e f} a b c z => ?_) c).trans ?_))
  · have sup : N (e + f) = N e ⊔ N f := le_antisymm (by rintro _ ⟨ξ, m, rfl⟩; exact Submodule.mem_sup.2 ⟨_, ⟨ξ, m, rfl⟩, _, ⟨ξ, m, rfl⟩, by simp [add_smul]⟩)
      (sup_le (by simpa [add_mul, a, z] using (mul (e + f) e).le.trans (Submodule.map_mono (le e)) (c := N (e + f)))
        (by simpa [add_mul, b, c] using (mul (e + f) f).le.trans (Submodule.map_mono (le f)) (c := N (e + f))))
    have inf : N e ⊓ N f = ⊥ := eq_bot_iff.2 <| by
      rintro _ ⟨⟨ξ, -, rfl⟩, ζ, -, h⟩
      simpa [← mul_smul, ← map_mul, a, c] using congrArg (emb _ X.Lim e • ·) h.symm
    rw [← ENNReal.toReal_add (fin e) (fin f), ← Rk.sup_add_inf bot_le, sup, inf]; simp
  · rw [show N 1 = X.Γ D by ext; simp [N]]; rfl

theorem Rk_ker_le (s : X.Lim) (D) : Rk (X.Γ D ⊓ (X.act s).ker) ⊥ ≤ .ofReal (X.vol D * (1 - ‖s‖)) := by
  obtain ⟨c, l, u⟩ := exists_isUnit_add (UltraPower K late) s
  grw [← gauge_map_eq _ (injective_act X u), ← l, ← Rk_const]
  · exact Rk.mono_left (by rintro _ ⟨ξ, m, rfl⟩; exact ⟨ξ, m.1, by simpa [add_smul] using m.2⟩)
  · simp

theorem Rk_range_le (s : X.Lim) (D) : Rk (X.Γ D ⊓ (X.act s).range) ⊥ ≤ .ofReal (X.vol D * ‖s‖) := by
  obtain ⟨w, e⟩ := OpField.regular s
  have := Rk_ker_le X (1 - s * w) D
  rw [rank_one_sub (by rw [← mul_assoc, e]), rank_mul_quasi e, sub_sub_cancel] at this
  exact le_trans (Rk.mono_left (inf_le_inf_left _ (by rintro _ ⟨ξ, rfl⟩; simp [← mul_smul, sub_mul, e]))) this

theorem exists_units (p : IsPolytope D) (w : IsPolytope W) (pos : 0 < t) :
    ∃ s : Finset E, ↑s ⊆ points D ∧ X.Γ (D + W) ≤ s.sup fun ψ => (X.Γ (W + t • X.H)).map (X.act (X.unit ψ)) := by
  obtain ⟨q, q0, lt⟩ := exists_rat_btwn (half_pos pos)
  obtain ⟨s, a, b⟩ := X.exists_cover D q0
  refine ⟨s, a, (X.Γ_le_space q0 (D' := D + (W + (q : ℝ) • X.H)) fun _ => (add_assoc ..).le).trans ?_⟩
  have e (Q : E → Val E → ℝ) : s.sup (fun ψ => X.space (Q ψ)) = Ambient.of K _ _ fun i => od '' ⋃ ψ ∈ s, X.pad (Q ψ) i.2 := by
    classical
    clear a b
    induction s using Finset.induction with
    | empty => simpa using Ambient.of_empty.symm
    | insert ψ s _ ih => rw [Finset.sup_insert, ih]; simp only [Pads.space_eq, Ambient.of, ← Ambient.lim_sup, ← Submodule.span_union, ← Set.image_union, Finset.set_biUnion_insert]
  simp only [Pads.map_Γ]
  refine le_trans ?_ (Finset.sup_mono_fun fun _ _ => X.space_le_Γ _)
  rw [e, Pads.space_eq]
  refine Ambient.lim_mono fun i => Submodule.span_mono (Set.image_mono (Set.image_mono ?_))
  rintro _ ⟨_, ⟨ψ, ⟨g, m⟩, rfl⟩, z, k, rfl⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := (Toric.points_add p (w.add (X.polytope.ratCast_smul (q := q) (mod_cast q0.le)))).le m
  obtain ⟨φ, m, near⟩ := b u hu
  refine Set.mem_iUnion₂.2 ⟨φ, m, _, ⟨_, ⟨g, fun G => ?_⟩, rfl⟩, z, k, rfl⟩
  have := hv G; have := near G; have := X.H_nonneg G
  simp at *; nlinarith

theorem le_share {t : ℚ} (p : 0 < t) {w} (l : Rk (X.space ((t : ℝ) • X.H)) (X.inside w) ≤ .ofReal r * Rk (X.space ((t : ℝ) • X.H)) ⊥) (r0 : 0 ≤ r) (q : 0 < ε) :
    ∀ᶠ q in iteratedPairUltrafilter, 1 - r ≤ X.κ q.2 * ‖w q‖ + ε := by
  obtain ⟨v, z, s⟩ := X.axioms.stable t p
  obtain ⟨c, d⟩ := X.axioms.dimLe ((t : ℝ) • X.H)
  rw [Pads.Rk_space s, ← ENNReal.ofReal_mul r0, Pads.space_eq] at l
  filter_upwards [Ambient.eventually_cut_le (r := v * (r + ε / 2)) (fun _ => (X.finite_pad ..).image _) d z
    (l.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith))),
    tendsto_snd_pairFilter.eventually ((s v z).eventually_const_le (u := 1 - ε / 2) (by simp [z.ne', q]))] with i a b
  set c := lmul K (cut K X.F (X.κ i.2))
  have e Λ T : excess K Λ (c '' (ideal K (w i)).comap c) T ≤ ‖w i‖ := excess_le_norm (Set.image_subset_iff.2 fun _ m => Submodule.mem_sup_right m)
  grw [← excess_image_oddEmbedding (X.finite_pad ..) Set.finite_empty, excess_le_cut (X.κ_pos i.2) ((X.finite_pad ..).image _) (by simp),
    excess_triangle _ (c '' (ideal K (w i)).comap c), e] at b
  rw [mul_comm _ v, mul_assoc, mul_le_mul_iff_right₀ z, mul_comm v] at a
  linarith

def secs (D : Val E → ℝ) : Submodule (UltraPower K late)ᵐᵒᵖ X.Lim :=
  ⟨(X.𝒜 D).toAddSubmonoid, fun c _ m => by simpa using X.mul_mem m (X.const_mem c.unop)⟩

@[simp] theorem mem_sections_iff_mem_graded {s} : s ∈ secs X D ↔ s ∈ X.𝒜 D := .rfl

theorem Rk_le_of_space {Z 𝒵} (h : IsPair X.Lim X.Γ (secs X) Z 𝒵) {t : ℚ} (p : 0 < t) (l : Z ≤ X.space ((t : ℝ) • X.H)) (small : ∀ b ∈ 𝒵, ‖b‖ ≤ r) :
    Rk Z ⊥ ≤ .ofReal (r * X.vol ((t : ℝ) • X.H)) := by
  have r0 : 0 ≤ r := by simpa using small 0 (zero_mem _)
  obtain ⟨F, rfl, rfl⟩ := h
  obtain ⟨v, z, s⟩ := X.axioms.stable t p
  replace s := Pads.Rk_space s
  grw [ENNReal.ofReal_mul r0, ← Rk_le_vol X (X.space_le_Γ _) ⊥, s, ← ENNReal.ofReal_mul r0]
  refine Rk.le_of_fg fun Y le fg => ?_
  obtain ⟨n, x, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  choose ξ m e using fun a => (F.mem_eval X.Γ).1 (le (Submodule.subset_span ⟨a, rfl⟩))
  have sum := (Rk.add_of_le (le.trans l) bot_le).trans s
  obtain ⟨a, b⟩ := ENNReal.add_ne_top.1 (sum.trans_ne (by simp))
  replace sum := congrArg ENNReal.toReal sum
  rw [ENNReal.toReal_add a b, ENNReal.toReal_ofReal z.le] at sum
  obtain ⟨c, k, eq, big⟩ := X.axioms.exists_sections (p := F.p) (m · |>.1) (m · |>.2) fun w i ε => le_share X p (w := w) (ε := ε)
    (r := (Rk (X.space ((t : ℝ) • X.H)) (span _ (.range x))).toReal / v) (by
      rw [s, ← ENNReal.ofReal_mul' z.le, div_mul_cancel₀ _ z.ne', ENNReal.ofReal_toReal a]
      exact Rk.anti_right (Submodule.span_le.2 (Set.range_subset_iff.2 fun a => e a ▸ i a))) (by positivity)
  have := big.trans (small _ ((F.mem_eval _).2 ⟨c, ⟨k, eq⟩, rfl⟩))
  rw [one_sub_div z.ne', div_le_iff₀ z] at this
  exact (ENNReal.ofReal_toReal b).ge.trans (ENNReal.ofReal_le_ofReal (by linarith))

end FormsAsCovers.Sheaf.Ring
