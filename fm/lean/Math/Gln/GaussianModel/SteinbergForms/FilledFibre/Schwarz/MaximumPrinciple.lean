import Gln.GaussianModel.SteinbergForms.FilledFibre.Schwarz.Main

noncomputable section
namespace SteinbergForms.Filling.Schwarz
open SteinbergRankThree.Datum (ℓ)
open Filter Set SteinbergForms.Leaf SteinbergForms.Leaf.Potential
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {m : ℕ} (v : Leaf.Vertex m) {B K : Set (Pt (m + 1))}

theorem exists_weight_large_near_walls (b : Leaf.Bounded B) (W : Finset (Fin 2 × (Fin (m + 1) → ℚ_[ℓ]))) (Θ : ℝ) {c δ} (p : 0 < c) (o : 0 < δ) :
    ∃ G, (∀ A S, G ∈ v.toric A S W) ∧ ∃ c' ∈ Ioc 0 c, ∀ z ∈ B, (∀ l ∈ W, 0 < z.wall l.1 l.2) →
      0 ≤ G z ∧ ((∀ l ∈ W, c ≤ z.wall l.1 l.2) → G z ≤ δ) ∧ ∀ l ∈ W, z.wall l.1 l.2 < c' → Θ ≤ G z := by
  obtain ⟨U, s, sub⟩ := b.exists_steady
  obtain ⟨R, R₀, H⟩ := ((eventually_ge_atTop 0).and (W.eventually_all.2 fun l _ =>
    show ∀ᶠ R in atTop, ∀ z ∈ B, 0 < z.wall l.1 l.2 → v.green l z + lg (z.wall l.1 l.2) ∈ Icc (-R) R ∧ lg (z.wall l.1 l.2) ≤ R by
      obtain ⟨a, p, lo⟩ := (Grids.above_metric v s l.1).subset sub
      filter_upwards [eventually_ge_atTop (-lg a), form_bdd b l.1 (algebraMap ℚ_[ℓ] _ ∘ l.2), eventually_all.2 fun i => form_bdd b l.1 (v.row l.1 i)] with R x y u z i o
      have n := (p.trans_le (lo z i)).ne'
      rw [Vertex.green, log_div₂ n o.ne', sub_add_cancel, log_le_iff_le_powNeg o.ne', z.wall_eq (b.log_ne i)]
      exact ⟨⟨by linarith [log_le_log₂ p (lo z i)], (log_le_iff_le_powNeg n).2 (Grids.metric_eq v (b.log_ne i) _ ▸ Finset.sup_le fun j _ => u j z i)⟩, y z i⟩)).exists
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt o (∑ _l ∈ W, (3 * R - lg c))
  refine ⟨η • ∑ l ∈ W, (v.green l + (2 * R) • 1), fun A S => Submodule.smul_mem _ η (sum_mem fun l i =>
    add_mem (Submodule.subset_span (.inr (.inl ⟨l, i, rfl⟩))) (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl)))), min c (pw (Θ / η)), by simp [p], fun z j h => ?_⟩
  replace H (l i) := H l i z j (h l i)
  have nn (l) (i : l ∈ W) : 0 ≤ v.green l z + 2 * R := by linarith [(H l i).1.1, (H l i).2]
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact ⟨mul_nonneg pη.le (Finset.sum_nonneg nn), fun k => small.le.trans' ((mul_comm ..).trans_le (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun l i => by linarith [(H l i).1.2, log_le_log₂ p (k l i)]) pη.le)), fun l i k => (div_le_iff₀' pη).1 ((Finset.single_le_sum nn i).trans' (by
      linarith [(H l i).1.1, (log_le_log₂ (h l i) (lt_min_iff.1 k).2.le).trans_eq log_negPower]))⟩

theorem invariant (A : Leaf.Annulus) {Γ : Set SL(m + 1, ℚ_[ℓ])} (co : ∃ D, IsCompact D ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ D) (h : Leaf.Bounded K) :
    ∃ B ⊇ K, Leaf.Bounded B ∧ ∀ 𝒜 ∈ Potential.fine B, ∃ C ≥ 0, ∀ W (Θ : ℝ), ∀ c > 0, ∀ E > 0, ∃ c' ∈ Ioc 0 c, ∀ S F (f : Pt (m + 1) → ℝ) L, A.edges ⊆ S →
      Grids.Primitive F → (∀ γ ∈ Γ, ∀ z ∈ A.zone 0 W c', f (γ • z) = f z) → ∀ Ψ ∈ v.toric A S W,
        (∀ V ∈ 𝒜, Affinoid V → V ⊆ B ∩ A.zone 0 W c' → Rough V (fun z => f z + Ψ z) E) →
        (∀ z ∈ B ∩ A.zone 0 W c', f z ≤ L + Θ ∧ (z ∈ v.pieces S F → f z ≤ L)) → ∀ z ∈ K ∩ A.zone 0 W c, f z ≤ L + C * E := by
  obtain ⟨D, cD, co⟩ := co
  obtain ⟨B, sub, b, C, pC, H⟩ := exists_peaks v A h
  refine ⟨K ∪ D • B, subset_union_left, h.union (b.compact_smul cD), fun 𝒜 fine => ?_⟩
  obtain ⟨_, n, small⟩ := fine_iff.1 (fine_mono subset_union_right fine)
  obtain ⟨R, pR, loc⟩ := peaks_of_fine ((fine_of (close_smul b cD n)).and ((fine_forall (fine_toric v b)).and ((fine_ratio b).and
    (eventually_all.2 fun k => eventually_all.2 fun j => (slow_wall b k (Pi.single j 1)).le_or_ge (half_lt_self one_pos)))))
  refine ⟨C * (R * 19) + 1, by positivity, fun W Θ c pc E pE => ?_⟩
  obtain ⟨G, tG, c', pc', hG⟩ := exists_weight_large_near_walls v b W Θ pc pE
  obtain ⟨q, -, lq⟩ := exists_btwn pc'.1
  have lc : pw q * (1 / 2) ≤ c := (mul_le_of_le_one_right' (by simp)).trans (lq.le.trans pc'.2)
  refine ⟨_, ⟨by simp, lc⟩, fun S F f L edges prim inv Ψ tΨ rough top x hx => ?_⟩
  have st := Grids.zone_steady A W (pw q * (1 / 2))
  set Z := A.zone 0 W (pw q * (1 / 2))
  replace hG {z} (i : z ∈ B) (j : z ∈ Z) := hG z i fun l k => lt_of_lt_of_le (by simp) (j.2 l k)
  choose d mem move using fun g => show ∃ d ∈ D, ∀ z ∈ B, z ∈ Z → f (g • z) = f (d • z) ∧ min (f (g • z)) (L + Θ) = f (d • z) from
    let ⟨γ, a, k⟩ := co g
    ⟨_, k, fun z i j => by rw [← inv γ a _ (st.2 g z j), smul_smul]; exact ⟨rfl, min_eq_left (top _ ⟨.inr (smul_mem_smul k i), st.2 _ z j⟩).1⟩⟩
  obtain ⟨τ, le⟩ : ∃ τ : Pt (m + 1) → ℝ, ∀ z t, τ z ≤ t ↔ 0 ≤ t ∧ (z ∈ Z → ∀ g : SL(m + 1, ℚ_[ℓ]), min (f (g • z)) (L + Θ) - L - G z ≤ t) := by
    refine ⟨fun z => sSup (insert 0 {t | z ∈ Z ∧ ∃ g : SL(m + 1, ℚ_[ℓ]), min (f (g • z)) (L + Θ) - L - G z = t}), fun z t => ?_⟩
    rw [csSup_le_iff (.insert _ ⟨Θ - G z, ?_⟩) (insert_nonempty ..), forall_mem_insert]
    · exact and_congr_right' ⟨fun h i g => h _ ⟨i, g, rfl⟩, fun h _ ⟨i, g, e⟩ => e ▸ h i g⟩
    · rintro _ ⟨-, g, rfl⟩; linarith [min_le_right (f (g • z)) (L + Θ)]
  have ge (z) := (le z _).1 le_rfl
  have up {z t} (p : 0 ≤ t) (h : z ∈ Z → Θ ≤ G z + t) : τ z ≤ t :=
    (le z t).2 ⟨p, fun j g => by linarith [min_le_right (f (g • z)) (L + Θ), h j]⟩
  have bdd : BddAbove (τ '' {z ∈ B | z.base ∈ A.set 0}) :=
    ⟨|Θ|, forall_mem_image.2 fun z i => up (abs_nonneg _) fun j => by linarith [(hG i.1 j).1, le_abs_self Θ]⟩
  have slow (g : SL(m + 1, ℚ_[ℓ])) (z) : τ z ≤ τ (g • z) := (le ..).2 ⟨(ge _).1, fun j γ => by
    simpa [smul_smul, toric_smul v (tG A S) (st.log_ne j)] using (ge _).2 (st.2 g z j) (γ * g⁻¹)⟩
  have xZ := (zone_subset sub lc hx).2
  suffices τ x ≤ 0 + C * (R * (19 * E)) by
    have e := move 1 x (sub hx.1) xZ; have k := (ge x).2 xZ 1
    rw [one_smul] at e k; linarith [e.1, e.2, (hG (sub hx.1) xZ).2.1 hx.2.2]
  refine H A S F τ _ 0 .rfl edges prim (by positivity) (fun g z => le_antisymm (by simpa using slow g⁻¹ (g • z)) (slow g z)) bdd (fun U u cell => ?_)
    (fun z i _ => (le ..).2 ⟨le_rfl, fun j g => ?_⟩) x hx.1 hx.2.1
  swap
  · linarith [(move g z i.1 j).2, (hG i.1 j).1, (top _ ⟨.inr (smul_mem_smul (mem g) i.1), st.2 _ z j⟩).2
      (by simpa only [Vertex.pieces, mem_ofPred, Vertex.sl_smul_mem_piece] using i.2)]
  refine loc τ _ (by positivity) U (u.trans (sep_subset ..)) (bdd.mono (image_mono u)) fun V w ⟨⟨y, my, close⟩, toric, ratio, chart⟩ T edge Φ har x i => ?_
  replace u := w.trans u
  suffices (∃ z ∈ V, τ x + Φ x - 13 * E ≤ Φ z) ∨ _ from this.elim (fun ⟨z, j, l⟩ =>
    let ⟨𝒰, t, a, b, k⟩ := Peaks.of_rough (fun _ => .zero pE) pE T edge Φ har z j
    ⟨𝒰, t, a, b, k.mono fun z k => ⟨k.1, by linarith [k.2, (ge z).1]⟩⟩) id
  obtain l | l := le_or_gt (τ x) E; · exact .inl ⟨x, i, by linarith⟩
  have := (le ..).not.1 (sub_lt_self (τ x) pE).not_ge
  push Not at this
  obtain ⟨xZ, g, touch⟩ := this (by linarith)
  have off {z} (i : z ∈ V) := b.log_ne (u i).1
  choose j unit using fun k => show ∃ j, ∀ z ∈ V, z.wall k (Pi.single j 1) ∈ Icc (1 / 2) 1 from
    let ⟨j, _, e⟩ := (Finset.le_sup_iff one_pos).1 (Shtuka.sup_wall (off i) k).ge
    ⟨j, fun z m => ⟨(chart k j).resolve_left (fun h => (h x i).not_ge e) z m, Finset.sup_le_iff.1 (Shtuka.sup_wall (off m) k).le j (by simp)⟩⟩
  have pos (k) {z} (i : z ∈ V) := one_half_pos.trans_le (unit k z i).1
  have self (k l) {z} (i : z ∈ V) : z.wall k l ≤ z.wall k l / z.wall k (Pi.single (j k) 1) := le_div_self zero_le (pos k i) (unit k z i).2
  obtain ⟨T', edge', new⟩ := exists_cut edge (ρ := fun (l : W) z => z.wall l.1.1 l.1.2 / z.wall l.1.1 (Pi.single (j l.1.1) 1)) (fun l =>
    ⟨_, ratio l.1.1 (algebraMap ℚ_[ℓ] _ ∘ l.1.2) _ ⟨_, one_half_pos, fun z i => (unit _ z i).1.trans_eq (z.wall_eq (off i) ..)⟩,
      fun z i => by simp [z.wall_eq (off i)]⟩) fun _ => q
  set P := {z ∈ V | ∀ l : W, pw q ≤ z.wall l.1.1 l.1.2 / z.wall l.1.1 (Pi.single (j l.1.1) 1)}
  have zone : P ⊆ Z := fun z i => ⟨(u i.1).2, fun l k => (mul_le_mul' (i.2 ⟨l, k⟩) (unit _ z i.1).1).trans_eq (div_mul_cancel₀ _ (pos _ i.1).ne')⟩
  replace toric := toric P (sep_subset ..) A S W _ (by simp) zone (cell.subset fun _ i => w i.1)
  obtain ⟨𝒰, t, a, free, k⟩ := Peaks.of_rough (σ := fun z => f (d g • z) - L - G z) (fun a =>
    ((rough _ (small _ (smul_mem_smul (mem g) my) (d g • P) (forall_mem_image.2 fun z i => close z i.1 _ (mem g))) (a.smul _)
      (forall_mem_image.2 fun z i => ⟨.inr (smul_mem_smul (mem g) (u i.1).1), st.2 _ z (zone i)⟩)).smul.add
        (((Harmonic.const (-L)).sub (toric Ψ tΨ)).sub (toric G (tG A S))) (lt_two_mul_self pE)).congr fun z i => by rw [toric_smul v tΨ (off i.1)]; ring)
    (by positivity) T' edge' Φ (har.subset (sep_subset ..)) x ⟨i, fun w => le_trans (lq.le.trans (le_of_not_gt fun k =>
      l.not_ge (up (z := x) pE.le fun j => by linarith [(hG (u i).1 j).2.2 w w.2 k]))) (self _ _ i)⟩
  rw [(move g x (u i).1 xZ).2] at touch
  by_cases! o : ∀ j, t j ∈ T
  · exact .inr ⟨𝒰, t, o, free, k.mono fun z ⟨i, k⟩ => ⟨i.1, by linarith [(ge z).2 (zone i) g, (move g z (u i.1).1 (zone i)).2]⟩⟩
  obtain ⟨n, o⟩ := o
  obtain ⟨z, one, i, k⟩ := ((free.eventually_norm n).and k).exists
  obtain ⟨w, e⟩ := new _ (a n) o z i.1 one
  exact .inl ⟨z, i.1, by linarith [(hG (u i.1).1 (zone i)).2.2 w w.2 (((self _ _ i.1).trans_eq e).trans_lt lq), min_le_right (f (g • z)) (L + Θ),
    (move g z (u i.1).1 (zone i)).2]⟩

end SteinbergForms.Filling.Schwarz
