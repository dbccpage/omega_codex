import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.MaximumAtVertex

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {m : ℕ}

theorem Rough.smul {V : Set (Pt (m + 1))} {σ E} {γ : SL(m + 1, ℚ_[ℓ])} (h : Rough (γ • V) σ E) : Rough V (fun z => σ (γ • z)) E := fun x m ι _ U c k => by
  obtain ⟨f, ⟨s, a⟩, t, p, lo, hi⟩ := h _ (smul_mem_smul_set m) ι (γ • U ·) c fun i => ⟨(k i).1.smul γ, smul_set_mono (k i).2.1, forall_mem_image.2 (k i).2.2⟩
  refine ⟨fun z => f (γ • z), (s.exists_comp γ.1 1).imp fun s h => ?_, t, p, lo, fun i z m => hi i _ (smul_mem_smul_set m)⟩
  simp only [Shtuka.translate_one] at h; exact (h _ f a).subset fun z => smul_mem_smul_set

theorem Rough.zero {V : Set (Pt (m + 1))} {E} (p : 0 < E) : Rough V (fun _ => 0) E := by simpa using Rough.of_analytic (V := V) (analytic_const 0) (.const 0) one_pos p

end Potential

namespace Vertex
open Potential
open SteinbergRankThree.Datum (ℓ)
open Filter Set
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {m : ℕ} (v : Vertex m) {F : MvPolynomial (Option (Fin 2 × Fin m)) ℤ} {K : Set (Pt (m + 1))}

theorem maximum (A : Annulus) (f : F.map (Int.castRingHom (ZMod ℓ)) ≠ 0) {Γ : Set SL(m + 1, ℚ_[ℓ])} (co : ∃ D, IsCompact D ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ D)
    (h : Bounded K) (k : ∀ z ∈ K, z.base ∈ A.set 0) : ∃ B, Bounded B ∧ (∀ z ∈ B, z.base ∈ A.set 0) ∧ ∀ N ∈ close B, ∃ C ≥ 0, ∀ (σ : Pt (m + 1) → ℝ) τ E L, 0 ≤ E →
      (∀ γ ∈ Γ, ∀ z, z.base ∈ A.set 0 → σ (γ • z) = σ z) → BddAbove (σ '' B) → v.PshOn A τ B N σ E → (∀ z ∈ B ∩ v.pieces A.edges F, σ z ≤ L) → ∀ z ∈ K, σ z ≤ L + C * E := by
  obtain ⟨D, c, co⟩ := co
  obtain ⟨B₀, -, b, C, p, H⟩ := exists_peaks v A h
  replace b := b.subset (sep_subset B₀ (·.base ∈ A.set 0))
  refine ⟨_, b.compact_smul c, by rintro _ ⟨d, -, z, m, rfl⟩; simpa using m.2, fun N n => ?_⟩
  obtain ⟨R, q, loc⟩ := peaks_of_fine ((fine_of (close_smul b c n)).and (fine_green v b))
  refine ⟨C * (R * 18), by positivity, fun σ τ E L pos inv ⟨M, top⟩ psh low x hx => ?_⟩
  suffices ∀ E' ∈ Ioi E, σ x ≤ L + C * (R * 18) * E' from
    ge_of_tendsto (x := 𝓝[>] E) (((tendsto_id.const_mul _).const_add L).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall this)
  intro E' (l : E < E')
  have e := pos.trans_lt l
  have move (g : SL(m + 1, ℚ_[ℓ])) : ∃ d ∈ D, ∀ z : Pt (m + 1), z.base ∈ A.set 0 → σ (g • z) = σ (d • z) :=
    let ⟨γ, a, b⟩ := co g; ⟨_, b, fun z m => by rw [mul_smul, inv γ a _ (by simpa)]⟩
  choose d mem move using move
  let ρ (z) := ⨆ g : SL(m + 1, ℚ_[ℓ]), min (σ (g • z)) (max M (σ x))
  have le (g : SL(m + 1, ℚ_[ℓ])) (z) : min (σ (g • z)) (max M (σ x)) ≤ ρ z := le_ciSup (f := fun g : SL(m + 1, ℚ_[ℓ]) => min (σ (g • z)) _) ⟨_, forall_mem_range.2 fun _ => min_le_right ..⟩ g
  have eq (g) {z} (m : z ∈ {z ∈ B₀ | z.base ∈ A.set 0}) : min (σ (g • z)) (max M (σ x)) = σ (d g • z) := by
    rw [move g z m.2]; exact min_eq_left (le_max_of_le_left (top ⟨_, smul_mem_smul (mem g) m, rfl⟩))
  refine le_trans (by simpa using le 1 x) ((H A _ F ρ (R * (6 * (3 * E'))) L .rfl subset_rfl f (by positivity) (fun γ z => ?_)
    ⟨_, forall_mem_image.2 fun z _ => ciSup_le fun _ => min_le_right ..⟩ (fun W w cell => ?_) (fun z m a => ciSup_le fun g => ?_) x hx (k x hx)).trans_eq (by ring))
  · exact (Equiv.mulRight γ).iSup_congr (by simp [mul_smul])
  · refine loc ρ _ (by positivity) W w ⟨_, forall_mem_image.2 fun z _ => ciSup_le fun _ => min_le_right ..⟩ fun V u ⟨⟨y, m, near⟩, green⟩ => .of_rough (fun a => ?_) (by positivity)
    refine (Rough.of_touch (E := 2 * E') (D := E') fun z i => ?_).mono (by linarith)
    obtain ⟨g, o⟩ := exists_lt_of_lt_ciSup (sub_lt_self (ρ z) e)
    refine ⟨fun z => σ (d g • z), ?_, by rw [eq g (w (u i))] at o; linarith, fun z i => by linarith [eq g (w (u i)) ▸ le g z]⟩
    obtain ⟨t, above, psh⟩ := psh _ (smul_mem_smul (mem g) m) _ (a.smul (d g)) (forall_mem_image.2 fun z i => ⟨near z i _ (mem g), by simpa using (w (u i)).2⟩)
    have G (k) := (green A.edges (k, t k) (cell.subset u)
      ((above k).imp fun _ => .imp_right fun h z i => (h _ (smul_mem_smul_set i)).trans (Shtuka.wall_sl_smul (a.1.log_ne i) ..).le)).const_mul (-τ k)
    exact ((psh.rough l).smul.add ((G 0).add (G 1)) (lt_two_mul_self e)).congr fun z i => by simp only [green_smul v (a.1.log_ne i), Fin.sum_univ_two]; ring
  · rw [eq g ⟨m.1, a⟩]; exact low _ ⟨smul_mem_smul (mem g) ⟨m.1, a⟩, by simpa only [pieces, mem_ofPred, sl_smul_mem_piece] using m.2⟩

theorem uniform (A₀ : Annulus) (h : Bounded K) : ∃ B, Bounded B ∧ ∀ 𝒜 ∈ fine B, ∃ C ≥ 0, ∀ (A : Annulus) S F (σ : Pt (m + 1) → ℝ) E L, A.set 0 ⊆ A₀.set 0 → A.edges ⊆ S →
    MvPolynomial.map (Int.castRingHom (ZMod ℓ)) F ≠ 0 → 0 < E → (∀ (γ : SL(m + 1, ℚ_[ℓ])) z, σ (γ • z) = σ z) → BddAbove (σ '' {z ∈ B | z.base ∈ A.set 0}) →
      (∀ V ∈ 𝒜, Affinoid V → V ⊆ {z ∈ B | z.base ∈ A.set 0} → ∃ W, ∃ c > 0, V ⊆ A.zone 0 W c ∧ ∃ Ψ ∈ v.toric A S W, Rough V (fun z => σ z + Ψ z) E) →
      (∀ z ∈ B ∩ v.pieces S F, z.base ∈ A.set 0 → σ z ≤ L) → ∀ z ∈ K, z.base ∈ A.set 0 → σ z ≤ L + C * E := by
  obtain ⟨B, -, b, C, p, H⟩ := exists_peaks v A₀ h
  refine ⟨B, b, fun 𝒜 m => ?_⟩
  obtain ⟨R, q, loc⟩ := peaks_of_fine (inter_mem m (fine_toric v b))
  refine ⟨C * (R * 12), by positivity, fun A S F σ E L sub edges f pos inv bdd psh low z k a =>
    (H A S F σ (R * (6 * (2 * E))) L sub edges f (by positivity) inv bdd (fun W w cell => ?_) low z k a).trans_eq (by ring)⟩
  refine loc σ _ (by positivity) W (w.trans (sep_subset ..)) (bdd.mono (image_mono w)) fun V u m => .of_rough (fun a => ?_) (by positivity)
  obtain ⟨W, c, p, l, Ψ, t, r⟩ := psh V m.1 a (u.trans w)
  exact (r.add ((m.2 A S W c p l (cell.subset u) Ψ t).const_mul (-1))
    (lt_two_mul_self pos)).congr (by simp)

theorem rough_le (A₀ : Annulus) (h : Bounded K) (W) (Θ : ℝ) {c} (p : 0 < c) {ε : ℝ} (e : 0 < ε) : ∃ B ⊇ K, Bounded B ∧ ∃ c' ∈ Set.Ioc 0 c, ∀ 𝒜 ∈ fine B, ∃ E > 0,
    ∀ (A : Annulus) S F σ, A.set 0 ⊆ A₀.set 0 → A.edges ⊆ S → MvPolynomial.map (Int.castRingHom (ZMod ℓ)) F ≠ 0 → ∀ Ψ ∈ v.toric A S W,
      (∀ V ∈ 𝒜, Affinoid V → V ⊆ B ∩ A.zone 0 W c' → Rough V σ E) → (∀ z ∈ B ∩ A.zone 0 W c', σ z ≤ Ψ z + Θ ∧ (z ∈ v.pieces S F → σ z ≤ Ψ z)) →
      ∀ z ∈ K ∩ A.zone 0 W c, σ z ≤ Ψ z + ε := by
  obtain ⟨B, sub, b, C, C₀, H⟩ := exists_peaks v A₀ h
  obtain ⟨D, compact, one, proper⟩ : ∃ D : Set SL(m + 1, ℚ_[ℓ]), IsCompact D ∧ 1 ∈ D ∧ ∀ γ, ∀ z ∈ B, γ • z ∈ B → γ ∈ D :=
    let ⟨D, c, h⟩ := b.exists_isCompact b; ⟨_, c.insert 1, .inl rfl, fun γ z a b => .inr (h γ z a b)⟩
  obtain ⟨δ, δ₀, rfl⟩ : ∃ δ > 0, ε = δ * (3 + 3 * C) := ⟨ε / (3 + 3 * C), by positivity, by field_simp⟩
  obtain ⟨N, far⟩ := Archimedean.arch Θ δ₀
  rw [nsmul_eq_mul] at far
  replace compact : IsCompact (D ^ N) := N.rec (by simpa using isCompact_singleton) fun k h => pow_succ D k ▸ h.mul compact
  obtain ⟨G, hG, c', o, G₀, G₁, G₂⟩ : ∃ G, (∀ A S, G ∈ v.toric A S W) ∧ ∃ c' ∈ Ioc 0 c, (∀ z ∈ B, (∀ l ∈ W, 0 < z.wall l.1 l.2) → 0 ≤ G z) ∧
      (∀ z ∈ B, (∀ l ∈ W, c ≤ z.wall l.1 l.2) → G z ≤ δ) ∧ ∀ z ∈ B, (∀ l ∈ W, 0 < z.wall l.1 l.2) → ∀ l ∈ W, z.wall l.1 l.2 < c' → Θ ≤ G z := by
    obtain ⟨R, R₀, bound⟩ := ((eventually_ge_atTop 0).and (W.eventually_all.2 fun l _ =>
      show ∀ᶠ R in atTop, ∀ z ∈ B, 0 < z.wall l.1 l.2 → |v.green l z + lg (z.wall l.1 l.2)| ≤ R ∧ lg (z.wall l.1 l.2) ≤ R by
        obtain ⟨⟨a, p, lo⟩, X, -, hi⟩ := And.intro (above_metric v b l.1) ((vertical_wall l.1 l.2 0).exists_le b)
        choose Y _ top using fun i => (vertical_form l.1 (v.row l.1 i) 0).exists_le b
        filter_upwards [eventually_ge_atTop (lg X), eventually_ge_atTop (max |lg a| |lg (Finset.univ.sup Y)|)] with R x y z m o
        rw [green, log_div₂ (p.trans_le (lo z m)).ne' o.ne', sub_add_cancel]
        exact ⟨y.trans' (abs_le_max_abs_abs (log_le_log₂ p (lo z m)) (log_le_log₂ (p.trans_le (lo z m))
          ((metric_eq v (b.log_ne m) _).trans_le (Finset.sup_mono_fun fun i _ => (max_le_iff.1 (top i z m)).2)))), x.trans' (log_le_log₂ o (max_le_iff.1 (hi z m)).2)⟩)).exists
    obtain ⟨η, η₀, small⟩ := exists_pos_mul_lt δ₀ (∑ _l ∈ W, (3 * R - lg c))
    have nn (z) (m : z ∈ B) (h : ∀ l ∈ W, 0 < z.wall l.1 l.2) (l) (i : l ∈ W) : 0 ≤ v.green l z + 2 * R := by have := bound l i z m (h l i); linarith [abs_le.1 this.1]
    refine ⟨fun z => η * ∑ l ∈ W, (v.green l z + 2 * R), fun A S => ?_, min c (pw (Θ / η)), by simp [p], fun z m h => mul_nonneg η₀.le (Finset.sum_nonneg (nn z m h)),
      fun z m h => ?_, fun z m h l i k => (div_le_iff₀' η₀).1 ((Finset.single_le_sum (nn z m h) i).trans' ?_)⟩
    · convert (v.toric A S W).smul_mem η (sum_mem (t := W) fun l m => add_mem (Submodule.subset_span (.inr (.inl ⟨l, m, rfl⟩)))
        (Submodule.smul_mem _ (2 * R) (Submodule.subset_span (.inl rfl)))) using 1
      ext; simp only [Pi.smul_apply, Finset.sum_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul, mul_one]
    · refine small.le.trans' ((mul_comm ..).trans_le (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun l i => ?_) η₀.le))
      linarith [abs_le.1 (bound l i z m (p.trans_le (h l i))).1, log_le_log₂ p (h l i)]
    · linarith [abs_le.1 (bound l i z m (h l i)).1, (log_le_log₂ (h l i) (lt_min_iff.1 k).2.le).trans_eq log_negPower]
  have c₀ := half_pos o.1
  refine ⟨D ^ N • B, fun z m => by simpa using smul_mem_smul (one_mem_pow (n := N) one) (sub m), b.compact_smul compact, c' / 2, ⟨c₀, (half_lt_self o.1).le.trans o.2⟩, fun 𝒜 m𝒜 => ?_⟩
  obtain ⟨_, n, small⟩ := fine_iff.1 m𝒜
  obtain ⟨R, R₀, loc⟩ := peaks_of_fine ((fine_of (close_smul b compact n)).and ((fine_toric v b).and
    (W.eventually_all.2 fun l _ => (slow_wall b l.1 l.2).le_or_ge (half_lt_self o.1))))
  obtain ⟨E, E₀, hE⟩ : ∃ E > 0, R * (6 * (2 * E + E)) = δ := ⟨δ / (18 * R), by positivity, by field_simp; ring⟩
  refine ⟨E, E₀, fun A S F σ inside edges f Ψ hΨ psh outer x hx => ?_⟩
  set Z := A.zone 0 W (c' / 2)
  have inv {z} (h : z ∈ B) (γ : SL(m + 1, ℚ_[ℓ])) : γ • z ∈ Z ↔ z ∈ Z := by simp [Z, Annulus.zone, Shtuka.wall_sl_smul (b.log_ne h)]
  have walls {z} (m : z ∈ Z) (l) (i : l ∈ W) := c₀.trans_le (m.2 l i)
  replace outer {z k γ} (m : z ∈ B) (i : z ∈ Z) (l : k ≤ N) (d : γ ∈ D ^ k) : σ (γ • z) ≤ Ψ z + Θ ∧ (z ∈ v.pieces S F → σ (γ • z) ≤ Ψ z) := by
    simpa only [toric_smul v hΨ (b.log_ne m), pieces, mem_ofPred, sl_smul_mem_piece] using outer _ ⟨smul_mem_smul (pow_subset_pow_right one l d) m, (inv m γ).2 i⟩
  obtain ⟨τ, le⟩ : ∃ τ : Pt (m + 1) → ℝ, ∀ {z t}, z ∈ B → (τ z ≤ t ↔ 0 ≤ t ∧ (z ∈ Z → ∀ k ≤ N, ∀ γ ∈ D ^ k, σ (γ • z) - Ψ z - G z - k * δ ≤ t)) := by
    refine ⟨fun z => sSup (insert 0 {t | z ∈ Z ∧ ∃ k ≤ N, ∃ γ ∈ D ^ k, σ (γ • z) - Ψ z - G z - k * δ = t}), fun {z t} m => ?_⟩
    rw [csSup_le_iff (.insert _ ⟨Θ, ?_⟩) (insert_nonempty ..), forall_mem_insert]
    · exact and_congr_right' ⟨fun h i k l γ d => h _ ⟨i, k, l, γ, d, rfl⟩, fun h _ ⟨i, k, l, γ, d, e⟩ => e ▸ h i k l γ d⟩
    · rintro _ ⟨i, k, l, γ, d, rfl⟩; linarith [(outer m i l d).1, G₀ z m (walls i), show 0 ≤ k * δ by positivity]
  have ge {z} (m : z ∈ B) := (le m).1 le_rfl
  have top {z} (m : z ∈ B) {t} (p : 0 ≤ t) (h : z ∈ Z → Θ ≤ G z + t) : τ z ≤ t :=
    (le m).2 ⟨p, fun i k l γ d => by linarith [(outer m i l d).1, h i, show 0 ≤ k * δ by positivity]⟩
  have bdd (z) (m : z ∈ B) : τ z ≤ |Θ| := top m (abs_nonneg _) fun i => by linarith [G₀ z m (walls i), le_abs_self Θ]
  have slow {z} {g : SL(m + 1, ℚ_[ℓ])} (m : z ∈ B) (m' : g • z ∈ B) : τ (g • z) ≤ τ z + δ := (le m').2 ⟨by linarith [(ge m).1], fun i k l γ d => by
    obtain rfl | l := l.eq_or_lt; · linarith [(outer m' i le_rfl d).1, G₀ _ m' (walls i), (ge m).1]
    have := (ge m).2 ((inv m g).1 i) (k + 1) l _ (pow_succ D k ▸ mul_mem_mul d (proper g z m m'))
    rw [toric_smul v hΨ (b.log_ne m), toric_smul v (hG A S) (b.log_ne m), smul_smul]; push_cast at this; linarith⟩
  obtain ⟨ρ, fixed, near⟩ : ∃ ρ : Pt (m + 1) → ℝ, (∀ (γ : SL(m + 1, ℚ_[ℓ])) z, ρ (γ • z) = ρ z) ∧ ∀ z ∈ B, ρ z - τ z ∈ Icc 0 (2 * δ) := by
    have : Nonempty (Pt (m + 1)) := ⟨x⟩
    refine ⟨fun z => τ (Classical.epsilon (· ∈ B ∩ MulAction.orbit SL(m + 1, ℚ_[ℓ]) z)) + δ, by simp only [MulAction.orbit_smul, implies_true], fun z i => ?_⟩
    obtain ⟨k, g, (e : g • z = _)⟩ := Classical.epsilon_spec (p := (· ∈ B ∩ MulAction.orbit SL(m + 1, ℚ_[ℓ]) z)) ⟨z, i, MulAction.mem_orbit_self z⟩
    dsimp only; rw [← e] at k ⊢
    have := slow (g := g⁻¹) k (by rwa [inv_smul_smul])
    rw [inv_smul_smul] at this; constructor <;> linarith [slow i k]
  have := H A S F ρ (δ + 2 * δ) (2 * δ) inside edges f (by positivity) fixed ⟨|Θ| + 2 * δ, forall_mem_image.2 fun z m => by linarith [(near z m.1).2, bdd z m.1]⟩
    (fun U u cell => .near (φ := τ) ?_ fun z m => near z (u m).1) (fun z m _ => ?_) x hx.1 hx.2.1
  · have k := (ge (sub hx.1)).2 ⟨hx.2.1, fun l i => ((half_lt_self o.1).le.trans o.2).trans (hx.2.2 l i)⟩ 0 N.zero_le 1 (by simp)
    simp only [one_smul, Nat.cast_zero] at k; linarith [(near x (sub hx.1)).1, G₁ x (sub hx.1) hx.2.2]
  swap
  · linarith [(near z m.1).2, (le m.1).2 ⟨le_rfl, fun i k l γ d => by linarith [(outer m.1 i l d).2 m.2, G₀ z m.1 (walls i), show 0 ≤ k * δ by positivity]⟩]
  rw [← hE]
  refine loc τ _ (by positivity) U (u.trans (sep_subset ..)) ⟨_, forall_mem_image.2 fun z m => bdd z (u m).1⟩ fun V w ⟨⟨y, m, close⟩, toric, wall⟩ =>
    .of_rough (fun a => .of_touch fun z i => ?_) (by positivity)
  replace u := w.trans u
  obtain l | l := le_or_gt (τ z) E
  · exact ⟨_, .zero (by positivity), by simpa, fun z i => by linarith [(ge (u i).1).1]⟩
  have zone : V ⊆ Z := fun y j => ⟨(u j).2, fun t m => (wall t m).resolve_left (fun h => l.not_ge (top (u i).1 E₀.le fun k => by linarith [G₂ z (u i).1 (walls k) t m (h z i)])) y j⟩
  have := (le (u i).1).not.1 (sub_lt_self (τ z) E₀).not_ge
  push Not at this
  obtain ⟨-, k, n, γ, d, touch⟩ := this (by linarith)
  refine ⟨fun z => σ (γ • z) - Ψ z - G z - k * δ, ?_, by linarith, fun z i => by linarith [(ge (u i).1).2 (zone i) k n γ d]⟩
  replace d := pow_subset_pow_right one n d
  specialize toric A S W _ c₀ zone (cell.subset w)
  exact ((psh _ (small _ (smul_mem_smul d m) (γ • V) (forall_mem_image.2 fun z i => close z i γ d)) (a.smul γ)
    (forall_mem_image.2 fun z i => ⟨smul_mem_smul d (u i).1, (inv (u i).1 γ).2 (zone i)⟩)).smul.add
      (((Harmonic.const (-(k * δ))).sub (toric Ψ hΨ)).sub (toric G (hG A S))) (lt_two_mul_self E₀)).congr fun _ _ => by ring

end Vertex
end SteinbergForms.Leaf
