import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Absorption.LocalConstants
import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.FlowNearlyConstant
import Gln.GaussianModel.SteinbergForms.Frames.RationalTowers.Main

namespace SteinbergForms.Functions.Family

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Variety.Var
open SteinbergRankThree.Pads (Weight Mild tower over_of_full exists_off sys_top_mul)

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} (R : 𝓕.Family) {δ ε r : ℝ} {𝒯 : Set (Fn.Sub Unit)} {t : Width}

def HasPads : Prop := ∃ n : ℕ, ∀ᶠ r : ℕ in atTop, ∀ t : Width, t.Pos → ∀ δ > 0, ∀ᶠ ψ in G.plateau t, ∀ᶠ β in G.thin,
  ∀ (K : ℕ) {ι : Type} [Finite ι] (A : ι → Fn.Sub Unit) (U : Set Site), U.Countable → (∀ j, On U (A j) ∧ 0 < exc ⊤ (A j)) →
    ∃ᶠ s : ℝ in atTop, ∃ (B C : Fn.Sub Unit) (V V' : Set Site), V.Countable ∧ V'.Countable ∧ Disjoint U V ∧ Disjoint (U ∪ V) V' ∧
      On V B ∧ On V' C ∧ 0 < exc ⊤ B ∧ 0 < exc ⊤ C ∧ (∀ j, R.Keeps ψ δ V' (A j ⊔ B) C) ∧ ∀ i,
        (R.v i).Has (9 * 2⁻¹ ^ r) (s • (R.τ i).scale) ((R.τ i).app β) (sys ⊤ (R.emb i B)) ∧ (R.v i).Spread δ δ (s • (R.τ i).scale) (sys ⊤ (R.emb i C)) ∧
          ∀ k ∈ Icc r K, (R.v i).Spread (2 / k) (k ^ n) (s • (R.τ i).scale) (sys ⊤ (R.emb i B))

theorem exists_ent_mul_le (k : SubField Fn) (p : 0 < r) (e : 0 < ε) : ∃ δ > 0, ∀ (W : Weight k ⊤) {A}, W.field A → r ≤ exc ⊤ A → W A A ≤ δ →
    ∀ M ∈ FullSys Fn, W.ent (sys ⊤ A * M) ≤ W.ent M + ε := by
  obtain ⟨n, l⟩ := exists_nat_one_div_lt (half_pos (mul_pos e p))
  refine ⟨ε * r / 2 / (n + 1), by positivity, fun W A a b c M m => ?_⟩
  have q := p.trans_le b
  have n1 : (1 : ℝ) ≤ n + 1 := by simp
  have h := mul_le_mul c (Real.log_le_self (zero_le_one.trans n1)) (Real.log_nonneg n1) (by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at h
  grw [W.ent_mul_le (W.le a) a q m le_rfl n1, div_one, div_one, h, l, b, Real.log_one]
  exact le_of_eq (by field_simp; ring)

theorem eventually_spread {ρ : 𝓕.Realisation} (rates : ρ.HasRates 𝒯) {F} (f : F ∈ 𝓕.tame 𝒯) (p : t.Pos) (d : 0 < δ) :
    ∀ᶠ s : ℝ in atTop, ρ.v.Spread δ δ (s • t) (push ρ.emb F) := by
  obtain ⟨C, h⟩ := f.slim ρ rates
  replace h := h _ (le_max_right δ⁻¹ 2) 1 one_pos
  simp only [level_one] at h
  filter_upwards [eventually_all.2 fun j => ((tendsto_id.atTop_mul_const (p j)).const_mul_atTop d).eventually_ge_atTop (1 * max δ⁻¹ 2 ^ C)] with s l
  exact ⟨_, h.mono (inv_le_of_inv_le₀ d le_sup_left) le_rfl, l⟩

variable [IsRich E] (rates : ∀ i, (R.ρ i).HasRates 𝒯)
include rates

theorem plateau_pad {N} (n : N ∈ 𝓕.tame 𝒯) (f) (p : t.Pos) (d : 0 < δ) : ∀ᶠ ψ in G.plateau t, ∀ F ∈ 𝓕.tame 𝒯, ∀ᶠ w : ℝ in atTop, ∀ I,
    ∃ Y : FullSys Fn, (∀ i, (R.v i).Spread δ δ (w • (R.τ i).scale) (push (R.emb i) Y)) ∧ ∀ {X A C U}, X ∣ tower (𝓕.level N) w I f * F → sys ⊤ A = X →
      sys ⊤ C = Y → U.Countable → On Uᶜ A → On U C → R.Keeps ψ δ U A C := by
  have mono (W : Weight 𝓕.const.range ⊤) (X Y : FullSys Fn) : X ∣ Y → W.ent X ≤ W.ent Y := by
    rintro ⟨Z, rfl⟩; exact mul_comm Z X ▸ ent_le_mul W Z.2 X.2
  have ent (W : Weight 𝓕.const.range ⊤) : 𝓕.IsEntropy (W.ent ·.1) := fun X M _ _ => W.ent_mul_le_hull X.2 M.2
  obtain ⟨ε, e, loc⟩ := R.exists_local d
  obtain ⟨W₀, global⟩ := 𝓕.exists_global
  obtain ⟨c, mild⟩ := n.1
  obtain ⟨g, pad⟩ := exists_narrow_pad (FullSys Fn) c f e
  obtain ⟨T, narrow⟩ := (eventually_all.2 fun i => (n.slim _ (rates i)).tower_narrow g (half_pos d) (mul_pos (half_pos d) (R.τ i).scale_pos.least)).exists
  obtain ⟨θ, pos, pad⟩ := pad T
  obtain ⟨B, -, r, eq⟩ := N.2
  obtain ⟨κ, pos, still⟩ := exists_ent_mul_le 𝓕.const.range r pos
  filter_upwards [R.plateau_cells p, R.plateau_weight_le B pos p] with ψ cells small F x
  obtain ⟨c', mild'⟩ := x.1
  have mild' (W : Weight 𝓕.const.range ⊤) : Mild (W.ent ·.1) c' F := level_one (𝓕 := 𝓕) F ▸ mild' _ (ent W) _
  obtain ⟨L, pad⟩ := pad (Z := 𝓕.level N) (mono cells.weight) (fun _ => mild _ (ent W₀) _) (fun _ => mild _ (ent _) _) (mild' W₀) (mild' _) (by
    filter_upwards [small] with w l Y
    rw [Submonoid.coe_mul, coe_conj, ← eq, push_sys, Lax.map_top]
    exact still cells.weight trivial (excess_top_embedding ..).ge l _ Y.2)
  filter_upwards [pad, eventually_gt_atTop 0, eventually_all.2 fun i => eventually_spread (rates i) (pow_mem x L) (R.τ i).scale_pos (half_pos d)]
    with w pad pos foot I
  obtain ⟨V, Y, dvd, h, k⟩ := pad I
  refine ⟨Y, fun i => ?_, fun {X A C U} dvd a c u oA oC => ?_⟩
  · obtain ⟨a, h, l⟩ := Spread.mul (b := δ / 2) ⟨_, narrow i (I \ T) sdiff_disjoint w pos, fun j => by
      grw [Width.least_le _ j, mul_left_comm]; rfl⟩ (foot i)
    rw [add_halves] at h l
    exact ⟨a, Realisation.within_of_dvd (by simpa [tower] using h) dvd, l⟩
  have ⟨_, _, pA⟩ := Sys.over_sys.1 (a ▸ over_of_full X.2 ⊤)
  have ⟨_, _, pC⟩ := Sys.over_sys.1 (c ▸ over_of_full Y.2 ⊤)
  have dvd := mul_comm X V ▸ mul_dvd_mul_right dvd V
  refine loc cells u oA oC pA pC V.2 ?_ ?_
  · rw [a, ← global _ V.2, ← global _ (mul_mem V.2 X.2)]; exact (mono W₀ _ _ dvd).trans h
  · rw [a, c]; exact (mono _ _ _ (mul_dvd_mul_right dvd Y)).trans k

theorem hasPads (balls : HasBalls G) (k : ∀ i, (R.v i).Corrects) : R.HasPads := by
  obtain ⟨N, tameN, wide⟩ := exists_wide R.τ rates balls k
  obtain ⟨n, poly⟩ := (eventually_all.2 fun i => (tameN.slim _ (rates i)).tower_poly).exists
  use n + 1
  filter_upwards [wide, eventually_forall_ge_atTop.2 ((eventually_all.2 poly).and ((eventually_ge_atTop 1).and (eventually_all.2 fun i => eventually_all.2 fun j =>
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (((R.τ i).scale j)⁻¹ + 1))))] with r wide poly t pt δ p
  obtain ⟨ε, e, small⟩ := ((Continuous.tendsto' (f := fun x : ℝ => (3 + x) * x) (by fun_prop) 0 0 (by simp)).eventually_le_const p).exists_gt
  have less : ε ≤ δ := by nlinarith
  filter_upwards [R.plateau_cells pt, R.plateau_pad rates tameN ((.C r + .X) ^ 2) pt e] with ψ cells pad
  filter_upwards [wide] with β ⟨F, tameF, has⟩ K ι _ A U u hA
  have := Fintype.ofFinite ι; have := 𝓕.isRich_field
  choose A' _ near X x eq using fun i => (rates R.nonempty.some).exists_tame balls (hA i).2 e
  choose U' u' _ on using fun i => Sys.exists_sites ⊤ (A' i)
  have grow := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))
  refine grow.frequently (Eventually.frequently ?_)
  filter_upwards [grow.eventually (pad (F * ∏ i, X i) (mul_mem tameF (prod_mem fun i _ => x i))), grow.eventually <| eventually_all.2 fun i =>
    (Icc r K).eventually_all.2 fun k m => eventually_spread (rates i) tameF (R.τ i).scale_pos (inv_pos.2 (Nat.cast_pos.2 (poly k (mem_Icc.1 m).1).2.1))]
    with J pad foot
  obtain ⟨Y, narrow, keeps⟩ := pad (range (J + 1))
  have pos : (0 : ℝ) < 2 ^ J := by positivity
  have degB i (k : ℕ) (m : k ∈ Icc r K) : (R.v i).Spread (2 / k) (k ^ (n + 1)) ((2 ^ J : ℝ) • (R.τ i).scale)
      (push (R.emb i) ↑(tower (𝓕.level N) (2 ^ J) (range (J + 1)) ((.C r + .X) ^ 2) * F)) := by
    obtain ⟨h, one, l⟩ := poly k (mem_Icc.1 m).1
    obtain ⟨a, w, le⟩ := foot i k m
    replace one : (1 : ℝ) ≤ k := mod_cast one
    have h := ((h i r (mem_Icc.1 m).1 (range (J + 1)) _ pos).mul w).mono (δ := 2 / k) (le_of_eq (by ring)) le_rfl
    refine ⟨2 ^ J * k ^ n + a, by simpa [tower] using h, fun j => ?_⟩
    have := (R.τ i).scale_pos j
    specialize le j
    rw [Pi.smul_apply, smul_eq_mul] at le ⊢
    grw [le, (inv_le_one_of_one_le₀ one).trans (one_le_pow₀ (n := n) one), _root_.pow_succ, ← mul_le_mul_of_nonneg_left (l i j) (by positivity)]
    exact le_of_eq (by field)
  replace has i := has i J 1 one_pos
  simp only [one_mul, level_one, Cell.real_one_smul] at has
  simp only [← mul_assoc _ F] at keeps
  generalize tower _ _ _ _ * F = Z at degB has keeps
  have u := u.union (Set.countable_iUnion u')
  obtain ⟨B, V, cV, off, -, oB, pB, eB⟩ := exists_off Z.2 u
  obtain ⟨C, V', cV', off', -, oC, pC, eC⟩ := exists_off Y.2 (u.union cV)
  simp only [← eB, ← eC, push_sys, Lax.map_top] at has degB narrow
  refine ⟨B, C, V, V', cV, cV', off.mono_left le_sup_left, off'.mono_left (sup_le_sup_right le_sup_left _), oB, oC, pB, pC, fun i => ?_,
    fun i => ⟨has i, (narrow i).mono ((R.τ i).scale_pos.smul pos) less less, degB i⟩⟩
  have o : On (U ∪ ⋃ i, U' i) (A i) := On.inl (hA i).1
  have o' : On (U ∪ ⋃ i, U' i) (A' i) := On.inr (On.mono (on i) (Set.subset_iUnion ..))
  have both := Class.sup _ (On.inl o') (On.inr oB)
  have oB' := On.mono oB off.subset_compl_left
  exact (keeps (mul_dvd_mul_left Z (dvd_prod_of_mem X (mem_univ i))) (by rw [← sys_top_mul o' oB', eq, eB, mul_comm]; rfl) eC cV'
    (On.mono both off'.subset_compl_right) oC).near cells (Class.sup _ (On.inl o) (On.inr oB)) both (On.mono oC off'.subset_compl_left)
      (SteinbergRankThree.Pads.dist_sup_le (near i) o o' oB') e.le small

end SteinbergForms.Functions.Family
