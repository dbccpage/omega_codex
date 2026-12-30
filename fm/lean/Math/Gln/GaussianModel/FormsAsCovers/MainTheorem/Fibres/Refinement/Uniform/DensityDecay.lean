import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Uniform.Growth
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.RoundNorm

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Strong
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Period FormsAsCovers.Close Filter Topology NumberField Fibres
open FormsAsCovers.Summit.Boundary (Clipped IsSolid)
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair IsGauss)
open GaussianFoundations.Ideles (Place DegOne)
open Real (exp log)

variable {n N d : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero d] {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {P Q : Type} [Divisors P] [Divisors Q]
  {lines : List (P → ℝ)} {slow : P → ℝ} {X : Summit.Model P d} {y : ℝ} {ι : ℕ → Type} {Z : ℕ → GaussianFoundations.Flow} {B : ∀ v, Boxes (Fld n) (Z v) (ι v)} {𝒯 : ∀ v, AddSubmonoid (Z v → ℝ)}
  {D : ∀ v, Base (B v) (total P) (𝒯 v)} {δ : ∀ v, ∀ H : (convex P).Convex, (Deg H → ℝ) →ₗ[ℝ] Z v → ℝ} [IsGauss (Fld n)] {pr : Q → Pair n}

set_option maxHeartbeats 1600000 in
theorem hasSmallNormOnCover_all (family : Infinity.True.IsFamily pr) (rank : 2 ≤ frank n) (tame : Cusp.IsTame N φ) [count : ∀ v, Countable (𝒯 v)] {k : List ((P → Q) × ℂ)}
    {Fr : ∀ v, DegOne (Fld n) → Z v} {ρ : Recurrence (Fld n)} {J : ∀ v, ι v} {S π u Ω} {W : (convex P).Convex} (deg : ∀ v, HasDegrees (D v) slow)
    (rule : ∀ v, IsRule N d φ (D v) (k.map (.map (pr ∘ ·) id)) lines (ρ.solutions (Fr v)) (δ v)) (cheb : ∀ v, IsChebotarev (Fr v)) (good : ∀ v, (B v).prime (J v) ∉ S)
    (factors : ∀ v, AreFactors N (D v) pr S k) (shared : ∀ v, (D v).special ((B v).prime (J v)) = Ω) (mem : π ∈ k) (solid : IsSolid X W u (pr ∘ π.1)) :
    HasSmallNormOnCover X W u fun H h => ⋃ v, values (D v) lines slow (δ v) y H h := by
  obtain ⟨G, cG, norm⟩ := exists_norm_at family rank tame
  obtain ⟨⟨q, E, E0, norm⟩, ⟨r, r0, sum⟩, ⟨c, _, costs⟩, ⟨A, A1, grows⟩, ⟨κ, κ0, full⟩, b, b1, rapid⟩ := And.intro (norm d) <| And.intro (exists_summands d) <|
    And.intro (cost_exists_uniform_sheaf_constants d) <| And.intro (exists_one_growth ρ (r := 1 / 64) (by simp) (log 2) y) <| And.intro (exists_full (N := N) (φ := φ) lines X) (isRapid_weightAt (tame_smul tame π.2))
  have special (π m) := shared 0 ▸ (factors 0 π m).2.1.isSpecial (good 0)
  have fin (p) (l : 0 < Ω p) : (pr (π.1 p)).chain.mirror.z = 0 := by
    rw [← shared 0, (factors 0 π mem).2.1.special] at l
    exact (Infinity.Pole.legs_det _).2.symm.trans (by simpa using Graph.GraphBandOrders.sharp_of_pos (pos_of_mul_pos_left (lt_min_iff.1 l).2 Graph.GraphBandOrders.step_pos.le))
  have short (a : ℂ) (s) := isShort_weightAt (n := n) (tame_smul tame a) 1 s
  obtain ⟨G', cG', e, parts⟩ := Boundary.exists_decays d (factors 0 π mem).2.1.family (special π mem) fin b1 rapid fun _ => ⟨_, short ..⟩
  obtain ⟨k₁, k₂, split⟩ := List.append_of_mem mem
  obtain ⟨m, len⟩ : ∃ m, (k₁ ++ k₂).length = m := ⟨_, rfl⟩
  have obeys (v) {F ε R} (j : ℤ) (ε0 : 0 < ε) (one : 1 ≤ R)
      (clip : Clipped Ω F G' d e (fun T => test (pr ∘ π.1) T (weightAt N (π.2 • φ) 1 (j * log 2)) Ω) (ε / (A * 2 ^ (q * m)) ^ j.natAbs)) :
      Obeys N d φ (D v) (k.map (.map (pr ∘ ·) id)) slow (J v) (insert G' ((G ∘ ·.1) '' {π | π ∈ k})) {F} (ρ.solutions (Fr v)) y R
        (ε * (A * R ^ e * (E * R ^ q) ^ m * r * |growth c|)) := fun A' pos => by
    replace grows := grows (cheb v); specialize deg v; specialize factors v; specialize count v
    obtain rfl := shared v
    have two : exp |j * log 2| = 2 ^ j.natAbs := by
      rw [abs_mul, abs_of_pos (Real.log_pos one_lt_two), ← Int.cast_abs, ← Nat.cast_natAbs, Real.exp_nat_mul, Real.exp_log two_pos]
    replace grows {f c} := @grows f c j
    generalize j * log 2 = s at two clip grows
    have all := (eventually_all_finite (l := theories P d) k.finite_toSet).2 fun π i => norm (factors π i).1 (special π i) π.2 s (factors π i).2.2
    simp only [two, show ∀ a s, weightAt N φ a s = weightAt N (a • φ) 1 s from fun a s => funext fun z => by
      simp only [weightAt, Cusp.weight, Cusp.value, Function.extend]; split_ifs <;> congr 1 <;> dsimp <;> ring] at all
    have loc : IsLocal ((D v).special ((B v).prime (J v))) d (factorTestProduct N φ (k₁.map (.map (pr ∘ ·) id)) ((D v).special ((B v).prime (J v))) s) := by
      convert Far.Prime.IsWord.isLocal (d := d) (Z := (D v).special ((B v).prime (J v))) (show Far.Prime.IsWord _ (k₁.map fun x => (pr ∘ x.1, weightAt N (x.2 • φ) 1 s)) from
        List.forall_mem_map.2 fun x m => ⟨special x (by simp [split, m]), _, short ..⟩)
      funext T χ; simp [Far.Prime.word, factorTestProduct, List.foldr_map]
    filter_upwards [all, clip, eventually_true, eventually_theories_of_rich (deg.box_le (J v) pos), (special π mem).comm (short π.2 s) loc, eventually_theories_of_rich (Space.eventually_div ((D v).fibre_div (J v))),
      eventually_countable_forall.2 fun ψ : 𝒯 v => eventually_theories_of_rich ((Space.eventually_div ((D v).band_mem_div ψ.2)).and (Space.eventually_inf ((D v).fibre_div (J v)) ((D v).band_mem_div ψ.2)))] with T all clip true le comm fibre band nef dom a χ M g x σ test thick dens sol light on near
    rw [Set.forall_mem_insert, Set.forall_mem_image] at nef
    have bounded {l} (sub : l ⊆ k) : T.IsTest (T.LiesOn ((D v).special ((B v).prime (J v)))) ((E * (R * 2 ^ j.natAbs) ^ q) ^ l.length * a) (factorTestProduct N φ (l.map (.map (pr ∘ ·) id)) ((D v).special ((B v).prime (J v))) s T χ) := by
      induction l with
      | nil => simpa [factorTestProduct] using test.mono (by simp)
      | cons π l i =>
        obtain ⟨m, sub⟩ := List.cons_subset.1 sub
        exact (all π m R one (nef.2 m) (i sub)).of_le (by rw [List.length_cons, pow_succ', mul_assoc (E * _)])
    obtain ⟨t, small, same⟩ := clip R one nef.1 (bounded (l := k₁ ++ k₂) (by simp [split]))
    have x0 : 0 ≤ x := light.elim fun b l => le_of_multiples (b := b) fun n => by simpa using (T.mass_nonneg _).trans (l n)
    have := test.2
    rw [len] at small
    refine (grows sol (c := ε / (A * 2 ^ (q * m)) ^ j.natAbs * (R ^ e * ((E * (R * 2 ^ j.natAbs) ^ q) ^ m * a)) * r * |growth c| / A' * x) (fun z near => ?_) σ near).trans_eq
      (by simp only [mul_pow, ← pow_mul]; field_simp; ring)
    refine density_le (r := 1 / 32) deg.supply dens.1 (by positivity) (by simp) fun ψ i w => ?_
    have e₁ : T.Eff ((D v).fibre (J v)) := ⟨fibre, (D v).fibre_nonneg (J v)⟩; have e₂ : T.Eff ((D v).band ψ) := ⟨(band ⟨ψ, i⟩).1, (D v).bandFunctionNonneg i⟩
    have box : T.LiesOn ((D v).special ((B v).prime (J v))) ((D v).box T M (J v) ψ) := ((band ⟨ψ, i⟩).2 _ ((thick_liesOn _).cone e₂ (liesOn_cone e₁ M)) (liesOn_cone e₂ _)).of_isBelow ((D v).meet deg.supply (J v) i)
    have eq : factorTestProduct N φ (k.map (.map (pr ∘ ·) id)) ((D v).special ((B v).prime (J v))) s T χ ((D v).box T M (J v) ψ) = t _ := .trans
      (by simpa [split, factorTestProduct] using (comm (bounded (l := k₂) (by simp [split])) _ box).symm) (same _ box ((thick_liesOn F).cone e₂ ((thick_liesOn F).cone e₁ (on F rfl))))
    have : 0 ≤ ∫ y, ψ y := MeasureTheory.integral_nonneg w.1.1
    grw [← dens.eq (J v) trivial ψ i s ⟨w.1, fun z => abs_lt.2 (by constructor <;> linarith only [abs_lt.1 (w.near z), abs_le.1 near])⟩, eq,
      le ψ i (sum true) small le_rfl dom light thick, (costs true).1, ← le_abs_self (growth c)]
    exact le_of_eq (by ring)
  have cover (i : ℕ) := solid.exists_covers (factors 0 π mem).2.1.family (good := fun F => ∃ j : ℤ, Clipped Ω F G' d e
      (fun T => test (pr ∘ π.1) T (weightAt N (π.2 • φ) 1 (j * log 2)) Ω) (1 / (i + 1) / (A * 2 ^ (q * m)) ^ j.natAbs)) (fun ψ ε p => by
    obtain ⟨F, le, k⟩ := parts ψ (A * 2 ^ (q * m)) (one_le_mul_of_one_le_of_one_le A1 (one_le_pow₀ one_le_two)) (min ε (1 / (i + 1))) (by positivity)
    refine ⟨F, fun p => (le p).trans (by grw [min_le_left]; exact (Grand.Limit.majorant_pos p).le), fun i => ?_⟩
    obtain ⟨div, V, m, j, clip⟩ := k i
    exact ⟨div, V, m, j, clip.mono (by simp +contextual [le_of_lt]) (by grw [min_le_right])⟩) (Nat.one_div_pos_of_nat (n := i))
  choose L cover each using cover
  choose! j clip using each
  refine ⟨L, cover, ?_⟩
  filter_upwards [eventually_countable_forall.2 fun v => eventually_countable_forall.2 fun x : ℕ × ℕ => (L x.1).finite_toSet.eventually_all.2 fun F m => full (deg v) (rule v)
    (obeys v (R := x.2 + 1) _ (by positivity) (by simp) (clip x.1 F m)) (by positivity) (by positivity) (forall_eq.2 ((cover _).1 F m).1), polars_mem (Space.mem_div (Y := convex P) cG'),
    k.finite_toSet.eventually_all.2 fun π m => polars_mem (Space.mem_div (Y := convex P) ((factors 0 π m).1 cG))] with H full m₁ m₂ x x0 a a0
  have dom {G} (m : G ∈ Deg H) : ∀ᶠ R : ℕ in atTop, G ∈ Deg H ∧ IsConvex ((R + 1 : ℝ) • x • H.1 - G) :=
    (((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const x0).eventually ((Transport.IsAmple.polar (A := X.self.all.rich H)).eventually ⟨G, m⟩)).mono
      fun R k => ⟨m, by rw [smul_smul]; exact k.2⟩
  obtain ⟨R, d₁, d₂⟩ := ((dom m₁).and (k.finite_toSet.eventually_all.2 fun π m => dom (m₂ π m))).exists
  filter_upwards [((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (A * (R + 1) ^ e * (E * (R + 1) ^ q) ^ m * r * |growth c|)).const_mul κ).eventually_le_const (u := a) (by simpa)]
    with i le F m Y W _ _ _ E h am has thick on τ admits
  obtain ⟨v, admits⟩ := Set.mem_iUnion.1 admits
  exact (full v (i, R) F m _ (Set.forall_mem_insert.2 ⟨d₁, Set.forall_mem_image.2 d₂⟩) am has thick on τ admits).trans (mul_le_mul_of_nonneg_right le (Transport.size_nonneg ..))

end FormsAsCovers.Summit.Strong
