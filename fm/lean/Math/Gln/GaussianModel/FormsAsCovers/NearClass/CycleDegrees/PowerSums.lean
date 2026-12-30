import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.StructureSheafCrossing

namespace FormsAsCovers.Near.Number

open Filter Tests Tests.Space Tests.Global Tests.Global.StructureSheafExamples Tests.Box Grand Grand.Limit NumberField IsDedekindDomain RamanujanBound.Statement
open FormsAsCovers.Graph (graph band step PairPlaces pair leg Realises Joined tropical)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open FormsAsCovers.Near.Cross (IsProfile Counts)

noncomputable def wide (σ : ℝ) : ContDiffBump σ := ⟨1 / 10, 1 / 5, by norm_num, by norm_num⟩

noncomputable def narrow (σ : ℝ) : ContDiffBump σ := ⟨1 / 20, 1 / 10, by norm_num, by norm_num⟩

theorem bump_near {σ t : ℝ} (b : ContDiffBump σ) (ne : b t ≠ 0) : |t - σ| ≤ b.rOut := (not_le.1 (mt b.zero_of_le_dist ne)).le

theorem isProfile_bump {σ : ℝ} (b : ContDiffBump σ) (l : b.rOut ≤ 1 / 5) : IsProfile b σ := ⟨b.contDiff, fun _ ne => (bump_near b ne).trans l⟩

theorem isProfile_shift {ψ : ℝ → ℝ} {σ : ℝ} (r : IsProfile ψ σ) (s : ℝ) : IsProfile (fun t => ψ (t + s)) (σ - s) :=
  ⟨r.smooth.comp (by fun_prop), fun t ne => by rw [sub_sub_eq_add_sub]; exact r.near _ ne⟩

theorem exists_total {m : ℕ → ℝ} (nn : ∀ l, 0 ≤ m l) {l} (pos : 0 < m l) : ∃ I > 0, ∀ c x : ℝ, HasSum (fun l => c * m l) x → x = c * I := by
  by_cases s : Summable m
  · exact ⟨_, s.tsum_pos nn l pos, fun c _ h => h.unique (s.hasSum.mul_left c)⟩
  refine ⟨1, one_pos, fun c x h => ?_⟩
  obtain rfl : c = 0 := by_contra fun ne => s ((summable_mul_left_iff ne).1 h.summable)
  simp only [zero_mul] at h ⊢
  exact h.unique hasSum_zero

variable {n N j : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [FormsAsCovers.Graph.IsGauss (Fld n)] {P : Type} [PairPlaces n P]
  {v : HeightOneSpectrum (𝓞 (Fld n))} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {ψ ψ' : ℝ → ℝ} {σ : ℝ}

structure IsTrue {S : Set P} {T : Sheaves S} (χ : T.Ob → ℝ) (v : HeightOneSpectrum (𝓞 (Fld n))) {z Ω : S → ℝ} (W : S → ℝ) (O : T.Formal z) (F : T.Formal Ω) :
    Prop where
  complexes : IsComplexes (2 * frank n - 1) T χ
  sheaf : IsStructure χ v O
  fibre : T.LiesOn z (O.cone z)
  liesOn : F.In (T.LiesOn (W ⊓ z))
  cone : F.cone z = T.cone W (O.cone z)

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {J : Joined L n} (h : Realises P J.numbers (tropical n))
  (K : Charts {p : P | (pair p).chain.z = 0} (fun p => (pair p).chain) (fun p => graph (pair p).det) N)

include h K

theorem of_formally (two : 2 ≤ frank n) (good : (N : 𝓞 (Fld n)) ∉ v.asIdeal) (pos : j ≠ 0) (near : IsProfile ψ σ) (mem : ∀ t, ψ t ∈ Set.Icc 0 1)
    (far : IsProfile ψ' (σ - j * step v)) (mem' : ∀ t, ψ' t ∈ Set.Icc 0 1) :
    letI S := {p : P | (pair p).chain.z = 0}
    letI W := strict N S (fun p => (pair p).chain) (fun p => (pair p).det) ψ
    letI B (p : S) := band (pair p.1).det ψ'
    letI z := fibre S (fun p => (pair p).chain) v
    W ≠ 0 → ∀ {R} {Q : Sheaves S → Prop}, (space S).Formally z (z + B) W R → (∀ᶠ T in (space S).rich, Q T) →
      ∃ (T : Sheaves S) (χ : _) (O : T.Formal z) (F : T.Formal (z + B)), Q T ∧ IsTrue χ v W O F ∧ R T F := by
  intro ne R Q formal q
  let S := {p : P | (pair p).chain.z = 0}
  let B (p : S) := band (pair p.1).det ψ'
  let z := fibre S (fun p => (pair p).chain) v
  have A := Near.Cross.atPrime (S := S) (fun _ => id) (fun p _ => h.mem p) good
  obtain ⟨_, -, G⟩ := A.isGood
  have fin (p m) := (A.finite p m).2
  have pz : 0 ≤ z := G.nonneg
  have pB : 0 ≤ B := fun _ => tsum_nonneg fun t => mul_nonneg (FormsAsCovers.Graph.graph_nonneg ..) (mem' t).1
  have big : Tests.Below z (z + B) := ⟨1, zero_le_one, fun p => by simpa [abs_of_nonneg (pz p)] using pB p⟩
  have := formal.of_complete
    (mem_div G.flat.1) (strict_concave K.units A.dets fin near.smooth near.compact).1 (add_mem (mem_div G.flat.1) (band_mem_div A.dets fin far.smooth far.compact).1)
    (fun _ => le_max_right ..) ne (add_nonneg pz pB) big 2 fun p (l : 0 < z p) => by
      change min (max _ 0) (z p + B p) ≤ (2 : ℕ) * z p
      by_contra! lt
      have key {ψ σ} (near : IsProfile ψ σ) (mem : ∀ t, ψ t ∈ Set.Icc 0 1) (lt : z p < band (pair p.1).det ψ) :
          ∃ t, |t - σ| ≤ 1 / 5 ∧ Real.exp (-t) * ((pair p.1).chain.fieldMirror.zFin v * FormsAsCovers.Graph.step v) = z p :=
        (Box.exists_band_le_graph near mem (l.trans lt).ne').imp fun t k => ⟨k.1, (A.mass ((l.trans lt).trans_le k.2).ne').2 ((min_le_left ..).trans_lt (lt.trans_le k.2))⟩
      obtain ⟨x, y⟩ := lt_min_iff.1 lt
      push_cast at x y
      obtain ⟨t, a, e⟩ := key near mem (by linarith [(lt_max_iff.1 x).resolve_right (by linarith), (pair p.1).chain.fibreWeight_nonneg N])
      obtain ⟨t', b, e'⟩ := key far mem' (show z p < B p by linarith)
      have := Real.exp_injective (mul_right_cancel₀ (right_ne_zero_of_mul (e.trans_ne l.ne')) (e.trans e'.symm))
      linarith [abs_le.1 a, abs_le.1 b, Real.log_two_gt_d9, G.two.trans (le_mul_of_one_le_left FormsAsCovers.Graph.GraphBandOrders.step_pos.le (Nat.one_le_cast_iff_ne_zero.2 pos))]
  obtain ⟨T, χ, real, ⟨q, k, d⟩, O, o⟩ := exists_structure h two v (q.and (this.and (eventually_div (mem_div G.flat.1))))
  obtain ⟨F, on, e, k⟩ := k O o.complete
  exact ⟨T, χ, O, F, q, ⟨real, o, O.liesOn ⟨d, pz⟩ ⟨1, zero_le_one, fun p => (abs_of_nonneg (pz p)).trans_le (one_mul _).ge⟩, on, e⟩, k⟩

theorem exists_number (three : 3 ≤ frank n) (tame : IsTame N φ) (cusp : IsCuspForm φ) (ne : φ ≠ 0) :
    ∃ (σ I : ℝ), I ≠ 0 ∧ ∀ (v : HeightOneSpectrum (𝓞 (Fld n))) (α : Fin (frank n) → ℂ) (j : ℕ), (N : 𝓞 (Fld n)) ∉ v.asIdeal → HasSatake v φ α → j ≠ 0 →
      letI S := {p : P | (pair p).chain.z = 0}
      letI W := strict N S (fun p => (pair p).chain) (fun p => (pair p).det) (wide σ)
      letI B (p : S) := band (pair p.1).det fun t => wide σ (t + j * step v)
      letI z := fibre S (fun p => (pair p).chain) v
      ∀ Q : Sheaves S → Prop, (∀ᶠ T in (space S).rich, Q T) → ∃ (T : Sheaves S) (χ : _) (O : T.Formal z) (F : T.Formal (z + B)), Q T ∧ IsTrue χ v W O F ∧
        ∑ c ∈ {1, Complex.I}, F.signed B (T.act (T.todd W) (K.net.test T (weight N φ fun t => c * narrow σ (t + j * step v)) (W ⊓ z)
          (K.net.test T (weight N φ fun t => c * narrow σ t) (W ⊓ z) χ))) = I * step v * √v.asIdeal.absNorm ^ ((frank n - 1) * j) * (∑ i, α i ^ j).re := by
  obtain ⟨g, ne⟩ := Function.ne_iff.1 ne
  obtain ⟨σ, e⟩ : ∃ σ, -RamanujanBound.Change.detPos g = σ := ⟨_, rfl⟩
  have near := isProfile_bump (wide σ) le_rfl
  have r := isProfile_bump (narrow σ) (by norm_num [narrow])
  have mem (t) : wide σ t ∈ Set.Icc 0 1 := ⟨(wide σ).nonneg, (wide σ).le_one⟩
  let ρ (t) := wide σ t * (narrow σ t * wide σ t * narrow σ t)
  have lip : LocallyLipschitz ρ := ((near.smooth.mul ((r.smooth.mul near.smooth).mul r.smooth)).of_le (by simp)).locallyLipschitz
  have compact : HasCompactSupport ρ := near.compact.mul_right
  have nn (t) : 0 ≤ ρ t := mul_nonneg (mem t).1 (mul_nonneg (mul_nonneg (narrow σ).nonneg (mem t).1) (narrow σ).nonneg)
  have sq := Cross.smooth_square K tame lip compact
  obtain ⟨l, pos⟩ := Cross.exists_square_pos K (fun _ => id) _ (Cross.hasNumbers_joined h (by omega)) tame lip compact nn ne (by
    simp [e, ρ, ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (ContDiffBump.rIn_pos _).le)])
  have nonempty := strict_ne_zero h K near pos.ne' sq fun z o =>
    (wide σ).one_of_mem_closedBall (bump_near (narrow σ) (right_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul o))))
  obtain ⟨I, big, total⟩ := exists_total (Cross.mass_nonneg K (fun _ => id) sq fun z => mul_nonneg (nn _) (Complex.normSq_nonneg _)) pos
  refine ⟨σ, Cross.factor (frank n - 1) * I / fdeg n, div_ne_zero (mul_ne_zero (Cross.factor_ne _) big.ne') (Nat.cast_ne_zero.2 (NeZero.ne _)),
    fun v α j good satake power Q q => ?_⟩
  have far := isProfile_shift near (j * step v)
  have pz (p : P) : 0 ≤ (pair p).chain.zFin v * step v := mul_nonneg ((pair p).chain.zFin_nonneg v) FormsAsCovers.Graph.GraphBandOrders.step_pos.le
  have pB (p : P) : 0 ≤ band (pair p).det fun t => wide σ (t + j * step v) := tsum_nonneg fun t => mul_nonneg (FormsAsCovers.Graph.graph_nonneg ..) (mem _).1
  obtain ⟨T, χ, O, F, q, t, k⟩ := of_formally h K (by omega) good power near mem far (fun _ => mem _) nonempty
    (Cross.crossing_number K (fun _ => .rfl) (fun p _ => h.mem p) three good tame cusp satake power near mem far r (isProfile_shift r _) _
      ⟨1, zero_le_one, fun p => (abs_of_nonneg (pz p)).trans_le ((le_add_of_nonneg_right (pB p)).trans (one_mul _).ge)⟩
      ⟨1, zero_le_one, fun p => (abs_of_nonneg (pB p)).trans_le ((le_add_of_nonneg_left (pz p)).trans (one_mul _).ge)⟩) q
  have := k t.liesOn 1 χ _ _ _ 1 (t.complexes.isTest _) (Cross.restricts_todd_of_cone_eq t.fibre t.cone) t.sheaf.counts
  simp only [sub_add_cancel] at this
  exact ⟨T, χ, O, F, q, t, (total _ _ this).trans (by ring)⟩

end FormsAsCovers.Near.Number
