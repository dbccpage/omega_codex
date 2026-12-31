import Gln.GaussianModel.RankTwo.Descent.Sides.FibreLowerBounds
import Gln.GaussianModel.RankTwo.Descent.Sides.ThreeMultiplicities
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.PetridisInequality

namespace RankTwoForms.Descent.Sides
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Points ValuedField Filter Topology MeasureTheory
open scoped symmDiff
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Quadrics S f)
  {U V : Set Lattices.Lat} {G : Samp K.Res Q.P} {p : ℝ × ℝ} {x x' y q κ a α β δ ε : ℝ} {s : Multiset Member} {T F : Set Site}

theorem exists_part {A C} (e : sys ⊤ A = S.prod s) (a : On T A) (o : On T C) (t : T.Countable) (c : F.Countable) (d : Disjoint F T) :
    ∃ (G : _) (P : Part Q s G), P.A = A ∧ P.C = C ∧ T ⊆ P.T ∧ Disjoint F P.T := by
  obtain ⟨T', b, t, d, l, ob, v, k⟩ := place_values (w := Q.w) (N := ⊤) (A := fnEmb S f A) (L := Q.plain s) (by simpa [← e, ← fnEmb_apply] using Q.evaluates_plain Q.w s)
    (Class.top _) ((fnEmb S f).on a) t c d
  exact ⟨_, ⟨T', t, A, b, C, On.mono a l, ob, On.mono o l, e, v, k, rfl⟩, rfl, rfl, l, d⟩

variable {Q}

theorem Part.fibre (P : Part Q s G) : (Q.plain s).map red = sampledSystem₂ ⊤ fun z => red (P.a z) := by rw [← P.plain, Samp.map_sampled_of_le _ fun _ => le_top, Lax.map_top]
theorem Part.isSub (P : Part Q s G) : G.IsSub ((Q.plain s).map red) := by
  simpa only [P.part, P.fibre] using Samp.isSub_sampled_of_le (A := fun z => red (P.a z)) (le_top (a := P.C))
theorem Part.size (P : Part Q s G) : G.size = rk P.C := by simpa using congrArg Samp.size P.part.symm

theorem exists_part_of_isSub (h : G.IsSub ((Q.plain s).map red)) (c : F.Countable) : ∃ P : Part Q s G, Disjoint F P.T := by
  obtain ⟨N, A, T, t, d, -, a, e⟩ := (S.prod s).exists_off c
  obtain rfl : N = ⊤ := eq_of_le_of_rk_le le_top (by simpa using (congrArg Sys.size e).ge)
  obtain ⟨_, P, -, -, -, d⟩ := exists_part Q e a (Class.top _) t c d
  rw [P.fibre] at h
  obtain ⟨C, -, o, e⟩ := h.exists_off c (Class.top _) fun z => red.on (On.compl (P.on_a z) d)
  obtain ⟨T', l, t, o⟩ := On.exists_countable o
  exact ⟨⟨P.T ∪ T', P.countable.union t, P.A, P.a, C, On.inl P.on_A, fun z => On.inl (P.on_a z), On.inr o, P.sys, P.values, P.plain, e⟩,
    Set.disjoint_union_right.2 ⟨d, Set.subset_compl_iff_disjoint_left.1 l⟩⟩

theorem exists_reaches {Y : Presented K S} {M : Y.Fibre f} (h : M.HasSides Q V (α / (1 + δ)) (β / (1 + δ)) δ) (v : MeasurableSet V) (u : MeasurableSet U)
    (near : volume.real (V ∆ U) ≤ δ) (W : Separator Q U δ) : ∀ᶠ a in atTop, ∀ᶠ p in late, letI s := blocksOf p a 0 + blocksOf p 0 a + W.s
    ∃ (G : Probes Q a p α β δ) (P : Part Q s (G.Γ * G.Γ' * W.G)), Disjoint M.sites P.T ∧ M.Reaches P (a ^ 2) ((S.prod s).rank * a ^ 2 * ((Q.above U).mass - 3 * δ)) := by
  filter_upwards [h] with a h
  filter_upwards [h] with p ⟨T, T', A, A', Γ, Γ', t, t', d, d', oA, oΓ, oA', oΓ', e, e', r, r', k⟩
  obtain ⟨G, P, rfl, rfl, l, d₁⟩ := exists_part Q e oA oΓ t (M.countable.union t') (by sites)
  obtain ⟨G', P', rfl, rfl, l', d₂⟩ := exists_part Q e' oA' oΓ' t' (M.countable.union P.countable) (by sites)
  obtain ⟨P₃, d₃⟩ := exists_part_of_isSub W.sub ((M.countable.union P.countable).union P'.countable)
  rw [Set.union_assoc, inf_assoc] at k
  have both : Disjoint P.T P'.T := by sites
  have re := Presented.Fibre.Fills.reaches (V := P.mul P' both) k (by rw [Part.mul_A]; sites) (by rw [Part.mul_T]; sites)
    (by rw [Part.mul_T]; sites) P₃ (by sites) (by rw [Part.mul_T]; sites) u (sq_nonneg a)
  refine ⟨⟨G, G', P.isSub, P'.isSub, by grw [P.size, r, P.corank, div_div_eq_mul_div]; exact le_of_eq (by ring),
    by grw [P'.size, r', P'.corank, div_div_eq_mul_div]; exact le_of_eq (by ring)⟩, (P.mul P' both).mul P₃ (by rw [Part.mul_T]; sites),
    by simp only [Part.mul_T]; sites,
    fun N N' J R B δ' T c dis r o i t => le_trans ?_ (re c dis r o i t)⟩
  have m : volume.real U - δ ≤ volume.real (U ∩ V) := by
    linarith [measureReal_inter_add_sdiff (μ := volume) (s := U) v, measureReal_mono (μ := volume) (show U \ V ⊆ V ∆ U from Set.subset_union_right)]
  have := Y.pos; have := rank_pos S W.s; have := rank_pos S (blocksOf p a 0 + blocksOf p 0 a)
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_right ?_ (exc_nonneg ..)) _) Y.pos.le
  rw [setIntegral_indicator v, setIntegral_const, smul_eq_mul, Q.mass_above u, S.prod_add (s' := W.s), Sys.rank_mul]
  linear_combination (S.prod (blocksOf p a 0 + blocksOf p 0 a)).rank * a ^ 2 * ((S.prod W.s).rank * m + W.on)

theorem fullSides_of_transport (G : Probes Q a p α β δ) (W : Separator Q U δ) {L L' T : Samp K.Res Q.P} (r : L.HasRank Q.w x) (r' : L'.HasRank Q.w x')
    (t : T.HasRank Q.w y) (flat : Q.Full T y κ .univ p a a (a * a) 1)
    (move : ∀ F r Λ, F.RankLE (Q.above U) r → 0 ≤ r → 0 ≤ Λ → (L * F).hull (Q.above U) Λ ≤ (L' * F).hull (Q.above U) Λ + Λ * (δ * x * r))
    (tr : letI s := blocksOf p a 0 + blocksOf p 0 a + W.s
      (L * T * (Q.plain s).map red).hull Q.w (κ * a ^ 2) + x * y * (S.prod s).rank * (κ * a ^ 2) * (q * ((Q.above U).mass - 4 * δ) - 1 - 3 * δ) ≤
        (L * T * (G.Γ * G.Γ' * W.G)).hull Q.w (κ * a ^ 2))
    (unit : q ∈ Set.Icc (1 - δ) (1 + δ)) (rank : x' ≤ (1 + δ) * x) (big : 1 ≤ δ * a ^ 2) (l : (α + β + α * β) * (14 * δ) ≤ ε) (d1 : δ ≤ 1 / 4)
    (x0 : 0 < x) (x0' : 0 ≤ x') (y0 : 0 ≤ y) (k : 0 < κ) (a0 : 0 < a) (α0 : 0 < α) (β0 : 0 < β) (d : 0 ≤ δ) : Q.FullSides (L' * T) (x' * y) κ U a p α β ε := by
  have := rank_pos S W.s; have := rank_pos S (blocksOf p a 0); have := rank_pos S (blocksOf p 0 a)
  have m1 := mass_le_one Q U
  have plain (s) : ((Q.plain s).map red).HasRank Q.w (S.prod s).rank := .of_forall (by simp [S.rank_prod])
  have split : blocksOf p a a = blocksOf p a 0 + blocksOf p 0 a := by simp [blocksOf, blocks]
  rw [Quadrics.Full, Samp.deficit, ((t.mul (plain _)).restrict _).mean_eq, ← sq, Weight.mass_restrict, Set.preimage_univ, Weight.prob_univ, Weight.IsMean.mass_eq] at flat
  have h₀ := (T * Q.blockFibre p a a).hull_le_of_le (Λ := κ * a ^ 2) (Q.w.restrict_le (Q.plane ⁻¹' .univ))
  have h₁ := (r.mul (plain W.s)).ge.mul_hull_le (Λ := κ * a ^ 2) (T * Q.blockFibre p a a)
  rw [show L * (Q.plain W.s).map red * (T * Q.blockFibre p a a) = L * T * (Q.plain (blocksOf p a 0 + blocksOf p 0 a + W.s)).map red by
    rw [← split, Sample.plain_add, Samp.map_mul, Quadrics.blockFibre]; ac_rfl] at h₁
  have le (w) := (rankLE_of_isSub Q G.sub w).mul (rankLE_of_isSub Q G.sub' w)
  have h₂ := (L * T * (G.Γ * G.Γ') * W.G).hull_le_sum_restrict (Λ := κ * a ^ 2) Q.w (s := .univ) (c := fun b => Q.plane ⁻¹' cond b U Uᶜ) (by simp [em'])
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at h₂
  have h₃ := (L * T * (G.Γ * G.Γ') * W.G).hull_le_mul (Q.above Uᶜ) (κ * a ^ 2)
  conv_rhs at h₃ => rw [mul_comm _ W.G, Samp.rank_mul']
  grw [(((r.mul t).restrict _).le.mul (le (Q.above Uᶜ))).mean_mul_le (f := fun z => W.G.rank z) (by simp), W.off] at h₃
  have h₄ : (Q.above U).mass - 5 * δ ≤ q * ((Q.above U).mass - 4 * δ) := by
    obtain h | h := le_total (Q.above U).mass (4 * δ) <;> nlinarith [unit.1, unit.2, (Q.above U).mass_nonneg]
  simp only [split, S.prod_add, Sys.rank_mul, ← mul_assoc (L * T) _ W.G] at tr flat
  have h₅ := peel (w := Q.above U) (F := L * T * (G.Γ * G.Γ')) (c := 1) (δ := 0) (μ := κ * a ^ 2) (m := (Q.above U).mass - 10 * δ)
    (y := x * y * (S.prod (blocksOf p a 0)).rank * (S.prod (blocksOf p 0 a)).rank) (by
      rw [one_mul]
      linear_combination tr + h₁ + h₂ + h₃ + x * (S.prod W.s).rank * (flat + h₀ + y * κ * (S.prod (blocksOf p a 0)).rank * (S.prod (blocksOf p 0 a)).rank * (big + a ^ 2 * h₄)))
    (by simpa using W.size) (rankLE_of_isSub Q W.sub _) (by linarith)
  have h₆ := move _ _ (κ * a ^ 2) ((t.restrict _).le.mul (le _)) (by positivity) (by positivity)
  rw [← mul_assoc L, ← mul_assoc L'] at h₆
  refine G.fullSides (θ := 12 * δ) (r'.mul t) ?_ (by linarith) (by positivity) k a0 α0 β0 d (by positivity)
  obtain h | h := le_total ((Q.above U).mass - 12 * δ) 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (Samp.hull_nonneg _ _)
  have : x' * ((Q.above U).mass - 12 * δ) ≤ x * ((Q.above U).mass - 11 * δ) := by
    linear_combination ((Q.above U).mass - 12 * δ) * rank + δ * x * (m1 + 12 * d)
  linear_combination h₅ + h₆ + y * (S.prod (blocksOf p a 0)).rank * (S.prod (blocksOf p 0 a)).rank * (κ * a ^ 2) * this

end RankTwoForms.Descent.Sides
