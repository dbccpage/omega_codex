import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.GradingVariables
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.VariableExchange

noncomputable section
namespace FormsAsCovers.Summit.Transport
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Summit.Line Filter Topology
open Near.Line (pairVal)

variable {P k F E : Type} [Divisors P] {d n n₀ : ℕ} {X : Model P d}

section
variable [OpField k] [OpField F] [Consts k F] [HasPoints k F] [Algebra ℚ k] [AddCommGroup E] [Module ℚ E] (p : Chart k (rational k F ℚ).G (E × ℚ) (d + 1) → ℕ → Prop)

def beforeLine (B : Chart k F E d) (e : ℕ) : Prop := ∀ h : Nonempty (Σ v, Slow (rational k F ℚ) B v), p h.some.2.chart e

theorem exists_beforeLine (h : ∀ B, Rate.IsUniform B.variety → ∃ e, p B e) (B : Chart k F E d) (u : Rate.IsUniform B.variety) : ∃ e, beforeLine p B e := by
  by_cases n : Nonempty (Σ v, Slow (rational k F ℚ) B v)
  exacts [(h _ (n.some.2.isUniform u)).imp fun _ h _ => h, ⟨0, (absurd · n)⟩]

end

abbrev Grading.line (S : Grading X n₀) : Grading X.line n₀ where
  E := S.E
  exp n := (S.exp n).comp (.fst (X.E n) ℚ)
  exp_eq := congrArg (·.comp (.fst (X.E n₀) ℚ)) S.exp_eq
  weight n i := S.weight n i ∘ Function.invFun (emb X.F (rational X.k X.F ℚ).G)
  lift {G} _ (j : (rational X.k X.F ℚ).G →ₒ G) t fix free := by
    let R := rational X.k X.F ℚ
    obtain ⟨T⟩ : Nonempty (Rational X.k X.F S.E) := inferInstance
    obtain ⟨Δ, const, x, base⟩ := S.lift (emb X.F T.G) T.x T.fixed T.independent
    obtain ⟨φ, ψ, a, b, c, e⟩ := (rational X.k X.F ℚ).exists_extend T (.same Δ fun a => (const a).trans (T.const a)) j t fix free
    replace c s : ψ (emb X.F _ s) = φ (Δ s) := c s
    refine ⟨ψ, fun s : X.k => show ψ (emb X.k R.G s) = j (emb X.k R.G s) from ?_, fun n q => show ψ (monomial R _ q) = j (monomial R _ q) * t (S.exp n q.1) from ?_,
      fun n => (base n).mono fun i h => Set.forall_mem_image.2 fun s m =>
        show ψ (emb X.F R.G s) = j (emb X.F R.G s) * t (S.weight n i (Function.invFun (emb X.F R.G) (emb X.F R.G s))) from ?_⟩
    · simp [R, ← Rational.const, c, const, a]
    · simp [R, monomial, c, e, x, a, b, mul_assoc]
    · simp [R, Function.leftInverse_invFun (OpHom.injective _) _, c, h s m, a, b]

theorem Grading.Companion.line {S : Grading X n₀} (B : S.Companion n) {v} (T : Slow (rational X.k X.F ℚ) B.chart v) : ∃ C : S.line.Companion n, C.chart = T.chart := by
  let R := rational X.k X.F ℚ
  refine ⟨⟨T.chart, AddChar.ext _ _ fun φ => congrArg (R.term φ.2) (DFunLike.congr_fun B.x φ.1), fun {Q} q => (T.vol_eq q).trans ?_,
    B.maps.imp fun m h => ⟨h.1, (X.slow m).tendsto_emb_image_sections.comp h.2⟩, fun φ j => emb X.F R.G (B.unit φ j),
    fun φ => ((X.slow n).tendsto_emb_image_sections.comp (B.narrow φ)).congr fun _ => Set.image_singleton, fun φ => (B.rank φ).congr fun _ => ((emb X.F R.G).rank_map _).symm, fun U u => ?_⟩, rfl⟩
  · classical
    exact tendsto_nhds_unique (T.volume.lim q) <| (X.tendsto_riemann q).congr fun m => congrArg (· / (m : ℝ)) <| tsum_congr fun j =>
      ite_congr rfl (fun h => (X.vol_eq (h.slice q).1).trans (B.vol (h.slice q).1).symm) fun _ => rfl
  classical
  obtain ⟨s, p, h⟩ := T.eventually_narrow u
  obtain ⟨t, q, k⟩ := B.cancel _ h
  refine ⟨_, lt_min p q, k.mono fun i k (Ψ : Finset (X.E n × ℚ)) Φ (l : ∀ ψ ∈ Ψ, ∀ G : Val (X.E n × ℚ), G ψ ≤ min s t * box (X.chart n).H 1 G) => ?_⟩
  obtain ⟨m, grid⟩ := (Ψ.eventually_all.2 fun ψ _ => Near.Line.eventually_grid ψ.2).exists
  refine (k (Ψ.image Prod.fst) Φ (Finset.forall_mem_image.2 fun ψ m G => le_trans (by simpa [box] using l ψ m (pairVal G 0))
    (mul_le_mul_of_nonneg_right (min_le_right s t) ((X.chart n).variety.H_nonneg G)))).mono fun j h => h _ m.factorial_pos _ ?_
  rintro _ ⟨(ψ : X.E n × ℚ), a, _, ⟨b, c, rfl⟩, φ, e, rfl⟩
  have le (υ : ℝ) : ψ.2 * υ ≤ min s t * |υ| := by simpa [box, (X.chart n).polytope.toric.map_zero] using l ψ a (pairVal 0 υ)
  refine R.mem_graded.2 ⟨ψ.2, (mem_mesh m.factorial_pos).2 ⟨mem_grid.2 (grid ψ a), le_trans (abs_le'.2 ⟨by simpa using le 1, by simpa using le (-1)⟩) (min_le_left s t)⟩,
    _, ⟨_, Finset.mem_image_of_mem _ a, b, c, φ, e, rfl⟩, ?_⟩
  change _ = ev (monomial R _ ψ * emb X.F R.G b) *
    od (ev (emb X.F R.G (B.unit (S.exp n ψ.1 + S.weight n i (Function.invFun (emb X.F R.G) (emb X.F R.G b)) + φ) j)) * od (emb X.F R.G (B.unit (-φ) j)))
  simp [monomial, Function.leftInverse_invFun (OpHom.injective _) _, mul_assoc]

theorem HasCompanionCharts.line {p : Chart X.line.k X.line.F (X.line.E n₀) (d + 1) → ℕ → Prop} (h : HasCompanionCharts X n₀ (beforeLine p)) : HasCompanionCharts X.line n₀ p := by
  obtain ⟨S, e, h⟩ := h
  refine ⟨S.line, e, fun n l => ?_⟩
  obtain ⟨B, h⟩ := h n l
  classical
  have v : IsVolume B.chart.variety _ := ⟨fun q => (X.tendsto_riemann q).congr fun m => congrArg (· / (m : ℝ)) <| tsum_congr fun j =>
    ite_congr rfl (fun h => (X.vol_eq (h.slice q).1).trans (B.vol (h.slice q).1).symm) fun _ => rfl, fun q z => by rw [B.vol q, ← X.vol_eq q]; exact (X.isVolume n₀).box q z⟩
  have k := (nonempty_slow (rational X.k X.F ℚ) _ v).map (Sigma.mk _)
  obtain ⟨C, eq⟩ := B.line k.some.2
  exact ⟨C, (congrArg (p · e) eq).mpr (h k)⟩

end FormsAsCovers.Summit.Transport
