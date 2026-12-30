import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.ParameterFractions

noncomputable section
namespace FormsAsCovers.Summit.Closed
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass QuaternionForms Grand Grand.Variety FormsAsCovers.Powers Filter Topology
open Grand.Volume (Exact Rep sp)
open Grand.Toric (points)
open OpHom (ofFEmb)
open Submodule (span)
open scoped Pointwise Grand.Volume

variable {L : Lin} [World L] [Arith L] {F : CoverField L} (𝓜 : F.Moderate) {𝓣 : F.Two} {d : ℕ} {P : Type} [FormsAsCovers.Graph.Meets d P] {W : Counted P} {ε : ℝ}
include 𝓜

theorem uniform_countableGroundSets (e : 0 < ε) : ∃ C : ℝ, ∀ H : W.Holds 𝓣, ∀ᶠ A in W.models, ∀ n (m : ∀ j, H.half j ∈ (A.piece n).V), ∀ s > 0, ∃ b, ∀ {Y S}, IsInCountableFamilyOrbit F S → Rep F.sqConsts Y S → 1 ∈ S →
    F.sqSizes.Size Y s → ∃ (g : 𝔖) (X : ℕ → Sys F.Sq) (V : ℕ → _), (∀ T > 0, F.sqSizes.Within late X T b) ∧ (∀ n, Rep F.sqConsts (X n) (V n)) ∧ 1 ≤ V ∧
      Tendsto (fun i => H.hom '' V i) late ((A.piece n).chart.variety.sections ((C * s) • bothPoles H m)) ∧ ∀ᶠ i in late, Divides F.sqConsts ε (g • S) (V i) (V i) := by
  obtain ⟨δ, δ0, all⟩ := exists_below (𝓜.sqFactor 𝓣) isPolytope_halves (fun _ => by unfold halves; positivity) (one_pos.trans_eq (vol_halves 𝓜 𝓣).symm) e
  choose b all using all
  have := (countable_stock F).to_subtype
  choose X V within rep one below div using fun p : {p : ℤ × stock F // ∃ Y, Rep F.sqConsts Y p.2 ∧ 1 ∈ p.2.1 ∧ F.sqSizes.Size Y (2 ^ p.1 * δ)} =>
    all p.1.1 p.2.choose_spec.1 p.2.choose_spec.2.1 p.2.choose_spec.2.2
  refine ⟨2 / δ, fun H => (eventually_countable_forall.2 fun p => eventually_below 𝓜 H (by positivity) (below p)).mono fun A lim n m s s0 => ?_⟩
  obtain ⟨a, lo, hi⟩ := exists_mem_Ico_zpow (div_pos s0 δ0) one_lt_two
  refine ⟨b (a + 1), ?_⟩
  rintro Y _ ⟨S, mem, g, rfl⟩ r unit size
  let p : {p : ℤ × stock F // ∃ Y, Rep F.sqConsts Y p.2 ∧ 1 ∈ p.2.1 ∧ F.sqSizes.Size Y (2 ^ p.1 * δ)} :=
    ⟨(a + 1, ⟨S, mem⟩), Y, by simpa using r.copy g⁻¹, by simpa using Finset.inv_smul_mem_iff.2 unit, size.mono ((div_le_iff₀ δ0).1 hi.le)⟩
  refine ⟨g⁻¹, X p, V p, within p, rep p, one p, (lim p n m).mono_right (Pads.sections_mono _ fun G =>
    mul_le_mul_of_nonneg_right ?_ (by unfold bothPoles; positivity)), by simpa using div p⟩
  simp only [p]; push_cast; rw [zpow_add_one₀ two_ne_zero]; linear_combination 2 * lo

theorem uniform_ratio [IsCover F] (e : 0 < ε) : ∃ C : ℝ, ∀ H : W.Holds 𝓣, ∀ᶠ A in W.models, ∀ (Y : A.model.Over) n (m : ∀ j, H.half j ∈ (A.piece n).V), ∀ s > 0,
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {σ : SitedFieldEmbedding F.Sq Ω} (h : IsGeneric k σ) {J : Type} [Countable J] {𝒮 : Ultrafilter J}
      [Unbounded (𝒮 : Filter J)] {x : J → Op Ω}, (∀ᶠ j in 𝒮, Spanned k σ s ![x j]) → ∀ U : Set Site, U.Countable → ∃ (V : J → Finset (Op F.Sq)) (a b : J → Op Ω),
      Tendsto (fun j => Y.change.hom '' (H.hom '' V j)) 𝒮 ((Y.variety n).sections ((C * s) • bothPoles H m)) ∧
      (∀ c ∈ [a, b], h.seqs 𝒮 (ultraproductOpHom 𝒮 c).graph ∧ ∀ᶠ j in 𝒮, ∃ g : 𝔖, g • c j ∈ span (Op k.lin)ᵐᵒᵖ (ofFEmb σ '' V j)) ∧
      ∀ᶠ j in 𝒮, IsUnit (b j) ∧ Lies Uᶜ (b j) ∧ ‖x j * b j - a j‖ ≤ ε := by
  refine (uniform_countableGroundSets (W := W) (𝓣 := 𝓣) 𝓜 e).imp fun C all H => (all H).mono fun A all Y n m s s0 Ω _ _ _ k _ σ h J _ 𝒮 _ x spanned U cU => ?_
  obtain ⟨β, all⟩ := all n m s s0
  have copy {S : Finset (Op F.Sq)} {x} (g : 𝔖) (m : x ∈ span (Op k.lin)ᵐᵒᵖ (ofFEmb σ '' S)) : g • x ∈ span (Op k.lin)ᵐᵒᵖ (ofFEmb σ '' ↑(g • S)) := by
    refine Submodule.span_mono ?_ (map_mem_span (MulSemiringAction.toRingHom _ (Op k.lin) g) (DistribSMul.toAddMonoidHom _ g) (by simp) m)
    rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
    exact ⟨g • s, Finset.smul_mem_smul_finset m, map_smul ..⟩
  let 𝓖 : Filter (Set W.F) := (A.piece n).chart.variety.sections ((C * s) • bothPoles H m)
  have : 𝓖.IsCountablyGenerated := (fun (X : Pads W.K (A.piece n).V) D => (inferInstance : (X.sections D).IsCountablyGenerated)) _ _
  obtain ⟨p, lim⟩ := Free.exists_tendsto (l := 𝒮.1) (α := fun _ => Sys F.Sq × Finset (Op F.Sq) × Op Ω × Op Ω)
    (ℓ := 𝓖 ×ˢ (⨅ T : ℕ, 𝓟 {X | F.sqSizes.tilt X (T + 1) ≤ β}) ×ˢ 𝓟 {q : Prop | q})
    (fun j p => (H.hom '' p.2.1, p.1, Rep F.sqConsts p.1 p.2.1 ∧ 1 ∈ p.2.1 ∧ (∀ c ∈ [p.2.2.1, p.2.2.2], ∃ g : 𝔖, g • c ∈ span (Op k.lin)ᵐᵒᵖ (ofFEmb σ '' p.2.1)) ∧
      IsUnit p.2.2.2 ∧ Lies Uᶜ p.2.2.2 ∧ ‖x j * p.2.2.2 - p.2.2.1‖ ≤ ε)) fun O o => spanned.mono fun j ⟨Z, S, stock, size, r, one, mem⟩ => by
    obtain ⟨g, X, V, within, rep, unit, sec, div⟩ := all stock.1 r one size
    obtain ⟨i, good, div⟩ := ((sec.prodMk (((tendsto_iInf.2 fun T : ℕ => tendsto_principal.2 (Eventually.mono (within (T + 1) (by positivity)) fun _ => And.right)) :
      Tendsto X _ (⨅ T : ℕ, 𝓟 {X | F.sqSizes.tilt X (T + 1) ≤ β})).prodMk (tendsto_principal.2 (.of_forall fun _ => trivial) :
      Tendsto (fun _ => True) _ (𝓟 {q : Prop | q})))).eventually_mem o |>.and div).exists
    obtain ⟨π, a, b, inside, u, apart, near⟩ := div.exists_fraction h (copy (x := x j) g (mem 0))
    obtain ⟨R, R', cR, cR', dis, oR, oR'⟩ := (Op.apart_iff.1 (inv_smul_smul g (x j) ▸ apart.smul g⁻¹)).exists_countable
    obtain ⟨f, fix, far⟩ := GaussianFoundations.exists_copy cR cR' cU dis
    refine ⟨(X i, V i, f • g⁻¹ • a, f • g⁻¹ • b), Set.mem_of_eq_of_mem (congrArg (_, _, ·) (eq_true ⟨rep i, Finset.one_subset.1 (unit i), ?_,
      by simpa [isUnit_iff_rank] using u, ((Op.lies_iff.2 oR').image f).mono far.subset_compl_left, ?_⟩)) good⟩
    · simp only [List.forall_mem_cons] at inside ⊢
      exact ⟨⟨π * g * f⁻¹, by simpa [mul_smul] using inside.1⟩, ⟨π * g * f⁻¹, by simpa [mul_smul] using inside.2.1⟩, by simp⟩
    · dsimp only
      rwa [← (Op.lies_iff.2 oR).fixed fix, ← smul_mul', ← smul_sub, rank_smul, ← inv_smul_smul g (x j), ← smul_mul', ← smul_sub, rank_smul]
  have good := tendsto_principal.1 lim.snd.snd
  have key {c : J → Op Ω} (m : ∀ j, c j ∈ [(p j).2.2.1, (p j).2.2.2]) :
      h.seqs 𝒮 (ultraproductOpHom 𝒮 c).graph ∧ ∀ᶠ j in 𝒮, ∃ g : 𝔖, g • c j ∈ span (Op k.lin)ᵐᵒᵖ (ofFEmb σ '' (p j).2.1) := by
    refine ⟨graph_ultraproductOpHom 𝒮 c ▸ (isBounded 𝒮 (fun _ => h) fun _ => one_pos).mem fun δ q => ?_, good.mono fun j h => h.2.2.1 _ (m j)⟩
    obtain ⟨T, big⟩ := exists_nat_ge (β / δ)
    refine ⟨T + 1, by positivity, ?_⟩
    filter_upwards [good, tendsto_principal.1 (tendsto_iInf.1 lim.snd.fst T)] with j ⟨r, one, mem, _⟩ (low : F.sqSizes.tilt (p j).1 _ ≤ _)
    obtain ⟨g, mem⟩ := mem _ (m j)
    exact ⟨(p j).1, _, by rw [mul_one]; linarith [(div_le_iff₀ q).1 big], r.copy g⁻¹, Finset.mem_smul_finset.2 ⟨1, one, smul_one _⟩, _, copy g⁻¹ mem, by simpa using q.le⟩
  exact ⟨(p · |>.2.1), (p · |>.2.2.1), (p · |>.2.2.2), (((A.piece n).chart.toPadding.change Y.change).tendsto_sections _).comp lim.fst,
    List.forall_mem_cons.2 ⟨key (by simp), List.forall_mem_singleton.2 (key (by simp))⟩, good.mono fun _ h => h.2.2.2⟩

theorem uniform_divides [IsCover F] (e : 0 < ε) : ∃ C ≥ 4, ∀ H : W.Holds 𝓣, ∀ᶠ A in W.models, Prime.Yoneda.Divides H A ε C := by
  obtain ⟨C, all⟩ := uniform_ratio (W := W) (𝓣 := 𝓣) 𝓜 e
  refine ⟨⌈C⌉₊ + 4, le_add_self, fun H => (all H).mono fun A all Y n m s p Ω _ _ _ k _ σ h x small U c => ?_⟩
  obtain ⟨V, a, b, t, k⟩ := all Y n m s (mod_cast p) h small U c
  exact ⟨V, a, b, t.mono_right ((Y.variety n).sections_mono (smul_le_smul_of_nonneg_right (by push_cast; gcongr; linarith [Nat.le_ceil C]) fun _ => by unfold bothPoles; dsimp; positivity)), k⟩

end FormsAsCovers.Summit.Closed
