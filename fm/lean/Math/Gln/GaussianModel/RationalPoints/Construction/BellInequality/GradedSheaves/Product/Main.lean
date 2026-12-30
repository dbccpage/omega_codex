import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Product.Limit
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Product.Comap
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Defs
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Comparison.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U U₁ U₂ I ι : Type} [Finite ι]
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [AddCommGroup U₁] [Module ℝ U₁] [ShiftRightModule c.spectrum U₁]
  [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule c.spectrum U₂] [FiniteDimensional ℝ U] [FiniteDimensional ℝ U₁] [FiniteDimensional ℝ U₂]
  {U' : Type} [AddCommGroup U'] [Module ℝ U'] [ShiftRightModule c.spectrum U'] [FiniteDimensional ℝ U'] {k : Type} [Field k] [Module k L.M] [Scalars k L] {𝒰 : Ultrafilter I}
  {K K₂ : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K₂] [Module k K₂.M] [Linear k K₂] {W₀ W₁ W' : Stages c U₁ I} {W₂ : Stages c U₂ I} {W : Stages c U I}

structure Marked.Times (S : W.Marked k 𝒰) (R : W₁.Marked k 𝒰) (F₂ : FlatSheaf k U₂ K₂) (f₁ : ShiftEquivariantMap U U₁) (f₂ : ShiftEquivariantMap U U₂) where
  l : Emb R.lin S.lin
  r : Emb K₂ S.lin
  isProduct : S.sheaf.IsProduct R.sheaf F₂ f₁ f₂ l r
  label : S.label = R.label.image l

variable [c.Equipped k] [Unbounded (𝒰 : Filter I)] {Λ₂ : W₂.Limit 𝒰 k K₂} {F₂ : FlatSheaf k U₂ K₂}

theorem Cofactor.exists_times (M : W₂.Cofactor U U₁) (e : W₁.sites = M.first) (R : W₁.Marked k 𝒰) {φ : W₁.Frame} {B B₂} (flat : φ.Flat 𝒰 B)
    (flat₂ : M.frame.Flat 𝒰 B₂) (G₂ : Λ₂.Gives F₂) :
    ∃ (S : (M.lex e φ).Marked k 𝒰) (t : S.Times R F₂ M.f₁ M.f₂), S.chern = (fun n j => R.chern n j.1) ∧ M.Multiplies R.limit Λ₂ S.limit t.l t.r := by
  obtain ⟨K, _, _, _, _, Λ, F, G⟩ := ((M.isPlain W₁ e).flattens ⟨_, _, flat⟩ ⟨_, _, flat₂⟩).exists_sheaf k (Curve.Equipped.swaps k)
  obtain ⟨l, r, p, a, b⟩ := (M.toProd W₁ e).exists_isProduct G R.gives G₂
  obtain ⟨Λ, G, m⟩ := M.exists_limit e φ (M.isPlain W₁ e) rfl G a b
  exact ⟨⟨K, Λ, F, G, _, _, m.labels R.labels⟩, ⟨l, r, p, rfl⟩, rfl, m⟩

theorem Link.exists_prod [Complete K] {R₀ : W₀.Marked k 𝒰} {R₁ : W₁.Marked k 𝒰} {R' : W'.Marked k 𝒰} {x₁ v₁ e} (A : Link R₀ R₁ x₁ v₁ e) (B : Regrading R₁ R')
    (framed : A.Framed 𝒰) (framed' : B.Framed A.toDegeneration 𝒰) {f₁ f₂} {p : W.Prod W' W₂ f₁ f₂} (plain : p.Plain) (flat₂ : W₂.Flattens 𝒰)
    {Λ : W.Limit 𝒰 k K} {F} (G : Λ.Gives F) (G₂ : Λ₂.Gives F₂) {l r} (a : R'.limit.Factors Λ 1 p.fst l) (b : Λ₂.Factors Λ 1 p.snd r)
    {s : ShiftEquivariantMap U' U} (onto : Function.Surjective s) {x v} (hx : f₁ (s x) = x₁) (hv : f₁ (s v) = v₁) :
    ∃ (V₀ V₁ V' : Stages c U' I) (S₀ : V₀.Marked k 𝒰) (S₁ : V₁.Marked k 𝒰) (Λ' : V'.Limit 𝒰 k K) (G' : _) (g : _) (labels : _) (A' : Link S₀ S₁ x v e)
      (B' : Regrading S₁ ⟨K, Λ', F.comap s, G', g, R'.label.image l, labels⟩)
      (t₀ : S₀.Times R₀ F₂ (f₁.comp s) (f₂.comp s)) (t₁ : S₁.Times R₁ F₂ (f₁.comp s) (f₂.comp s)), ∀ (ι : Type) [Finite ι],
        ((∀ X : R₀.lin.Sub ι, A'.spec (t₀.l X) = t₁.l (A.spec X)) ∧ ∀ T : K₂.Sub ι, A'.spec (t₀.r T) = t₁.r T) ∧
        (∀ X : R₁.lin.Sub ι, B'.spec (t₁.l X) = l (B.spec X)) ∧ ∀ T : K₂.Sub ι, B'.spec (t₁.r T) = r T := by
  subst hx hv
  obtain ⟨⟨i₀, _, flat₀⟩, i₁, _, flat₁⟩ := framed
  obtain ⟨i', _, flat'⟩ := framed'
  obtain ⟨φ, _, flat₂⟩ := flat₂
  let M : W₂.Cofactor U' U₁ := ⟨φ, f₁.comp s, f₂.comp s, W'.sites, W.sites, W.countable, p.disjoint, p.left, p.right⟩
  have e₁ : W₁.sites = M.first := B.sites.symm
  obtain ⟨S₀, t₀, c₀, m₀⟩ := M.exists_times (A.sites.trans e₁) R₀ flat₀ flat₂ G₂
  obtain ⟨S₁, t₁, c₁, m₁⟩ := M.exists_times e₁ R₁ flat₁ flat₂ G₂
  obtain ⟨Λ', G', m'⟩ := M.exists_limit rfl (W'.frame _ _ i') (p := p.rearrange s) plain rfl (G.rearrange onto) a b
  obtain ⟨ψ, -, u⟩ := (M.degeneration e₁ A.1 i₀ i₁).exists_gr S₀.limit S₁.limit
  obtain ⟨χ, -, w⟩ := (M.refinement e₁ B.1 i₁ i').exists_spec S₁.limit Λ'
  exact ⟨_, _, _, S₀, S₁, Λ', G', _, m'.labels R'.labels,
    ⟨M.degeneration e₁ A.1 i₀ i₁, ⟨_, ((M.isPlain W₀ (A.sites.trans e₁)).flat flat₀ flat₂).isFlat⟩, ⟨_, ((M.isPlain W₁ e₁).flat flat₁ flat₂).isFlat⟩,
      c₀ ▸ M.centred _ _ A.centred₀ Λ₂.tendsto_size, c₁ ▸ M.centred _ _ A.centred Λ₂.tendsto_size, ψ, (u ·)⟩,
    ⟨M.refinement e₁ B.1 i₁ i', ⟨_, ((M.isPlain W' rfl).flat flat' flat₂).isFlat⟩, fun n j => c₁ ▸ B.chern n j.1, t₁.label ▸ B.law, χ, (w ·)⟩, t₀, t₁, fun ι _ =>
    ⟨m₀.commute m₁ A.to_gr (u ·) fun t d => M.degeneration_le e₁ t d A.1 i₀ i₁, m₁.commute m' B.to_gr (w ·) fun t d => M.refinement_le e₁ t d B.1 i₁ i'⟩⟩

end GaussianFoundations.Points.Construction.Flat.Stages
