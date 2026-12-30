import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.IndependentPoints.IteratedUltrapowers
import Gln.GaussianModel.RankTwo.Arithmetic.Closure.ClosedFields

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation.Copies
open GaussianFoundations GaussianFoundations.Galois Maass Filter

variable {I : Type} {k E N B : Lin} [Tensor k] [Tensor E] [Tensor N] [Tensor B]

def Movable (κ : SitedFieldEmbedding k E) : Prop := ∀ ⦃I : Type⦄ (𝒱 : Ultrafilter I), ∃ (J : Type) (𝒲 : Ultrafilter J) (_ : Unbounded (𝒲 : Filter J)) (ρ : SitedFieldEmbedding E (FieldUltrapower 𝒲 k)),
  (∀ {ι : Type} [Finite ι] (c : k.Sub ι), ρ (κ c) = udiag _ _ c) ∧
  ∀ {ι : Type} [Finite ι] (X : E.Sub ι) c, rk ((udiag 𝒱 k).upow 𝒲 (ρ X) ⊓ udiag _ _ c) = rk (udiag 𝒱 E X ⊓ κ.upow 𝒱 c)

variable [Complete k] [Complete E] [Complete N] {κ : SitedFieldEmbedding k E}

theorem Movable.galois [IsRich k] [IsRich E] (m : Movable κ) (closed : IsClosure (⊤ : SubField k) ⊤) {f : SitedFieldEmbedding E N} (g : IsGaloisExt f.range ⊤)
    (s : (f.comp κ).range.Swaps ⊤) : Movable (f.comp κ) := fun _ 𝒱 => by
  obtain ⟨J, 𝒲, u, ρ, fix, h⟩ := m 𝒱
  let a := (f.comp κ).upow 𝒱; let b := (udiag 𝒱 N).comp f; let d := (udiag 𝒱 k).upow 𝒲
  obtain ⟨σ, left, right⟩ := exists_sup a b (udiag 𝒲 _) (d.comp ρ) fun X c => (h X c).trans (by rw [← (f.upow 𝒱).rk_eq]; simp [a, b, SitedFieldEmbedding.uprod_comp])
  have rich : (a.range ⊔ b.range).Rich := ⟨a.rich_range.1.mono le_sup_left, (s.upow 𝒱).mono ((SitedFieldEmbedding.range_uprod _).ge.trans le_sup_left) (by simp)⟩
  obtain ⟨Ω, _, _, j, τ, e⟩ := ((g.image (udiag 𝒱 N)).enlarge (f.rich_range.image _) (F := a.range ⊔ b.range)
    (by rintro _ _ _ ⟨_, ⟨X, -, rfl⟩, rfl⟩; exact SubField.sup_right (b.range_self X))).extend rich σ
  let t := τ.after (udiag 𝒱 N) fun _ _ X => SubField.sup_right ⟨X, trivial, rfl⟩
  have old {ι : Type} [Finite ι] (X : E.Sub ι) : t (f X) = j.comp d (ρ X) := (e (SubField.sup_right (b.range_self X))).trans (by rw [right]; rfl)
  have cl : IsClosure (j.comp d).range (j.comp d).range := by simpa [SitedFieldEmbedding.range] using (closed.isClosure_ultrapower rich_top 𝒲).image (j.comp d)
  obtain ⟨ρ', lift⟩ := (j.comp d).exists_lift t fun _ _ X => g.mem_closed f.rich_range (t.toPartialFieldEmb ⊤) cl (SitedFieldEmbedding.rich_range _).1
    (by rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨trivial, _, trivial, (old X).symm⟩) trivial trivial
  refine ⟨J, 𝒲, u, ρ', fun c => (j.comp d).eq_iff.1 ((lift _).trans ((old _).trans (by rw [fix]))), fun X c => ?_⟩
  have x : (a.range ⊔ b.range ⊔ .image (udiag 𝒱 N) ⊤) (udiag 𝒱 N X) := SubField.sup_right ⟨X, trivial, rfl⟩
  have y : (a.range ⊔ b.range) (a c) := SubField.sup_left (a.range_self c)
  rw [← τ.rk_eq (Class.inf _ x (SubField.sup_left y)), τ.map_inf x (SubField.sup_left y), e y, left, ← j.rk_eq, Hom.map_inf]
  exact congrArg (rk <| · ⊓ _) (lift X)

def View (k : SubField E) (φ : ℕ → SitedFieldEmbedding E B) (j : ℕ) : Prop := ∃ (J : Type) (𝒲 : Ultrafilter J) (σ : SitedFieldEmbedding B (FieldUltrapower 𝒲 E)),
  ∀ {ι : Type} [Finite ι] (X : E.Sub ι), σ (φ j X) = udiag _ _ X ∧ ∀ i ≠ j, k.upow 𝒲 (σ (φ i X))

theorem Movable.exists_views (m : Movable κ) (n : ℕ) : ∃ (B : Lin) (_ : Tensor B) (_ : Complete B) (β : SitedFieldEmbedding k B) (φ : ℕ → SitedFieldEmbedding E B),
    (∀ j < n, View κ.range φ j) ∧ (∀ {ι : Type} [Finite ι] i (c : k.Sub ι), φ i (κ c) = β c) ∧
    ∃ (I : Type) (𝒱 : Ultrafilter I) (μ : SitedFieldEmbedding B (FieldUltrapower 𝒱 k)), μ.comp β = udiag _ _ := by
  induction n with
  | zero =>
    obtain ⟨J, 𝒲, -, ρ, fix, -⟩ := m (pure ())
    exact ⟨E, _, ‹_›, κ, fun _ => .id E, by simp, by simp, J, 𝒲, ρ, SitedFieldEmbedding.ext fun _ _ => fix⟩
  | succ n ih =>
    obtain ⟨B, _, _, β, φ, view, const, I, 𝒱, μ, low⟩ := ih
    obtain ⟨J, 𝒲, -, ρ, -, h⟩ := m 𝒱
    have low' {ι : Type} [Finite ι] (c : k.Sub ι) : μ (β c) = udiag _ _ c := low ▸ rfl
    let a := (κ.upow 𝒱).comp μ; let b := udiag 𝒱 E; let P := a.range ⊔ b.range
    obtain ⟨τ, left, right⟩ := exists_sup a b (udiag 𝒲 B) ((β.upow 𝒲).comp ρ) fun X c =>
      .trans (by rw [← (μ.upow 𝒲).rk_eq, ← low]; simp [SitedFieldEmbedding.uprod_comp]) (h X (μ c))
    let a' := a.codRestrict P fun _ _ X => SubField.sup_left (a.range_self X)
    let b' := b.codRestrict P fun _ _ X => SubField.sup_right (b.range_self X)
    obtain ⟨θ, left, right⟩ : ∃ θ : SitedFieldEmbedding P.lin (FieldUltrapower 𝒲 B), (∀ {ι : Type} [Finite ι] (X : B.Sub ι), θ (a' X) = udiag _ _ X) ∧
        ∀ {ι : Type} [Finite ι] (X : E.Sub ι), θ (b' X) = β.upow 𝒲 (ρ X) := ⟨τ.toSitedFieldEmbedding, by simp [a', P, left], by simp [b', P, right]⟩
    refine ⟨P.lin, _, inferInstance, a'.comp β, fun i => if i = n then b' else a'.comp (φ i), fun j l => ?_, fun i c => P.incl.eq_iff.1 ?_,
      _, _, (flat 𝒲 𝒱 k).comp ((μ.upow 𝒲).comp θ), SitedFieldEmbedding.ext (by simp [left, low'])⟩
    · by_cases e : j = n
      · exact ⟨I, 𝒱, P.incl, fun X => ⟨by simp [e, b', b], fun i ne => by simp [e ▸ ne, a', a, ← SitedFieldEmbedding.range_uprod]⟩⟩
      obtain ⟨_, 𝒳, σ, v⟩ := view j (by omega)
      have base : σ.comp β = (κ.upow 𝒳).comp (udiag _ _) := SitedFieldEmbedding.ext fun _ _ c => by simp [← const j, (v _).1]
      refine ⟨_, _, (flat 𝒲 𝒳 E).comp ((σ.upow 𝒲).comp θ), fun X => ⟨by simp [e, left, (v X).1], fun i ne => ?_⟩⟩
      refine (FieldUltraproduct.uprod_flatten (F := fun _ _ => κ.range)).2 (show (κ.range.upow 𝒳).upow 𝒲 (σ.upow 𝒲 (θ _)) from ?_)
      dsimp only; split
      · rw [right, ← SitedFieldEmbedding.comp_apply, ← SitedFieldEmbedding.uprod_comp, base]; simp [← SitedFieldEmbedding.range_uprod, SitedFieldEmbedding.uprod_comp, -SitedFieldEmbedding.uprod_comp_udiag]
      · simpa [left] using (v X).2 i ne
    · dsimp only; split <;> simp [a', b', a, b, const, low']

theorem View.upow {k : SubField E} {φ : ℕ → SitedFieldEmbedding E B} {j} (h : View k φ j) (𝒰 : Ultrafilter I) : View (k.upow 𝒰) (fun i => (φ i).upow 𝒰) j := by
  obtain ⟨J, 𝒱, σ, v⟩ := h
  obtain ⟨𝒲, s, h⟩ := exists_exchange 𝒰 𝒱 E
  refine ⟨_, 𝒲, s.comp (σ.upow 𝒰), fun X => ?_⟩
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  simp only [SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.uprod_ultralimit]
  exact ⟨by simp [← h.1, (v _).1], fun i ne => h.2 k _ (SubField.uprod_ultralimit (.of_forall fun _ => (v _).2 i ne))⟩

end RankTwoForms.Hybrid.EigenvalueCorrelation.Copies
