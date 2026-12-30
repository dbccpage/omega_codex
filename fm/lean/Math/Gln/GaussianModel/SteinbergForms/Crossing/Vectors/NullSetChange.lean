import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.Pushforward
import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.PairingLimit
import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.MiddleFibre
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Main
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.SeparatedLabels

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filling Filter Canonical Canonical.Model Canonical.Model.Const

variable [SteinbergRankThree.Datum] {k K Ω : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor K] [ValuedField K] [HasRationals K] {n : ℕ} [n.AtLeastTwo] {G : DimGroup} {Y : Fibre n K}
set_option linter.unusedSectionVars false

namespace Sections.Mapping
variable {μ : Mapping G Y}

variable (K) in
theorem exists_power : ∃ W : ValuedPow (hyperfilter ℕ) 1 K, SteinbergRankThree.Limit.Scaled W :=
  (Filling.exists_isScaled (𝒰 := hyperfilter ℕ) (K := K)).imp fun _ h => h.out

theorem hasLines {c : SitedFieldEmbedding k K} {D} (good : Canonical.Model.Good c D) (points : HasPoints D) (const : μ.var.const ≤ D) (all : μ.var.frames = μ.V.frames) {x}
    (dense : ∃ᶠ y in μ.V.generic, ∃ g : G, g • x = y) (flags : μ.T.Flags) (dim : G.m + 1 = n) (wide : ∀ j, ¬μ.φ.Collapses j)
    (atom : ∀ Φ : Cover.Framed Y μ.V μ.φ.pt, ∀ m > 0, ∃ g > 0, Φ.kernels.Atom g m) : Labels.HasLines Y μ.V μ.φ.pt dim := by
  obtain ⟨W, v⟩ := exists_power K
  obtain ⟨_, forms⟩ := μ.var.exists_isForms Nat.hyperfilter_le_atTop
  obtain ⟨ρ, Φ, onto, -, inv⟩ := μ.φ.exists_framed μ.ergodic flags dim all dense wide forms
  obtain ⟨τ, s, pos, eq⟩ := Φ.diagonal
  let σ : PairedFactors.Scales := ⟨fun k => (s (τ⁻¹ k))⁻¹, τ⁻¹, fun _ => inv_pos.2 (pos _)⟩
  have width (w : Width) : Φ.width (Filling.Divisor.deg (σ.div w : Filling.Divisor n)) = w := funext fun k => by simp [eq, PairedFactors.Scales.div, σ, (pos k).ne']
  have e (w : Width) (p : w.Pos) : (σ.div w : Filling.Divisor n).Ample ∧ _ := ⟨fun k => by simpa only [PairedFactors.Scales.div, Divisor.deg_std] using mul_pos (σ.pos k) (p _), width w⟩
  have h := μ.contains good points const
  exact ⟨Φ, σ, width, ((Const.plain (𝒮 := ∅) (L := Ultra.ultra Y v) (c := h) (Φ := Φ) (dim := dim) (scale := e) (all := all) (flat := μ.φ.flat forms all dense h Φ (atom Φ))
    (flags := flags) (onto := onto) (inv := inv)).pure.at (p := ()) ⟨_, Φ.packs dim e⟩ fun l => (l.2 ()).2).wide (Φ.packs dim e)⟩

def _root_.SteinbergForms.Filling.Gauge.Action.congrSidesAE {Z Z' S A parts} (a : Gauge.Action Y Z S A parts) (h : Z =ᶠ[Y.gauss.mean.ae] Z') : Gauge.Action Y Z' S A parts :=
  { a with low m := (a.low m).imp fun _ => .imp_right fun l => (l.and h).mono fun _ k => by simpa only [k.2] using k.1 }

def Over.Pairing.congrSidesAE [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {V : Variety Ω G P} {F : V.Ground} {o : μ.Over F} {𝒰 e Z q} [∀ c, NeZero (q c)] {D x}
    (p : o.Pairing 𝒰 e Z q D x) {Z' : Bool → _} (h : ∀ c, Z c =ᶠ[Y.gauss.mean.ae] Z' c) : o.Pairing 𝒰 e Z' q D x :=
  ⟨fun c => ⟨(p.A c).scheme, (p.A c).cut, (p.A c).action.congrSidesAE (h c), (p.A c).countable, (p.A c).nonempty, fun S s l =>
    let ⟨g, F, long⟩ := (p.A c).hasCut S s l; ⟨⟨g.toBase, g.toAction.congrSidesAE (h c)⟩, F, long⟩⟩,
      p.ℓ, p.room, p.three, p.wide, p.long, p.π, p.countableNonfixed, p.fix, p.away, p.apart, p.R, p.big, p.z, p.two, p.tendsto⟩

theorem degree_eq (μ : Mapping G Y) : μ.framed.degree * G.vol 1 = Y.unit * (Filling.Divisor.std n (μ.Φ 1)).volume := by
  simpa [Y.rk_frame, show μ.framed.width (μ.Φ 1) = (1 : Width) by simpa using μ.width_add (D := 0) 1 0, mul_comm] using
    (μ.framed.rk_frame (D := .std n (μ.Φ 1)) (by simpa [Filling.Divisor.Ample, -Fin.forall_fin_two] using μ.pos ·)).symm

end Sections.Mapping

namespace Canonical.Mapping
variable {Φ Γ : Type} [Group Φ] [TopologicalSpace Φ] [Group Γ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn] [IsRich Fn] {𝓕 : Functions G Φ E Fn} {𝓜 : 𝓕.Framed}
  [𝓜.S.Generating] [𝓜.S.Smooth] {T : Y.Toric Γ} {W} (f : Canonical.Mapping 𝓜 T W) (dense : ∃ᶠ x in 𝓜.S.generic, ∃ g : G, g • 𝓜.v.pt = x) (dim : G.m + 1 = n)
  (atom : ∀ F : Cover.Framed Y (𝓜.variety f.σ) (f.φ.mapped f.σ).pt, ∀ m > 0, ∃ g > 0, F.kernels.Atom g m) {c : SitedFieldEmbedding k K} {D : SubField K}

theorem pt_move (u) : ∀ᶠ y in Y.gauss.mean.ae, f.sections.φ.pt (T.move u y) = (f.φ.act u)⁻¹ • f.sections.φ.pt y := (f.φ.mapped f.σ).ae_move (f.φ.mapped f.σ).chow.le u

include dense dim atom

theorem hasMonomials : Crossing.Diagonal.Pure f.sections :=
  have : (𝓜.variety f.σ).Smooth := (𝓜.like f.σ).smooth
  ⟨⊤, (f.φ.mapped f.σ).hasMonomials (k₀ := ValuedField.Data.const) (Variety.Var.exists_isForms _ Nat.hyperfilter_le_atTop).choose_spec rfl (𝓜.dense_inr f.σ f.σ dense)
    ⟨⟨Cover.Rational.split_top _, fun _ => trivial⟩, le_top, fun _ _ _ => trivial⟩ f.ergodic f.flags dim f.wide atom⟩

variable (good : Canonical.Model.Good c D) (points : HasPoints D) (const : f.j.range ≤ D)
include good points const

theorem lined : Labels.Lined f.φ f.σ dim := Sections.Mapping.hasLines (μ := f.sections) good points const rfl (𝓜.dense_inr f.σ f.σ dense) f.flags dim f.wide atom

theorem hasModels [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {V : Variety Ω G P} {F : V.Ground} (o : f.sections.Over F) {U : ValuedPow (hyperfilter ℕ) 1 K}
    (v : SteinbergRankThree.Limit.Scaled U) {S q Z} [NeZero q] {A : Sections.Acting S q Y Z} (has : Y.HasScheme Z q) (plain : A.IsPlain)
    (sep : ∀ p, ∃ B, f.Separates B ∧ ∀ᶠ y in Y.gauss.mean.ae, Z y = p ↔ y ∈ B) : o.HasModels D.incl U A :=
  o.hasModels v has plain good points const rfl (𝓜.dense_inr f.σ f.σ dense) f.flags dim f.wide atom sep

end Canonical.Mapping
end SteinbergForms
