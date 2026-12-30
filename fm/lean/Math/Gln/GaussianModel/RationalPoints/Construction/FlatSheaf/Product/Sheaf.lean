import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.Slopes
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.StagesAndLimit

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages
open Lin.Sub Filter Topology Product MeasureTheory SlopeLawConvolution
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U U₁ U₂ I ι κ : Type} [Finite ι] [Finite κ]
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [AddCommGroup U₁] [Module ℝ U₁] [ShiftRightModule c.spectrum U₁]
  [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule c.spectrum U₂] {f₁ : ShiftEquivariantMap U U₁} {f₂ : ShiftEquivariantMap U U₂}
  {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.spectrum.Growth]
  {W : Stages c U I} {W₁ : Stages c U₁ I} {W₂ : Stages c U₂ I} {𝒰 : Ultrafilter I} {K K₁ K₂ : Lin} [Ranked K] [Module k K.M] [Linear k K]
  [Ranked K₁] [Module k K₁.M] [Linear k K₁] [Ranked K₂] [Module k K₂.M] [Linear k K₂] {Λ : W.Limit 𝒰 k K} {Λ₁ : W₁.Limit 𝒰 k K₁} {Λ₂ : W₂.Limit 𝒰 k K₂}
  {F : FlatSheaf k U K} {F₁ : FlatSheaf k U₁ K₁} {F₂ : FlatSheaf k U₂ K₂}

namespace Limit.Factors
variable {g h : Equiv.Perm Site} {π : ∀ n, (W n).J → (W₁ n).J} {φ φ' : Emb K₁ K} (a : Λ₁.Factors Λ g π φ)
include a

theorem congr (e : ∀ s ∈ W₁.sites, g s = h s) : Λ₁.Factors Λ h π φ := fun _ _ _ _ t => (a t).of_eq fun n j => by rw [On.congr (t.has.on ..) e]

theorem unique (b : Λ₁.Factors Λ g π φ') (Y : K₁.Sub ι) : φ Y = φ' Y := let ⟨_, t⟩ := Λ₁.exists_to Y; (a t).unique (b t)

theorem comp {ρ ψ χ} (b : Λ.Factors Λ₂ h ρ ψ) (d : Λ₁.Factors Λ₂ (h * g) (fun n j => π n (ρ n j)) χ) (l : ∀ n j, (W₂ n j).hi ≤ perm h (W n (ρ n j)).hi)
    (Y : K₁.Sub ι) : ψ (φ Y) = χ Y := by
  obtain ⟨X, t⟩ := Λ₁.exists_to Y
  refine (eq_of_le_of_rk_le ((d t).le (b (a t)) fun n j => sup_le_sup_right (le_inf ?_ inf_le_right) _) (by simp)).symm
  rw [perm_mul, Hom.map_sup, Hom.map_inf, Lax.map_pow]
  exact le_sup_of_le_left (inf_le_inf_left _ (pow_mono (l n j)))

end Limit.Factors

private theorem isSubbundlePair_eval {x} {Y' Y : K.Sub ι} (a : F.Fin x Y') (b : F.Fin x Y) (l : Y' ≤ Y) : IsSubbundlePair (F.ev x Y') (F.ev x Y) :=
  ⟨(F.view x).bdl a, (F.view x).bdl b, PHom.mono _ a b l⟩

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ U₁] [FiniteDimensional ℝ U₂]

theorem Limit.Gives.slopesTo (G : Λ.Gives F) {X' X : W.Family ι} {x} (a : W.Fin X') (b : W.Fin X) (u : W.Best 𝒰 X' x) (v : W.Best 𝒰 X x) (l : X' ≤ X) :
    W.SlopesTo 𝒰 x X' X (F.slopes x (Λ.lim X') (Λ.lim X)) := by
  have s := Λ.to_lim a.1; have t := Λ.to_lim b.1
  have f := G.fin_of_best s a u; have g := G.fin_of_best t b v
  have q := isSubbundlePair_eval f g (s.le t l)
  have e := a.slopeLaw_spec b l x
  refine ⟨a, b, l, fun n => (e n).1, ⟨inferInstanceAs (IsFiniteMeasure (slopes ..)), integrable_slopes q⟩, ?_, fun r => ?_, fun r => ?_⟩
  · rw [FlatSheaf.slopes, GaussianFoundations.slopes_univ q, PartialRankEmbedding.rk_eq _ f, PartialRankEmbedding.rk_eq _ g]; exact (t.tendsto_rk.sub s.tendsto_rk).congr fun n => (e n).2.1.symm
  · exact ((G.tendsto_h0 s t a b u v l r).congr fun n => ((e n).2.2 r).1.symm).mono_right (congrArg 𝓝 (h0_eq_integral q r)).le
  · exact ((G.tendsto_h1 s t a b u v l r).congr fun n => ((e n).2.2 r).2.symm).mono_right (congrArg 𝓝 (h1_eq_integral q r)).le

namespace Prod
variable (p : W.Prod W₁ W₂ f₁ f₂) (G : Λ.Gives F) (G₁ : Λ₁.Gives F₁) (G₂ : Λ₂.Gives F₂)
include G₁ G₂

theorem best {X : W₁.Family ι} {Y : W₂.Family κ} {x} (a : W₁.Fin X) (b : W₂.Fin Y) (u : W₁.Best 𝒰 X (f₁ x)) (v : W₂.Best 𝒰 Y (f₂ x)) : W.Best 𝒰 (p.tens X Y) x :=
  p.best_tens (G₁.slopesTo W₁.fin_bot a G₁.1.best_bot u fun n j => (a.has n j).2) (G₁.slopesTo a W₁.fin_top u G₁.1.best_top fun n j => (a.has n j).3)
    (G₁.slopesTo W₁.fin_bot W₁.fin_top G₁.1.best_bot G₁.1.best_top fun n j => (W₁ n j).bot_le_top)
    (G₂.slopesTo W₂.fin_bot b G₂.1.best_bot v fun n j => (b.has n j).2) (G₂.slopesTo b W₂.fin_top v G₂.1.best_top fun n j => (b.has n j).3)

include G

theorem isProduct {l : Emb K₁ K} {r : Emb K₂ K} [l.KeepsScalars k] [r.KeepsScalars k] (a : Λ₁.Factors Λ 1 p.fst l) (b : Λ₂.Factors Λ 1 p.snd r) :
    F.IsProduct F₁ F₂ f₁ f₂ l r := by
  have fin {ι κ : Type} [Finite ι] [Finite κ] {A : K₁.Sub ι} {B : K₂.Sub κ} {x} (f : F₁.Fin (f₁ x) A) (g : F₂.Fin (f₂ x) B) : F.Fin x ((l A).tens (r B)) :=
    let ⟨_, s, f, u⟩ := G₁.exists_best_at f; let ⟨_, t, g, v⟩ := G₂.exists_best_at g
    G.fin_of_best (p.to_tens a b s t) (p.fin_tens f g) (p.best G₁ G₂ f g u v)
  refine ⟨‹_›, ‹_›, p.rk_tens a b, fun f => ?_, fun f => ?_, fun f' f m g' g n => ?_⟩
  · convert Class.comap (f := .pull (·.1)) _ (fin (κ := Unit) f (Class.top _)); ext; simp
  · convert Class.comap (f := .pull (·.2)) _ (fin (ι := Unit) (Class.top _) f); ext; simp
  have q := isSubbundlePair_eval (Class.sup _ (fin f' g) (fin f g')) (fin f g) (sup_le (tens_mono (l.mono m) le_rfl) (tens_mono le_rfl (r.mono n)))
  obtain ⟨X', X, s', s, f', f, u', u, m⟩ := G₁.exists_best_pair ⟨f', f, m⟩
  obtain ⟨Y', Y, t', t, g', g, v', v, n⟩ := G₂.exists_best_pair ⟨g', g, n⟩
  have d := G₁.slopesTo f' f u' u m
  have e := G₂.slopesTo g' g v' v n
  rw [s.lim_eq, s'.lim_eq] at d; rw [t.lim_eq, t'.lim_eq] at e
  obtain ⟨_, i⟩ := d.out.law.conv e.out.law
  exact slopes_eq q i fun w => tendsto_nhds_unique (G.tendsto_h0 ((p.to_tens a b s' t).sup (p.to_tens a b s t')) (p.to_tens a b s t)
    ((p.fin_tens f' g).sup (p.fin_tens f g')) (p.fin_tens f g) (p.best_sup d e (p.best G₁ G₂ f g u v) (p.best G₁ G₂ f' g u' v) (p.best G₁ G₂ f g' u v'))
    (p.best G₁ G₂ f g u v) (sup_le (p.tens_le m le_rfl) (p.tens_le le_rfl n)) w) (p.tendsto_h0 d e w)

theorem exists_isProduct : ∃ l r, F.IsProduct F₁ F₂ f₁ f₂ l r ∧ Λ₁.Factors Λ 1 p.fst l ∧ Λ₂.Factors Λ 1 p.snd r :=
  let ⟨l, _, a⟩ := p.exists_emb Λ Λ₁ Λ₂.tendsto_size; let ⟨r, _, b⟩ := p.symm.exists_emb Λ Λ₂ Λ₁.tendsto_size
  ⟨l, r, p.isProduct G G₁ G₂ a b, a, b⟩

end Prod
end GaussianFoundations.Points.Construction.Flat.Stages
