import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.GeneratedField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.IntersectionScaling
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.Main
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.GeneratedSubfields

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter FormsAsCovers.Powers FormsAsCovers.Period FormsAsCovers.Cover.Model
open GaussianFoundations.Laurent (Op OpHom)
open Grand.Variety (late)
open FormsAsCovers.Cover.ClassField (sqMap)
open scoped Grand.Volume Pointwise

namespace Source
variable {d d' : ℕ} {W : Source d} {W' : Source d'} {σ : SitedFieldEmbedding W.Ω W'.Ω} {e : W.E →+ W'.E}

theorem small_of_maps (h : Compositum.Maps σ W.𝓚 W'.𝓚 e) : Tendsto (FormsAsCovers.Cover.Model.image σ) W.𝓢.counter.small W'.𝓢.counter.small := by
  have one {A : Finset (Op W.Ω)} (m : 1 ∈ A) : 1 ∈ A.image (OpHom.ofFEmb σ) := Finset.mem_image.2 ⟨1, m, map_one _⟩
  refine W'.𝓢.small_of_tiny (mem_inf_of_left fun Z (o : 1 ≤ Z) n => Finset.one_subset.2 (one (Finset.one_subset.1 (o n)))) fun δ p => ?_
  obtain ⟨η, q, k⟩ : ∃ η > 0, ∀ X, W.𝓚.smallness.Tiny η X → W'.𝓚.smallness.Tiny δ (Count.sysMap σ X) := by
    by_contra! no
    choose X t n using fun i : ℕ => no (1 / (i + 1)) (by positivity)
    obtain ⟨i, k⟩ := Eventually.exists (h.negligible (Z := X) (fun η z => Nat.hyperfilter_le_atTop
      ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z).mono fun i => W.𝓚.smallness.mono (t i))) δ p)
    exact n i k
  exact (W.𝓢.eventually_tiny (W.𝓚.isRow W.R) q).mono fun Z t => t.mono fun i ⟨X, A, rep, mem, sub, t⟩ =>
    ⟨_, _, rep_emb h.const rep, one mem, Finset.coe_subset.2 (Finset.image_subset_image sub), k X t⟩

@[simps] def Hom.ofMaps (h : Compositum.Maps σ W.𝓚 W'.𝓚 e) (inj : Function.Injective e) (const : ∀ A : W'.Ω.Sub (Unit ⊕ Unit), W'.k A → ∃ C, W.k C ∧ σ C = A) :
    W.Hom W' where
  emb := σ
  exp := e
  injective := inj
  const A := ⟨const A, fun ⟨_, m, k⟩ => k ▸ h.const m⟩
  small := small_of_maps h
  mono {ψ a} x := by
    let f : (ℕ → ℕ → Op W.Ω) →* ℕ → ℕ → Op W'.Ω := ((OpHom.ofFEmb σ).toRingHom.toMonoidHom.compLeft ℕ).compLeft ℕ
    have val (a m n) : f a m n = OpHom.ofFEmb σ (a m n) := rfl
    have same {a b} : Vol.Same W.𝓢.counter a b → Vol.Same W'.𝓢.counter (f a) (f b) := by
      rintro ⟨d, ⟨unit, small⟩, rfl⟩
      exact ⟨f d, ⟨unit.map f, ((small_of_maps h).comp small).congr fun m => funext fun n => by
        simp [FormsAsCovers.Cover.Model.image, Volume.single, val, ← Finset.singleton_one]⟩, (map_mul ..).symm⟩
    refine Vol.Agree.trans ⟨⟨x.central.unit.map f, fun g => ?_⟩, same x.same, same x.left, same x.right⟩ (h.mono W'.𝓢 fun j => ⟨_, (W.𝓕 j).isUnits.agrees_rep _, rfl⟩)
    convert same (x.central.copy g) using 1
    exacts [funext₂ fun m n => (map_smul (OpHom.ofFEmb σ) ..).symm, rfl]

theorem Hom.change_comm {a b : ℕ} {U : Source a} {V : Source b} (f : W.Hom U) (f' : U.Hom W') (g : W.Hom V) (g' : V.Hom W')
    (emb : ∀ X : W.Ω.Sub (Unit ⊕ Unit), f'.emb (f.emb X) = g'.emb (g.emb X)) (exp : ∀ ψ, f'.exp (f.exp ψ) = g'.exp (g.exp ψ)) :
    f'.change.hom.comp f.change.hom = g'.change.hom.comp g.change.hom := GaussianFoundations.Laurent.Generates.ext W.scalars.generates <| by
  rintro (x | ψ)
  · simp only [Sum.elim_inl, OpHom.comp_apply, change_emb]
    exact congrArg _ (Op.graph_inj.1 (by simp only [Laurent.graph_ofFEmb, emb]))
  · simp only [Sum.elim_inr, OpHom.comp_apply, change_x, exp]

end Source

variable {L : Lin} [World L] [Arith L] {n u N : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι]

def Total.Ground.cast {G G' : Total.Ground L n} (e : G = G') : SitedFieldEmbedding (host G.x G.y).lin (host G'.x G'.y).lin := e ▸ .id _

def Total.Ground.castPower {G G' : Total.Ground L n} (e : G = G') (u : ℕ) : SitedFieldEmbedding (Square.fibrePowerHost G u).lin (Square.fibrePowerHost G' u).lin := e ▸ .id _

namespace Total.Surface.Hom
open Square (kinds Index expo)
variable {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {S₀ S : Surface L n} (f : S₀.Hom S) {T₀ : Core 𝓖 𝓗 S₀} {T : Core 𝓖 𝓗 S}

theorem onFactor_injective : ∀ j, Function.Injective (f.onFactor 𝓖 𝓗 j)
  | some true | some false => fun _ _ => id
  | none => Function.injective_id.prodMap (Finsupp.mapDomain_injective f.index.injective)

theorem back_exp (ψ) : Total.back 𝓖 𝓗 S (f.exp 𝓖 𝓗 ψ) = f.wide (Total.back 𝓖 𝓗 S₀ ψ) := (map_neg f.wide (_, (Total.parts 𝓖 𝓗 S₀ ψ).2.2.2)).symm

def source (same : T₀.ground = T.ground) : T₀.source.Hom T.source := .ofMaps (σ := Ground.cast same) (e := f.exp 𝓖 𝓗) (by
    obtain ⟨_, _, G, C₀⟩ := T₀
    obtain ⟨_, _, _, C⟩ := T
    cases same
    refine ⟨id, fun _ _ => rfl, fun
      | some true => ⟨some true, _, _, maps_id _, fun _ => rfl, f.exp_single (𝓖 := 𝓖) (𝓗 := 𝓗) (some true)⟩
      | some false => ⟨some false, _, _, maps_id _, fun _ => rfl, f.exp_single (𝓖 := 𝓖) (𝓗 := 𝓗) (some false)⟩
      | none => ⟨none, _, _, f.maps, fun A => Host.ext _ ?_, f.exp_single (𝓖 := 𝓖) (𝓗 := 𝓗) none⟩⟩
    exact ((has 𝓖 𝓗 S₀.moderate S₀.imitates G.x G.y S₀.isUnits S₀.cauchy).incl_emb none A).trans ((toField_sqMap f.le G.B A).symm.trans
      ((has 𝓖 𝓗 S.moderate S.imitates G.x G.y S.isUnits S.cauchy).incl_emb none (sqMap f.le A)).symm))
  (.piMap f.onFactor_injective) <| by
    obtain ⟨_, _, G, C₀⟩ := T₀
    obtain ⟨_, _, _, C⟩ := T
    cases same; exact fun A m => ⟨A, m, rfl⟩

theorem source_emb (same : T₀.ground = T.ground) : (∀ X : Lin.Sub _ ι, (f.source same).emb (T₀.variety.left X) = T.variety.left X) ∧
    ∀ X : Lin.Sub _ ι, (f.source same).emb (T₀.variety.right X) = T.variety.right X := by
  obtain ⟨_, _, G, C₀⟩ := T₀
  obtain ⟨_, _, _, C⟩ := T
  cases same; exact ⟨fun _ => rfl, fun _ => rfl⟩

variable (𝓖 𝓗) in
def expPower (u : ℕ) : (∀ j, (kinds 𝓖 𝓗 S₀ u j).E) →+ ∀ j, (kinds 𝓖 𝓗 S u j).E := .mk' (fun v j => f.onFactor 𝓖 𝓗 j.1 (v j)) fun _ _ => funext fun _ => map_add ..

theorem expPower_single (j : Index u) (ψ) : f.expPower 𝓖 𝓗 u (Pi.single j ψ) = Pi.single j (f.onFactor 𝓖 𝓗 j.1 ψ) :=
  funext (Pi.apply_single (fun j : Index u => f.onFactor 𝓖 𝓗 j.1) (fun _ => map_zero _) j ψ)

theorem expPower_expo_eq_expo_exp (i ψ) : f.expPower 𝓖 𝓗 u (expo 𝓖 𝓗 S₀ i ψ) = expo 𝓖 𝓗 S i (f.exp 𝓖 𝓗 ψ) := by
  rw [← Finset.univ_sum_single ψ]; simp only [map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [Square.copyExponentMap_single, expPower_single, exp_single, Square.copyExponentMap_single]

def power (same : T₀.ground = T.ground) (a : T₀.IsFull) (b : T.IsFull) (e : N = 2 + (u + 1) * (2 * frank n - 2)) : (Square.small a e).Hom (Square.small b e) :=
  .ofMaps (σ := Ground.castPower same u) (e := f.expPower 𝓖 𝓗 u) (by
    obtain ⟨_, _, G, C₀⟩ := T₀
    obtain ⟨_, _, _, C⟩ := T
    cases same
    exact ⟨id, fun _ _ => rfl, fun
      | ⟨some true, c⟩ => ⟨⟨some true, c⟩, _, _, maps_id _, fun _ => rfl, f.expPower_single (𝓖 := 𝓖) (𝓗 := 𝓗) ⟨some true, c⟩⟩
      | ⟨some false, c⟩ => ⟨⟨some false, c⟩, _, _, maps_id _, fun _ => rfl, f.expPower_single (𝓖 := 𝓖) (𝓗 := 𝓗) ⟨some false, c⟩⟩
      | ⟨none, c⟩ => ⟨⟨none, c⟩, _, _, f.maps, fun A => Host.ext _ <| ((Square.has a u).incl_emb ⟨none, c⟩ A).trans <|
        .trans (congrArg (((Square.copies L G.B u).hom (Index.copy ⟨none, c⟩)).emb L ·) (toField_sqMap f.le G.B A).symm) ((Square.has b u).incl_emb ⟨none, c⟩ (sqMap f.le A)).symm,
        f.expPower_single (𝓖 := 𝓖) (𝓗 := 𝓗) ⟨none, c⟩⟩⟩)
  (.piMap fun j : Index u => f.onFactor_injective j.1) <| by
    obtain ⟨_, _, G, C₀⟩ := T₀
    obtain ⟨_, _, _, C⟩ := T
    cases same; exact fun A m => ⟨A, m, rfl⟩

theorem power_emb (same : T₀.ground = T.ground) (a b) (e : N = 2 + (u + 1) * (2 * frank n - 2)) (i) (X : Lin.Sub _ ι) :
    (f.power same a b e).emb ((Square.homSmall a e i).emb X) = (Square.homSmall b e i).emb ((f.source same).emb X) := by
  obtain ⟨_, _, G, C₀⟩ := T₀
  obtain ⟨_, _, _, C⟩ := T
  cases same; rfl

end Total.Surface.Hom
end FormsAsCovers.Summit
