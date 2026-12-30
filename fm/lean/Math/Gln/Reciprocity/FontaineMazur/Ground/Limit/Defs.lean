import Gln.Reciprocity.FontaineMazur.Ground.Defs

noncomputable section

open Filter Topology MetricLattice

namespace FontaineMazurTheory

structure Scales (ι : Type) where
  filter : Ultrafilter ι
  factor : ι → ℝ
  factor_pos : ∀ i, 0 < factor i
  exists_tendsto : ∃ n : ι → ℕ, Tendsto n filter atTop

namespace Scales

variable {ι : Type} (c : Scales ι) {Λ : ι → DepthSpace} {Λ' : DepthSpace}

structure DepthLimit (Λ : ι → DepthSpace) (Λ' : DepthSpace) where
  Lim : (∀ i, Λ i) → Λ' → Prop
  exists_lim : ∀ {δ : ∀ i, Λ i} {C}, (∀ᶠ i in c.filter, ‖δ i‖ ≤ C * c.factor i) → ∃ δ', Lim δ δ'
  exists_family : ∀ δ', ∃ δ, Lim δ δ'
  add : ∀ {δ δ' η η'}, Lim δ δ' → Lim η η' → Lim (fun i => δ i + η i) (δ' + η')
  smul : ∀ {δ δ'} (a : ℝ), Lim δ δ' → Lim (fun i => a • δ i) (a • δ')
  inf : ∀ {δ δ' η η'}, Lim δ δ' → Lim η η' → Lim (fun i => δ i ⊓ η i) (δ' ⊓ η')
  tendsto_size : ∀ {δ δ'}, Lim δ δ' →
    Tendsto (fun i => size (δ i) / c.factor i) c.filter (𝓝 (size δ'))

class IsTame (E : ∀ i, Bundle (Λ i)) : Prop where
  dim_le : ∃ C, ∀ᶠ i in c.filter, (E i).dim ≤ C
  deg_le : ∀ ε > (0 : ℝ), ∃ t : ℝ, ∀ᶠ i in c.filter, ∀ S : (E i).Sub, S.FinDeg →
    S.deg ≤ (t * val S + ε) * c.factor i ∧
    S.deg ≤ (⊤ : (E i).Sub).deg + (t * ((E i).dim - val S) + ε) * c.factor i

theorem isTame_of_isNeutral (E : ∀ i, Bundle (Λ i)) [∀ i, (E i).IsNeutral] {C : ℝ}
    (h : ∀ᶠ i in c.filter, (E i).dim ≤ C) : c.IsTame E :=
  ⟨⟨C, h⟩, fun ε pos => ⟨0, .of_forall fun i S hS => by
    simpa using (Bundle.IsNeutral.deg_nonpos hS).trans (mul_pos pos (c.factor_pos i)).le⟩⟩

instance {Λ : DepthSpace} (E : Bundle Λ) [E.IsNeutral] : c.IsTame fun _ => E :=
  c.isTame_of_isNeutral _ (.of_forall fun _ => le_rfl)

structure BundleLimit (D : c.DepthLimit Λ Λ') (E : ∀ i, Bundle (Λ i)) (E' : Bundle Λ') where
  SubLim : (∀ i, (E i).Sub) → E'.Sub → Prop
  LatLim : (∀ i, (E i).Lat) → E'.Lat → Prop
  bot : SubLim (fun _ => ⊥) ⊥
  top : SubLim (fun _ => ⊤) ⊤
  sup : ∀ {S S' T T'}, SubLim S S' → SubLim T T' → SubLim (fun i => S i ⊔ T i) (S' ⊔ T')
  inf : ∀ {S S' T T'}, SubLim S S' → SubLim T T' → SubLim (fun i => S i ⊓ T i) (S' ⊓ T')
  tendsto_val : ∀ {S S'}, SubLim S S' → Tendsto (fun i => val (S i)) c.filter (𝓝 (val S'))
  exists_family : ∀ S', ∃ S, SubLim S S'
  exists_of_approx : ∀ {S : ∀ i, (E i).Sub},
    (∀ ε > (0 : ℝ), ∃ T T', SubLim T T' ∧ ∀ᶠ i in c.filter, dist (S i) (T i) ≤ ε) → ∃ S', SubLim S S'
  exists_of_degGE : ∀ {S : ∀ i, (E i).Sub} {a}, (∀ᶠ i in c.filter, (S i).DegGE (a * c.factor i)) →
    ∃ S', SubLim S S' ∧ S'.DegGE a
  exists_best : ∀ {S' : E'.Sub}, S'.FinDeg → ∃ S, SubLim S S' ∧ (∀ i, (S i).FinDeg) ∧
    Tendsto (fun i => (S i).deg / c.factor i) c.filter (𝓝 S'.deg)
  lat_o : LatLim (fun i => (E i).o) E'.o
  lat_sup : ∀ {Y Y' Z Z'}, LatLim Y Y' → LatLim Z Z' → LatLim (fun i => Y i ⊔ Z i) (Y' ⊔ Z')
  lat_inf : ∀ {Y Y' Z Z'}, LatLim Y Y' → LatLim Z Z' → LatLim (fun i => Y i ⊓ Z i) (Y' ⊓ Z')
  lat_vadd : ∀ {δ δ' Y Y'}, D.Lim δ δ' → LatLim Y Y' → LatLim (fun i => δ i +ᵥ Y i) (δ' +ᵥ Y')
  lat_cut : ∀ {S S' Y Y' Z Z'}, SubLim S S' → LatLim Y Y' → LatLim Z Z' →
    LatLim (fun i => (S i).cut (Y i) (Z i)) (S'.cut Y' Z')
  lat_tendsto_val : ∀ {Y Y'}, LatLim Y Y' →
    Tendsto (fun i => val (Y i) / c.factor i) c.filter (𝓝 (val Y'))
  lat_congr : ∀ {Y Y'} {Z : ∀ i, (E i).Lat}, LatLim Y Y' →
    Tendsto (fun i => dist (Y i) (Z i) / c.factor i) c.filter (𝓝 0) → LatLim Z Y'
  lat_exists_family : ∀ Y', ∃ Y, LatLim Y Y'
  lat_exists_lim : ∀ {δ δ'} {Y : ∀ i, (E i).Lat}, D.Lim δ δ' →
    (∀ᶠ i in c.filter, (Y i).BoundedBy (δ i)) → ∃ Y', LatLim Y Y'

section

variable {D : c.DepthLimit Λ Λ'} {E F P : ∀ i, Bundle (Λ i)} {E' F' P' : Bundle Λ'}

structure EmbeddingLimit (A : c.BundleLimit D E E') (B : c.BundleLimit D F F')
    (e : ∀ i, Embedding (E i) (F i)) (e' : Embedding E' F') : Prop where
  sub : ∀ {S S'}, A.SubLim S S' → B.SubLim (fun i => (e i).sub (S i)) (e'.sub S')
  lat : ∀ {Y Y'}, A.LatLim Y Y' → B.LatLim (fun i => (e i).lat (Y i)) (e'.lat Y')

structure TensorLimit (A : c.BundleLimit D E E') (B : c.BundleLimit D F F') (C : c.BundleLimit D P P')
    (t : ∀ i, Tensor (E i) (F i) (P i)) (t' : Tensor E' F' P') : Prop where
  left : ∀ {S S'}, A.SubLim S S' → C.SubLim (fun i => (t i).left (S i)) (t'.left S')
  right : ∀ {T T'}, B.SubLim T T' → C.SubLim (fun i => (t i).right (T i)) (t'.right T')
  lat : ∀ {Y Y' Z Z'}, A.LatLim Y Y' → B.LatLim Z Z' →
    C.LatLim (fun i => (t i).lat (Y i) (Z i)) (t'.lat Y' Z')

end

structure GroundLimit (D : c.DepthLimit Λ Λ') (G : ∀ i, Ground (Λ i)) (G' : Ground Λ') extends
    c.BundleLimit D (fun i => (G i).toBundle) G'.toBundle where
  rename : ∀ f, c.EmbeddingLimit toBundleLimit toBundleLimit (fun i => (G i).rename f) (G'.rename f)
  tensor : c.TensorLimit toBundleLimit toBundleLimit toBundleLimit (fun i => (G i).tensor) G'.tensor

end Scales

inductive Ground.IsIteratedLimit {Λ : DepthSpace} (G : Ground Λ) : ∀ {Λ'}, Ground Λ' → DepthHom Λ Λ' → Prop
  | refl : IsIteratedLimit G G (.id Λ)
  | limit {ι : Type} {c : Scales ι} {Λs : ι → DepthSpace} {H : ∀ i, Ground (Λs i)}
    {φ : ∀ i, DepthHom Λ (Λs i)} {Λ' : DepthSpace} {D : c.DepthLimit Λs Λ'} {G' : Ground Λ'}
    {ψ : DepthHom Λ Λ'} (L : c.GroundLimit D H G') (one_le : ∀ i, 1 ≤ c.factor i)
    (lim : ∀ δ, D.Lim (fun i => c.factor i • φ i δ) (ψ δ)) (later : ∀ i, IsIteratedLimit G (H i) (φ i)) :
    IsIteratedLimit G G' ψ

theorem Ground.IsIteratedLimit.trans {Λ Λ' Λ'' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'} {G'' : Ground Λ''}
    {φ ψ} (h : G.IsIteratedLimit G' φ) (h' : G'.IsIteratedLimit G'' ψ) : G.IsIteratedLimit G'' (ψ.comp φ) := by
  induction h' with
  | refl => exact h
  | limit L one_le lim _ ih => exact .limit (later := ih) L one_le fun δ => lim (φ δ)

end FontaineMazurTheory
