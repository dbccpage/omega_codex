import Gln.Reciprocity.FontaineMazur.GrowingRank.LengthIndependence
import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.Fubini
import Gln.Reciprocity.FontaineMazur.Ground.Product.Reduction

noncomputable section

open Filter hiding map_sup map_inf
open Topology MeasureTheory NumberField IsDedekindDomain MetricLattice CompleteMetricLattice FontaineMazurTheory.Bundle
open Fintype (card)

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {G : Ground Λ}

namespace Format

variable {δ δ' : Λ} {hδ : 0 < δ} {hδ' : 0 < δ'} (y : RealFiltration G.Sub) {X X' : ℝ → G.Red hδ}

def stairs (X : ℝ → G.Red hδ) : G.Red hδ := ⨆ b, G.tensor.redLeft hδ (X b) ⊓ G.reduce hδ (G.tensor.right (y.step b))

theorem stairs_mono (le : ∀ b, X b ≤ X' b) : stairs y X ≤ stairs y X' :=
  iSup_mono fun b => inf_le_inf_right _ (OrderHomClass.mono _ (le b))

theorem val_stairs (hX : Monotone X) : val (stairs y X) = ∫ b, val (X b) ∂y.law :=
  Staircase.val_iSup ((OrderHomClass.mono (G.tensor.redLeft hδ)).comp hX)
    (fun _ _ le => reduce_mono hδ (G.tensor.right_mono (y.antitone_step le))) (val_mono.comp hX)
    (fun _ => ⟨val_nonneg _, val_le_mass _⟩) fun b c => by
      rw [y.law_real_Ici]; exact G.tensor.val_redLeft_inf_reduce hδ _ _

theorem val_lat_stairs (hX : Monotone X) : val (stairs y X).lat = ∫ b, val (X b).lat ∂y.law := by
  simp only [Red.val_lat, integral_const_mul, integral_sub hX.integrable_val (integrable_const _), val_stairs y hX]
  simp

theorem stairs_const (A : G.Red hδ) : stairs y (fun _ => A) = G.tensor.redLeft hδ A :=
  eq_of_le_of_val_le (iSup_le fun _ => inf_le_left) (by simp [val_stairs y monotone_const])

theorem stairs_sup (X X' : ℝ → G.Red hδ) : stairs y (fun b => X b ⊔ X' b) = stairs y X ⊔ stairs y X' := by
  refine Eq.trans (iSup_congr fun b => ?_) iSup_sup_eq
  simp only [map_sup, inf_comm _ (G.reduce hδ _)]
  exact (G.tensor.swap.distributes_reduce hδ (X b) (X' b) _).inf_sup

theorem stairs_inf (hX : Monotone X) (hX' : Monotone X') : stairs y (fun b => X b ⊓ X' b) = stairs y X ⊓ stairs y X' := by
  refine eq_of_le_of_val_le (le_inf (stairs_mono y fun _ => inf_le_left) (stairs_mono y fun _ => inf_le_right)) ?_
  have sup : Monotone fun b => X b ⊔ X' b := hX.sup hX'
  have inf : Monotone fun b => X b ⊓ X' b := hX.inf hX'
  have h := ValuedLattice.val_sup_add_val_inf (stairs y X) (stairs y X')
  rw [val_stairs y hX, val_stairs y hX', ← integral_add hX.integrable_val hX'.integrable_val] at h
  simp only [← ValuedLattice.val_sup_add_val_inf (X _)] at h
  rw [integral_add sup.integrable_val inf.integrable_val, ← val_stairs y sup, ← val_stairs y inf, stairs_sup] at h
  linarith

theorem stairs_le_of_ae (hX : Monotone X) (hX' : Monotone X') (le : ∀ᵐ b ∂y.law, X b ≤ X' b) : stairs y X ≤ stairs y X' := by
  refine inf_eq_left.1 (eq_of_le_of_val_le inf_le_left (le_of_eq ?_))
  rw [← stairs_inf y hX hX', val_stairs y hX, val_stairs y (X := fun b => X b ⊓ X' b) (hX.inf hX')]
  exact integral_congr_ae (le.mono fun b le => congrArg val (left_eq_inf.2 le))

theorem stairs_congr_ae (hX : Monotone X) (hX' : Monotone X') (eq : ∀ᵐ b ∂y.law, X b = X' b) : stairs y X = stairs y X' :=
  (stairs_le_of_ae y hX hX' (eq.mono fun _ => Eq.le)).antisymm (stairs_le_of_ae y hX' hX (eq.mono fun _ => Eq.ge))

variable (hδ) in
theorem reduce_along {S : ℝ → G.Sub} (hS : Monotone S) : G.reduce hδ (G.tensor.along y S) = stairs y fun b => G.reduce hδ (S b) := by
  refine Eq.symm (eq_of_le_of_val_le (iSup_le fun b => ?_) ?_)
  · rw [← Tensor.reduce_left, ← reduce_inf hδ (G.tensor.contact_left_right hδ.le _ _)]
    exact reduce_mono hδ (G.tensor.le_along y S b)
  · rw [val_stairs y fun _ _ le => reduce_mono hδ (hS le)]
    simp only [val_reduce, G.tensor.val_along y hS, le_rfl]

section Corresponds

variable {J : Type*} (A A' : G.Lat) (Z Z' : J → G.Lat)

def Corresponds (Y : G.Red hδ) (Y' : G.Red hδ') : Prop :=
  (Y.lat, Y'.lat) ∈ closure (Set.range fun τ : Expr G J => (τ.eval A Z, τ.eval A' Z'))

variable {A A' Z Z'} {ι : Type*} [Nonempty ι] {Y : ι → G.Red hδ} {Y' : ι → G.Red hδ'}

theorem Similar.val_eq {θ : ℝ} (h : Similar θ A Z A' Z') {Y : G.Red hδ} {Y' : G.Red hδ'} (c : Corresponds A A' Z Z' Y Y') :
    val Y'.lat - val A' = θ * (val Y.lat - val A) :=
  closure_minimal (t := {x : G.Lat × G.Lat | val x.2 - val A' = θ * (val x.1 - val A)}) (by rintro _ ⟨τ, rfl⟩; exact h τ)
    (isClosed_eq (by fun_prop) (by fun_prop)) c

theorem Corresponds.iSup (h : ∀ i, Corresponds A A' Z Z' (Y i) (Y' i)) : Corresponds A A' Z Z' (⨆ i, Y i) (⨆ i, Y' i) := by
  refine isClosed_closure.mem_of_tendsto ((Red.tendsto_iff.1 (tendsto_finsetSup_iSup Y)).prodMk_nhds
    (Red.tendsto_iff.1 (tendsto_finsetSup_iSup Y'))) ((eventually_ge_atTop {Classical.arbitrary ι}).mono fun s le => ?_)
  replace le := (Finset.singleton_nonempty _).mono le
  induction le using Finset.Nonempty.cons_induction with
  | singleton i => simp only [Finset.sup_singleton]; exact h i
  | cons i s _ _ ih =>
    simp only [Finset.sup_cons]
    exact map_mem_closure₂ (f := fun x x' : G.Lat × G.Lat => (x.1 ⊔ x'.1, x.2 ⊔ x'.2)) (by fun_prop) (h i) ih
      (by rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩; exact ⟨.sup σ τ, rfl⟩)

theorem Corresponds.iInf [Fintype ι] (h : ∀ i, Corresponds A A' Z Z' (Y i) (Y' i)) : Corresponds A A' Z Z' (⨅ i, Y i) (⨅ i, Y' i) := by
  simp only [← Finset.inf_univ_eq_iInf]
  have ne := Finset.univ_nonempty (α := ι)
  generalize (Finset.univ : Finset ι) = s at ne
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i => simp only [Finset.inf_singleton]; exact h i
  | cons i s _ _ ih =>
    simp only [Finset.inf_cons]
    exact map_mem_closure₂ (f := fun x x' : G.Lat × G.Lat => (x.1 ⊓ x'.1, x.2 ⊓ x'.2)) (by fun_prop) (h i) ih
      (by rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩; exact ⟨.inf σ τ, rfl⟩)

theorem exists_stairs_eq {B : G.Red hδ} (le : ∀ b, B ≤ X b) :
    ∃ T : ℝ → G.Red hδ, stairs y X = ⨆ b, T b ∧ ∀ b, times B.lat (X b).lat (y.step b) = (T b).lat :=
  ⟨_, (left_eq_sup.2 ((stairs_const y B).ge.trans (stairs_mono y le))).trans iSup_sup, fun b => by
    rw [inf_comm]
    exact Sub.cut_eq _ (G.tensor.redLeft hδ (X b)).ge (G.tensor.redLeft hδ (X b)).le (G.tensor.redLeft hδ B).ge⟩

theorem Corresponds.stairs {B : G.Red hδ} {B' : G.Red hδ'} {X : J → G.Red hδ} {X' : J → G.Red hδ'} (le : ∀ j, B ≤ X j)
    (le' : ∀ j, B' ≤ X' j) (j : ℝ → J) :
    Corresponds B.lat B'.lat (fun j => (X j).lat) (fun j => (X' j).lat) (stairs y fun b => X (j b)) (stairs y fun b => X' (j b)) := by
  obtain ⟨T, eq, hT⟩ := exists_stairs_eq y fun b => le (j b)
  obtain ⟨T', eq', hT'⟩ := exists_stairs_eq y fun b => le' (j b)
  rw [eq, eq']
  exact .iSup fun b => subset_closure ⟨.atom (j b) (y.step b), Prod.ext (hT b) (hT' b)⟩

end Corresponds

end Format

open Format

variable {F : Type} [Field F] [NumberField F] {P : PrimeDepths Λ} {V : FieldDepths P F} (Φ : Formats G V) {α β : ℝ → Type}
  {𝔭 : HeightOneSpectrum (𝓞 F)} {d d' θ : ℝ} {L L' : ∀ h, Submodule (𝓞 F) (α h → 𝓞 F)}

variable (𝔭 d L) in
def Format.Within : Prop := ∀ᶠ h in atTop, Above 𝔭 ⌊d * h⌋₊ (L h)

omit [NumberField F] in
theorem Format.Within.mono (hL : Within 𝔭 d L) (le : L ≤ L') : Within 𝔭 d L' := Eventually.mono hL fun h above => above.trans (le h)

omit [NumberField F] in
theorem Format.Within.inf (hL : Within 𝔭 d L) (hL' : Within 𝔭 d L') : Within 𝔭 d (L ⊓ L') :=
  (Eventually.and hL hL').mono fun _ h => le_inf h.1 h.2

theorem Format.depth_pos_iff : 0 < d • V 𝔭 ↔ 0 < d := by
  have eq : 0 < size (d • V 𝔭) ↔ 0 < d := by simp [V.size_eq, 𝔭.normalizedLogNorm_pos]
  exact ⟨fun h => eq.1 (size_pos h), fun h => (smul_nonneg h.le (V.nonneg 𝔭)).lt_of_ne fun zero => by
    have := eq.2 h
    rw [← zero] at this
    simp at this⟩

namespace Formats

variable [∀ h, Fintype (α h)] [∀ h, Fintype (β h)] (p : ∀ h, Placement (α h)) (q : ∀ h, Placement (β h)) (hd : 0 < d • V 𝔭)
  (hd' : 0 < d' • V 𝔭)

def red (L : ∀ h, Submodule (𝓞 F) (α h → 𝓞 F)) (hd : 0 < d • V 𝔭) : G.Red hd := .ofLat hd (Φ.lat p 𝔭 L)

theorem lat_red (hL : Within 𝔭 d L) : (Φ.red p L hd).lat = Φ.lat p 𝔭 L :=
  congrArg Red.lat (Red.ofLat_lat_self (h := hd) ⟨_, (Sub.le_cut ..).trans <| (Φ.lat_reduce p .bot (depth_pos_iff.1 hd).le).ge.trans <|
    Φ.lat_mono p (bounded_reduce ..) (Eventually.mono hL fun _ => (reduce_bot _).trans_le), Φ.lat_le_o p ⟨d, hL⟩⟩)

theorem red_mono (hL : Within 𝔭 d L) (le : ∀ᶠ h in atTop, L h ≤ L' h) : Φ.red p L hd ≤ Φ.red p L' hd :=
  Red.ofLat_mono (Φ.lat_mono p ⟨d, hL⟩ le)

theorem red_congr (eq : ∀ᶠ h in atTop, L h = L' h) : Φ.red p L hd = Φ.red p L' hd := congrArg (Red.ofLat hd) (Φ.lat_congr p eq)

@[simp] theorem red_top : Φ.red p ⊤ hd = ⊤ := Red.ext ((Φ.lat_red p hd (.of_forall fun _ => le_top)).trans (Φ.lat_top p))

theorem reduce_sub {U} (hU : Moderate U) : G.reduce hd (Φ.sub p U) = Φ.red p (fun h => Format.reduce 𝔭 ⌊d * h⌋₊ (U h)) hd :=
  Red.ext ((Φ.lat_red p hd (.of_forall fun _ => above_reduce)).trans (Φ.lat_reduce p hU (depth_pos_iff.1 hd).le)).symm

variable [Narrow α] [Narrow β]

theorem red_sup (hL : Within 𝔭 d L) (hL' : Within 𝔭 d L') : Φ.red p (L ⊔ L') hd = Φ.red p L hd ⊔ Φ.red p L' hd := Red.ext <| by
  rw [Red.lat_sup, Φ.lat_red p hd hL, Φ.lat_red p hd hL', Φ.lat_red p hd (hL.mono le_sup_left), Φ.lat_sup p ⟨d, hL⟩ ⟨d, hL'⟩]

theorem red_inf (hL : Within 𝔭 d L) (hL' : Within 𝔭 d L') : Φ.red p (L ⊓ L') hd = Φ.red p L hd ⊓ Φ.red p L' hd := Red.ext <| by
  rw [Red.lat_inf, Φ.lat_red p hd hL, Φ.lat_red p hd hL', Φ.lat_red p hd (hL.inf hL'), Φ.lat_inf p ⟨d, hL⟩ ⟨d, hL'⟩]

theorem val_stairs_comap (τ : ∀ h, (β h → 𝓞 F) →ₗ[𝓞 F] α h → 𝓞 F) (hL : Within 𝔭 d L) (hL' : Within 𝔭 d' fun h => (L h).comap (τ h))
    (pos : 0 < θ) (lim : Tendsto (fun h => (card (α h) / card (β h) : ℝ)) atTop (𝓝 θ)) {I K : Type} [Fintype I] [Nonempty I]
    [Nonempty K] (y : I → K → RealFiltration G.Sub) (Z : I → K → ℝ → ∀ h, Submodule (𝓞 F) (α h → 𝓞 F))
    (mem : ∀ i k b, Z i k b ∈ Set.Icc L fun h => LinearMap.range (τ h) ⊔ L h) :
    val (⨅ i, ⨆ k, stairs (y i k) fun b => Φ.red q (fun h => (Z i k b h).comap (τ h)) hd').lat =
      θ * (val (⨅ i, ⨆ k, stairs (y i k) fun b => Φ.red p (Z i k b) hd).lat - val (Φ.lat p 𝔭 fun h => LinearMap.range (τ h) ⊔ L h)) := by
  let J := Set.Icc L fun h => LinearMap.range (τ h) ⊔ L h
  have ge (j : J) : (fun h => (L h).comap (τ h)) ≤ fun h => (j.1 h).comap (τ h) := fun h => Submodule.comap_mono (j.2.1 h)
  have back (j : J) (h) : ((j.1 h).map (L h).mkQ).comap (L h).mkQ = j.1 h := (Submodule.comap_map_mkQ ..).trans (sup_eq_right.2 (j.2.1 h))
  have similar := Φ.similar p q (𝔭 := 𝔭) (fun h => (L h).mkQ) (fun h => (L h).mkQ ∘ₗ τ h)
    (by simp only [Submodule.ker_mkQ]; exact ⟨d, hL⟩) (by simp only [LinearMap.ker_comp, Submodule.ker_mkQ]; exact ⟨d', hL'⟩) pos lim
    (fun (j : J) h => (j.1 h).map (L h).mkQ) (fun _ _ => LinearMap.map_le_range) fun j h => by
      rw [LinearMap.range_comp, LinearMap.map_le_map_iff, Submodule.ker_mkQ]; exact j.2.2 h
  simp only [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_comp, back] at similar
  replace similar : Format.Similar θ (Φ.red p L hd).lat (fun j : J => (Φ.red p j.1 hd).lat) (Φ.red q (fun h => (L h).comap (τ h)) hd').lat
      fun j => (Φ.red q (fun h => (j.1 h).comap (τ h)) hd').lat := by
    simpa only [Φ.lat_red p hd hL, Φ.lat_red q hd' hL', fun j : J => Φ.lat_red p hd (hL.mono j.2.1),
      fun j => Φ.lat_red q hd' (hL'.mono (ge j))] using similar
  have each (y) := Corresponds.stairs y (fun j : J => Φ.red_mono p hd hL (.of_forall j.2.1)) fun j => Φ.red_mono q hd' hL' (.of_forall (ge j))
  have part := similar.val_eq (.iInf fun i => .iSup fun k => each (y i k) fun b => ⟨_, mem i k b⟩)
  have whole := similar.val_eq (each 0 fun _ => ⟨_, fun _ => le_sup_right, le_rfl⟩)
  have top : (fun h => (LinearMap.range (τ h) ⊔ L h).comap (τ h)) = ⊤ := funext fun _ => LinearMap.range_le_iff_comap.1 le_sup_left
  simp only [top, stairs_const, red_top, Tensor.lat_redLeft, Tensor.val_lat, Red.lat_top, val_o, G.dim_eq,
    Φ.lat_red p hd (hL.mono (L' := fun h => LinearMap.range (τ h) ⊔ L h) fun _ => le_sup_right)] at whole
  linear_combination part - whole

end Formats

end FontaineMazurTheory
