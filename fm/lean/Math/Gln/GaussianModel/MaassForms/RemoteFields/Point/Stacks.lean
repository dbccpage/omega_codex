import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.GenericMaps

namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz.Constants Lin.Sub Equiv Set
variable {K F : Lin} [Tensor K] [Tensor F] {ι κ : Type} [Finite ι] [Finite κ] {R S T : Set Site}

theorem exists_perm_into (cS : S.Countable) (cT : T.Countable) (n : R.Infinite) (d : Disjoint S T) (d' : Disjoint S R) :
    ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ g '' T ⊆ R := by
  obtain ⟨f, inj⟩ := countable_iff_exists_injOn.1 cT
  obtain ⟨g, e⟩ := Site.exists_extend cT ((Subtype.val_injective.comp n.natEmbedding.injective).comp_injOn inj)
  have l : g '' T ⊆ R := image_subset_iff.2 fun s m => by simp [e s m]
  obtain ⟨k, a, b⟩ := Site.exists_glue₂ cS cT 1 g d (by simpa using d'.mono_right l)
  exact ⟨k, a, (image_congr b).le.trans l⟩

variable (K R) in
structure Spectator where
  u : Label K ℝ
  uniform : u.IsUniform
  «on» : u.In (On R)
  countable : R.Countable

theorem nonempty_spectator [Complete K] [IsRich K] (c : R.Countable) (n : R.Infinite) : Nonempty (Spectator K R) := by
  obtain ⟨u, T, w, -, cT, -, o⟩ := (rich_top (Ω := K)).packings.exists_isUniform c
  obtain ⟨g, -, l⟩ := exists_perm_into countable_empty cT n (by simp) (by simp)
  exact ⟨u.image (perm g), w.image _, fun V => On.mono (On.image (o V) g) l, c⟩

namespace Spectator
variable (U : Spectator K R)

theorem on_image (j : SitedFieldEmbedding K F) : (U.u.image j.toEmb).In (On R) := fun V => j.on (U.on V)

theorem image_perm (j : SitedFieldEmbedding K F) {g : Perm Site} (f : ∀ s ∈ R, g s = s) : (U.u.image j.toEmb).image (perm g) = U.u.image j.toEmb := by
  simp only [Label.image]; congr 1; exact funext fun V => On.fixed (U.on_image j V) f

def Stacks (j : SitedFieldEmbedding K F) (X : F.Sub ι) : Prop := ∃ A, Antitone A ∧ (∀ t, On Rᶜ (A t)) ∧ (U.u.image j.toEmb).HasIntegral A X

theorem exists_partition (ι : Type) [Finite ι] {ε : ℝ} (p : 0 < ε) : ∃ (n : ℕ) (s : Fin n → ℝ) (E : Fin n → K.Sub ι),
    ∀ {F : Lin} [Tensor F] [Complete F] {j : SitedFieldEmbedding K F} {A X}, Antitone A → (U.u.image j.toEmb).HasIntegral A X →
      dist X (Finset.univ.sup fun a => A (s a) ⊓ j (E a)) ≤ ε := by
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt p (2 * Nat.card ι)
  let f (t : ℝ) : Fin (⌊1 / η⌋₊ + 1) := ⟨min ⌊t / η⌋₊ ⌊1 / η⌋₊, by omega⟩
  have mono : Monotone f := fun s t h => by simp only [f, Fin.mk_le_mk]; gcongr
  have m (a) : MeasurableSet (f ⁻¹' {a}) := (ordConnected_singleton.preimage_mono mono).measurableSet
  have near {t : ℝ} (t0 : 0 < t) (t1 : t < 1) : (f t : ℕ) * η ≤ t ∧ t < ((f t : ℕ) + 1) * η := by
    rw [show (f t : ℕ) = ⌊t / η⌋₊ from min_eq_left (by gcongr), ← le_div_iff₀ q, ← div_lt_iff₀ q]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  refine ⟨_, fun a => (a : ℕ) * η, fun a => (U.u (f ⁻¹' {a})).pow ι, fun {F} _ _ j A X a h => ?_⟩
  have k := Label.hasIntegral_mix f m (X := fun a => A ((a : ℕ) * η)) fun _ => h.off _
  simp only [Lax.map_pow]
  refine ((U.uniform.image _).dist_le_of_shift' h k a (fun s t h => a (by gcongr; exact mono h)) q.le fun t t0 t1 => ?_).trans (by linarith)
  exact ⟨a (by linarith [near t0 (by linarith)]), a (by linarith [near (by linarith) t1])⟩

namespace Stacks
variable {U} [Complete F] {j : SitedFieldEmbedding K F} {X : F.Sub ι}

protected theorem comap (f : Mat κ ι) : U.Stacks j X → U.Stacks j (X.comap f) := fun ⟨_, a, o, h⟩ =>
  ⟨_, fun _ _ l => comap_mono f (a l), fun t => Class.comap _ (o t), h.comap f⟩

protected theorem left (κ : Type) [Finite κ] : U.Stacks j X → U.Stacks j (X.left κ) := fun ⟨A, a, o, h⟩ =>
  ⟨fun t => (A t).left κ, fun _ _ l _ m => mem_left.2 fun k => a l (mem_left.1 m k), fun t => Class.left _ (o t), h.left⟩

protected theorem relImage {Ψ : F.Sub (ι ⊕ κ)} (q : On Rᶜ Ψ) : U.Stacks j X → U.Stacks j (Ψ.relImage X) := fun ⟨_, a, o, h⟩ =>
  ⟨_, fun _ _ l => relImage_mono le_rfl (a l), fun t => Class.relImage _ q (o t), (Label.hasIntegral_on (U.on_image j) q).relImage h⟩

theorem exists_sites (U : Spectator K R) (c : S.Countable) : ∃ T : Set Site, T.Countable ∧
    ∀ {F : Lin} [Tensor F] [Complete F] {j : SitedFieldEmbedding K F} {X : F.Sub ι}, U.Stacks j X → On S X →
      ∃ A, Antitone A ∧ (∀ t, On Rᶜ (A t)) ∧ (∀ t, On T (A t)) ∧ (U.u.image j.toEmb).HasIntegral A X := by
  have c := c.union U.countable
  obtain ⟨v, inj, d⟩ := Site.exists_new ℕ c
  refine ⟨S ∪ R ∪ range v, c.union (countable_range v), fun {F} _ _ j X ⟨A, a, o, h⟩ x => ?_⟩
  obtain ⟨T, cT, q⟩ := exists_on_of_stronglyMeasurable h.measurable
  obtain ⟨g, f, l⟩ := exists_perm_into c (cT.mono sdiff_subset) (infinite_range_of_injective inj) disjoint_sdiff_right
    (disjoint_right.2 (forall_mem_range.2 d))
  have r (s) (m : s ∈ R) := f s (.inr m)
  refine ⟨fun t => perm g (A t), fun _ _ l => (perm g).mono (a l), fun t => ?_, fun t => ?_, ?_⟩
  · simpa only [g.image_compl, Site.image_of_fix r] using On.image (o t) g
  · exact On.mono (On.copy (On.mono (q t) (by simp)) f) (union_subset_union_right _ l)
  · simpa only [U.image_perm j r, On.fixed x fun s m => f s (.inl m)] using h.copy g

protected theorem ulim {I : Type} {F : I → Lin} [∀ i, Tensor (F i)] [∀ i, Complete (F i)] {j : ∀ i, SitedFieldEmbedding K (F i)} {X : ∀ i, (F i).Sub ι} [HasLim X]
    (𝒰 : Ultrafilter I) (h : ∀ i, U.Stacks (j i) (X i)) : U.Stacks (.ulim 𝒰 j) (ulim 𝒰 X) := by
  obtain ⟨S, c, x⟩ := HasLim.exists_on X
  obtain ⟨T, c, k⟩ := exists_sites (ι := ι) U c
  choose A a o q h using fun i => k (h i) (x i)
  have lim (t : ℝ) : HasLim fun i => A i t := .of_on c fun i => q i t
  have a' : Antitone fun t => ulim 𝒰 (A · t) := fun _ _ l => ultralimit_mono₄ (.of_forall fun i => a i l)
  have o' (t) : On Rᶜ (ulim 𝒰 (A · t)) := on_ultralimit (.of_forall (o · t))
  have h' := Label.hasIntegral a'.stronglyMeasurable (U.on_image (.ulim 𝒰 j)) o'
  refine ⟨_, a', o', h'.toIntegrand, eq_of_forall_dist_le fun ε p => ?_⟩
  obtain ⟨n, s, E, d⟩ := U.exists_partition ι (half_pos p)
  have l := dist_ultralimit_le (𝒰 := 𝒰) (.of_forall fun i => d (a i) (h i))
  simp only [ultralimit_finsetSup, ultralimit_inf] at l
  exact (dist_triangle_right ..).trans ((add_le_add (d a' h') l).trans (add_halves ε).le)

protected theorem old [Complete K] (h : U.Stacks j X)
    (w : ∀ g : Perm Site, (∀ s ∈ R, g s = s) → ∀ ε > 0, ∃ Θ, dist X (turn (j Θ) (perm g X)) < ε) : old j.range X := by
  obtain ⟨A, -, o, h⟩ := h
  obtain ⟨T, c, q⟩ := exists_on_of_stronglyMeasurable h.measurable
  refine baseConstantPart_iff.2 fun S cS => (follows_closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨g, f, d⟩ := exists_copy U.countable (c.mono sdiff_subset) cS disjoint_sdiff_right
  obtain ⟨Θ, l⟩ := w g f ε p
  refine ⟨_, Class.pack _ (Class.packAlong _ (follows_of_mem (j.range_self Θ))) (Class.left _ ?_), l⟩
  exact (h.copy g).mem follows_closed (fun V => follows_of_mem (j.range.perm_mem g (j.range_self _)))
    fun t => follows_of_on (On.compl (On.image (On.inter (q t) (o t)) g) d)

end Stacks
end Spectator
end Maass.Remote
