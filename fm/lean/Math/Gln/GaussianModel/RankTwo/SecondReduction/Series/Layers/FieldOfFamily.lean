import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.Reading
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.CommonSites
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.ValuedSubfields
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter ValuedField Planes Set Equiv

variable {τ : Scale} {L Ω Ω' : Lin} [World L] [Tensor Ω] [Tensor Ω'] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {P : Class Ω}

structure Hides (S : Set Site) (b : PartialRankEmbedding P Ω') : Prop where
  countable : S.Countable
  copy {ι : Type} [Finite ι] {X : Ω.Sub ι} {g : Perm Site} : (∀ s ∈ S, g s = s) → P X → P (perm g X) ∧ b (perm g X) = perm g (b X)
  off {ι : Type} [Finite ι] {X : Ω.Sub ι} : P X → On Sᶜ (b X)

theorem exists_fix_eq {T : Set Site} {g : Perm Site} (c : S.Countable) (t : T.Countable) (d : T ⊆ Sᶜ ∩ g ⁻¹' Sᶜ) :
    ∃ u : Perm Site, (∀ s ∈ S, u s = s) ∧ ∀ s ∈ T, u s = g s := Site.exists_glue₂ c t 1 g (by grind) (by simp only [Perm.coe_one, image_id]; grind)

namespace Hides
variable {b : PartialRankEmbedding P Ω'} (h : Hides S b) {X : Ω.Sub ι}
include h

theorem «on» {T} (x : P X) (o : On T X) : On (T \ S) (b X) := by
  obtain ⟨U, l, c, o⟩ := On.exists_countable o
  refine On.mono (On.inter ((on_iff (h.countable.union c)).2 fun g f => ?_) (h.off x)) (by grind)
  rw [← (h.copy (fun s m => f s (.inl m)) x).2, On.fixed o fun s m => f s (.inr m)]

theorem map_perm {g} (x : P X) (o : On Sᶜ X) (o' : On Sᶜ (perm g X)) : P (perm g X) ∧ b (perm g X) = perm g (b X) := by
  obtain ⟨T, l, t, o⟩ := On.exists_countable (On.inter o (on_perm.1 o'))
  obtain ⟨u, f, e⟩ := exists_fix_eq h.countable t l
  rw [← On.congr o e, ← On.congr (On.mono (h.on x o) sdiff_subset) e]; exact h.copy f x

theorem exists_partialFieldEmb_extending_family [Complete Ω'] : ∃ (F : SubField Ω) (σ : PartialFieldEmb F Ω'), ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, P X → On Sᶜ X → F X ∧ σ X = b X := by
  let l : Filter (Perm Site) := ⨅ A : {A : Set Site // A.Countable}, 𝓟 {g | Disjoint S (g '' A)}
  have : l.NeBot := have : Nonempty {A : Set Site // A.Countable} := ⟨_, countable_empty⟩
    iInf_neBot_of_directed' (fun A B => ⟨⟨_, A.2.union B.2⟩, by simp +contextual [image_union]⟩) fun A => principal_neBot_iff.2 (Site.exists_disjoint A.2 h.countable)
  have t (g) : Tendsto (· * g) l l := tendsto_iInf.2 fun A => tendsto_iInf' ⟨_, A.2.image g⟩ (by simp [image_image])
  let m : Matching Ω Ω' := ⟨fun X Y => ∀ᶠ g in l, P (perm g X) ∧ b (perm g X) = perm g Y, by simp,
    fun x y => (x.and y).mono fun g ⟨x, y⟩ => by simp [x, y, P.inf x.1 y.1], fun f _ _ x => x.mono fun g x => by simp [x, P.map x.1],
    fun f _ _ x => x.mono fun g x => by simp [x, P.comap x.1], fun x => x.exists.elim fun g x => by simpa [x.1] using congrArg rk x.2.symm⟩
  obtain ⟨F, σ, k, -⟩ := m.exists_partialFieldEmb_of_matching fun ι _ g X Y x => ((t g).eventually x).mono fun _ => by simp only [perm_mul, imp_self]
  refine ⟨F, σ, fun ι _ X x o => k ?_⟩
  obtain ⟨T, c, i⟩ := exists_on X
  refine mem_iInf_of_mem ⟨T, c⟩ fun g d => ?_
  exact h.map_perm x o (On.compl (On.image i g) d)

theorem exists_preimage_on_of_constant [Complete Ω] [Complete Ω'] {k : SubField Ω} (r : k.Rich) (l : k.toClass ⊓ On Sᶜ ≤ P) : ∃ k' : SubField Ω', k'.Rich ∧
    (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, P X → old k X → old k' (b X)) ∧
    ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y : Ω'.Sub ι⦄ ⦃T⦄, k' Y → On (T \ S) Y → ∃ X, k X ∧ P X ∧ On T X ∧ b X = Y := by
  obtain ⟨F, σ, e⟩ := h.exists_partialFieldEmb_extending_family
  have le : k ≤ F := fun ι _ X x => have ⟨g, o⟩ := exists_on_compl h.countable X; perm_inv_perm g X ▸ F.perm_mem _ (e (l ⟨k.perm_mem g x, o⟩) o).1
  refine ⟨_, r.range (σ.restrict le), fun ι _ X x o => exchangeable_of_dist_turn_perm_lt fun g ε p => ?_, ?_⟩
  · obtain ⟨T, d, t, i⟩ := On.exists_countable (h.off x)
    obtain ⟨v, f, j⟩ := exists_freshPerm t (eventually_on_off T h.countable (perm g (b X)))
    rw [← perm_mul, union_eq_right.2 d] at j
    obtain ⟨U, d, t, j⟩ := On.exists_countable (On.inter (h.off x) (on_perm.1 j))
    obtain ⟨u, fix, eq⟩ := exists_fix_eq h.countable t d
    obtain ⟨Θ, c, off, -, near⟩ := r.exists_swap_family (fun _ : Unit => o) u h.countable fix p
    have m := l ⟨c, off⟩
    refine ⟨perm v⁻¹ (b Θ), SubField.perm_mem _ _ ⟨Θ, c, (e m off).2⟩, ?_⟩
    rw [← (perm v).dist_eq, map_turn, perm_perm_inv, On.fixed i f, ← perm_mul, ← On.congr j eq, ← (h.copy fix x).2, ← b.map_turn m x,
      b.dist_eq (by unfold turn pack packAlong; in_class) (h.copy fix x).1]
    exact near ()
  rintro ι _ _ T ⟨X, x, rfl⟩ o
  replace o : On (T \ S) X := σ.toPartialRankEmbedding.symm_apply_apply (le x) ▸ σ.symm.on ⟨X, le x, rfl⟩ o
  have j := On.mono o inter_subset_right
  exact ⟨X, x, l ⟨x, j⟩, On.mono o sdiff_subset, (e (l ⟨x, j⟩) j).2.symm⟩

variable (ρ : LayerReading L Ω)

def reading : LayerReading L Ω' where
  __ := ρ.toLayers
  sites := ρ.sites ∪ S
  countable := ρ.countable.union h.countable
  on_M i := On.inl (ρ.on_M i)
  on_N i := On.inl (ρ.on_N i)
  Rel Y Z := ∃ X, P X ∧ b X = Y ∧ ρ.Rel X Z
  cut_eq := fun ⟨_, _, _, r⟩ => ρ.cut_eq r
  tendsto_rank := by rintro ι _ _ Z ⟨X, x, rfl, r⟩; exact b.rk_eq x ▸ ρ.tendsto_rank r
  top := ⟨⊤, P.top, by simp, ρ.top⟩
  inf := by rintro ι _ _ _ _ _ ⟨X, x, rfl, r⟩ ⟨Y, y, rfl, s⟩; exact ⟨_, P.inf x y, by simp [x, y], ρ.inf r s⟩
  map := by rintro ι κ _ _ _ _ f ⟨X, x, rfl, r⟩; exact ⟨_, P.map x, by simp [x], ρ.map f r⟩
  comap := by rintro ι κ _ _ _ _ f ⟨X, x, rfl, r⟩; exact ⟨_, P.comap x, by simp [x], ρ.comap f r⟩
  perm := by rintro ι _ _ _ g f ⟨X, x, rfl, r⟩; exact ⟨_, and_assoc.1 ⟨h.copy (fun s m => f s (.inr m)) x, ρ.perm (fun s m => f s (.inl m)) r⟩⟩

variable {ρ}

theorem on_compl_reading_sites (x : P X) (o : On ρ.sitesᶜ X) : On (h.reading ρ).sitesᶜ (b X) := On.mono (h.on x o) (compl_union ..).ge

theorem bounded (x : P X) : ρ.Bounded X → (h.reading ρ).Bounded (b X) := fun ⟨o, Z, C, r, l⟩ => ⟨h.on_compl_reading_sites x o, Z, C, ⟨X, x, rfl, r⟩, l⟩

theorem integral [Sheaves L] [Places L] {W : AllFields τ L} {A} {X : Ω.Sub (ι ⊕ κ)} (x : P X) : ρ.Integral W A X → (h.reading ρ).Integral W A (b X) :=
  fun ⟨o, e, Z, r, l⟩ => ⟨h.on_compl_reading_sites x o, (b.rk_eq x).trans e, Z, ⟨X, x, rfl, r⟩, l⟩

end Hides

variable {J : Type} {s t : J → Type} [∀ j, Finite (s j)] [∀ j, Finite (t j)] {F N : SubField Ω} {F' : SubField Ω'} {G : ∀ j, Ω.Sub (s j ⊕ t j)}
  (σ : PartialFieldEmb N Ω') (l : F ≤ N) (g : ∀ j, N (G j)) (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, F X → F' (σ X))

def IntegralPoint.comap {A} (x : IntegralPoint F' (fun j => σ (G j)) A) : IntegralPoint F G A where
  __ := x
  emb := ⟨x.emb.toPartialRankEmbedding.comp (σ.toPartialRankEmbedding.restrict l) m, fun g _ h => (congrArg (x.emb ·) (σ.map_perm g (l h))).trans (x.emb.map_perm g (m h))⟩
  specialises := (SameType.of_emb (j := σ.restrict l) σ l (fun j : A => g j) (fun _ _ => rfl) fun _ => rfl).specialises.trans x.specialises fun _ h => ⟨m h, rfl⟩

def Valuations.comap [Sheaves L] [Places L] {W : AllFields τ L} {A} (V : Valuations W F' (fun j => σ (G j)) A) : Valuations W F G A where
  __ := V
  point x h := (V.point x h).comap σ l g m
  liouville {_ _ _ _ Y} f _ _ h p e := by
    rw [← σ.rk_eq (N.map (l h)), σ.map_map f (l h)]; exact V.liouville f (m h) p e

end RankTwoForms.Integers
