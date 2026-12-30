import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Constants
import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.Complements

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Equiv Set Lin.Sub
variable {K L Ω : Lin} [Tensor K] [Tensor L] [Tensor Ω] {ι : Type} [Finite ι] {S T : Set Site} {k k' F : SubField L} {X : L.Sub ι}

namespace Constants

def Follows (k : SubField L) (S : Set Site) : Class L where
  Mem X := ∀ ε > 0, ∃ (κ μ : Type) (_ : Finite κ) (_ : Finite μ) (A : L.Sub κ) (Y : L.Sub μ), k A ∧ On Sᶜ Y ∧
    ∀ φ ψ : Emb L L, dist (φ X) (ψ X) ≤ dist (φ A) (ψ A) + dist (φ Y) (ψ Y) + ε
  top ε p := ⟨Unit, Unit, inferInstance, inferInstance, ⊤, ⊤, k.top, Class.top _, by simp [p.le]⟩
  inf {_ _ X X'} h h' ε p := by
    obtain ⟨_, _, _, _, A, Y, a, y, l⟩ := h _ (half_pos p); obtain ⟨_, _, _, _, A', Y', a', y', l'⟩ := h' _ (half_pos p)
    refine ⟨_, _, inferInstance, inferInstance, A.prod A', Y.prod Y', k.toClass.prod a a', Class.prod _ y y', fun φ ψ => ?_⟩
    simp only [Hom.map_inf, Lax.map_prod, dist_prod]; linarith [l φ ψ, l' φ ψ, dist_inf_inf (φ X) (φ X') (ψ X) (ψ X')]
  map h ε p := let ⟨_, _, _, _, A, Y, a, y, l⟩ := h ε p
    ⟨_, _, _, _, A, Y, a, y, fun φ ψ => by simpa only [Hom.map_map] using (dist_map_le ..).trans (l φ ψ)⟩
  comap h ε p := let ⟨_, _, _, _, A, Y, a, y, l⟩ := h ε p
    ⟨_, _, _, _, A, Y, a, y, fun φ ψ => by simpa only [Hom.map_comap] using (dist_comap_le ..).trans (l φ ψ)⟩

theorem follows_of_mem (h : k X) : Follows k S X := fun ε p => ⟨_, Unit, _, inferInstance, X, ⊤, h, Class.top _, by simp [p.le]⟩
theorem follows_of_on (h : On Sᶜ X) : Follows k S X := fun ε p => ⟨Unit, _, inferInstance, _, ⊤, X, k.top, h, by simp [p.le]⟩

theorem follows_closed : (Follows k S).Closed := fun ι _ => isClosed_of_closure_subset fun X m ε p => by
  obtain ⟨Z, z, d⟩ := Metric.mem_closure_iff.1 m (ε / 3) (by positivity)
  obtain ⟨_, _, _, _, A, Y, a, y, l⟩ := z (ε / 3) (by positivity)
  exact ⟨_, _, _, _, A, Y, a, y, fun φ ψ => by linarith [l φ ψ, dist_triangle4_right (φ X) (ψ X) (φ Z) (ψ Z), φ.dist_eq X Z, ψ.dist_eq X Z]⟩

theorem follows_perm (h : Follows k S X) (g : Perm Site) : Follows k (g '' S) (perm g X) := fun ε p =>
  let ⟨_, _, _, _, A, Y, a, y, l⟩ := h ε p
  ⟨_, _, _, _, perm g A, perm g Y, k.perm_mem g a, g.image_compl S ▸ On.image y g, fun φ ψ => l (φ.comp (perm g)) (ψ.comp (perm g))⟩

def old (k : SubField L) : SubField L :=
  ⟨⨅ S : {S : Set Site // S.Countable}, Follows k S.1, Class.closed_iInf fun _ => follows_closed, fun g _ h => Class.iInf_apply.2 fun S =>
    g.image_symm_image S.1 ▸ follows_perm (Class.iInf_apply.1 h ⟨_, S.2.image g.symm⟩) g⟩

theorem baseConstantPart_iff : old k X ↔ ∀ S : Set Site, S.Countable → Follows k S X := Class.iInf_apply.trans Subtype.forall

theorem le_baseConstantPart : k ≤ old k := fun _ _ _ h => baseConstantPart_iff.2 fun _ _ => follows_of_mem h

theorem baseConstant_of_on_of_follows (c : S.Countable) (o : On S X) (h : Follows k S X) : old k X := baseConstantPart_iff.2 fun T t ε p => by
  obtain ⟨_, _, _, _, A, Y, a, y, l⟩ := h ε p
  obtain ⟨U, d, u, y⟩ := On.exists_countable y
  obtain ⟨g, f, d⟩ := exists_copy c u t (subset_compl_iff_disjoint_left.1 d)
  exact ⟨_, _, _, _, perm g A, perm g Y, k.perm_mem g a, On.compl (On.image y g) d, fun φ ψ => by
    simpa [On.fixed o f] using l (φ.comp (perm g)) (ψ.comp (perm g))⟩

theorem auxiliary_comparison (h : k ≤ old k') : old k ≤ old k' := fun _ _ X x => baseConstantPart_iff.2 fun S c ε p => by
  obtain ⟨_, _, _, _, A, Y, a, y, l⟩ := baseConstantPart_iff.1 x S c _ (half_pos p)
  obtain ⟨_, _, _, _, A', Y', a', y', l'⟩ := baseConstantPart_iff.1 (h a) S c _ (half_pos p)
  exact ⟨_, _, _, inferInstance, A', Y.prod Y', a', Class.prod _ y y', fun φ ψ => by simp only [Lax.map_prod, dist_prod]; linarith [l φ ψ, l' φ ψ]⟩

theorem follows_turn {Θ} (t : k Θ) (o : On Sᶜ X) : Follows k S (turn Θ X) :=
  Class.pack _ (Class.packAlong _ (follows_of_mem t)) (Class.left _ (follows_of_on o))

theorem le_baseConstants_of_swaps (h : k.Swaps F) : F ≤ old k := fun ι _ X x => baseConstantPart_iff.2 fun S c => by
  obtain ⟨g, o⟩ := exists_on_compl c X
  refine (follows_closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨Θ, t, -, -, d⟩ := h g⁻¹ ∅ countable_empty (by simp) (F.perm_mem g x) ε p
  exact ⟨_, follows_turn t o, by rwa [perm_inv_perm, dist_comm] at d⟩

theorem swaps_baseConstants (h : k.Swaps k) : k.Swaps (old k) := fun g R r fix ι _ X x ε p => by
  obtain ⟨S, c, sub, o⟩ := Site.exists_large ((Site.eventually_subset r).and (eventually_on X))
  obtain ⟨_, μ, _, _, A, Y, a, y, l⟩ := baseConstantPart_iff.1 x _ (c.union (c.image g)) _ (half_pos p)
  obtain ⟨U, d, u, y⟩ := On.exists_countable y
  rw [subset_compl_iff_disjoint_left, disjoint_union_left] at d
  obtain ⟨π, e, f⟩ := Site.exists_glue₂ c u g 1 d.1 (by simpa using d.2)
  obtain ⟨Θ, t, off, q, near⟩ := h π _ (r.union u) (fun s m => m.elim (fun m => (e s (sub m)).trans (fix s m)) (f s)) a _ (half_pos p)
  obtain ⟨φ, same⟩ := Correction.exists_turn q
  have still : turn Θ Y = Y := q.pack_left (On.indep_compl (On.inr y) off)
  have := l ⟨φ, fun X => same X ▸ rk_turn q X⟩ (perm π)
  simp only [← same, still, On.fixed y f, On.congr o e, dist_self] at this
  exact ⟨Θ, t, On.mono off (by simp), q, by linarith⟩

end Constants

open Constants
variable [Complete K] [Complete L] {j : SitedFieldEmbedding K L} {σ : SitedFieldEmbedding L Ω}

namespace HasNoNewConstants

theorem refl (rich : Rich K) : HasNoNewConstants (.id K) := rich.swaps.mono (fun _ _ X _ => (SitedFieldEmbedding.id K).range_self X) le_rfl

omit [Complete L] in
theorem rich (h : HasNoNewConstants j) (rich : Rich K) : Rich L := ⟨(rich.packings.image j).mono le_top, h.mono le_top le_rfl⟩

theorem range_le_of_hasNoNewConstants (h : HasNoNewConstants j) (σ : SitedFieldEmbedding L Ω) : σ.range ≤ old (σ.comp j).range :=
  le_baseConstants_of_swaps ((SubField.Swaps.image σ h).mono (SubField.image_image ..).le le_rfl)

theorem hasNoNewConstants_of_range_le (rich : Rich K) (h : σ.range ≤ old (σ.comp j).range) : HasNoNewConstants j :=
  .of_image σ ((swaps_baseConstants (rich.image (σ.comp j)).swaps).mono (SubField.image_image ..).ge h)

theorem of_comp (σ : SitedFieldEmbedding L Ω) (h : HasNoNewConstants (σ.comp j)) : HasNoNewConstants j := .of_image σ (h.mono (SubField.image_image ..).ge le_top)

theorem trans (rich : Rich K) (h : HasNoNewConstants j) (k : HasNoNewConstants σ) : HasNoNewConstants (σ.comp j) :=
  (swaps_baseConstants (rich.image (σ.comp j)).swaps).mono le_rfl ((le_baseConstants_of_swaps k).trans (auxiliary_comparison (h.range_le_of_hasNoNewConstants σ)))

theorem galois (rich : Rich K) (h : j.range.IsGalois) : HasNoNewConstants j :=
  let ⟨_, _, _, _, _, _, ρ, _, e⟩ := h; ρ.swaps e.ge ((rich.image j).swaps.mono le_rfl e.le)

end HasNoNewConstants

theorem Constants.exists_extension_hasNoNewConstants (rich : Rich K) (j : SitedFieldEmbedding K L) :
    ∃ (E : Extension K) (σ : SitedFieldEmbedding E.Ω L), σ.comp E.j = j ∧ σ.range = old j.range ∧ HasNoNewConstants E.j := by
  obtain ⟨i, e⟩ := exists_fEmb_lift (old j.range).incl j fun _ _ X => SubField.exists_incl _ (le_baseConstantPart (j.range_self X))
  exact ⟨⟨_, i⟩, _, e, SubField.range_incl _, .hasNoNewConstants_of_range_le (σ := (old j.range).incl) rich (by rw [e]; exact (SubField.range_incl _).le)⟩

theorem HasNoNewConstants.amalgam [Complete Ω] {i : SitedFieldEmbedding K Ω} {C : Extension Ω} {τ : SitedFieldEmbedding L C.Ω} (h : HasNoNewConstants j) (rich : Rich Ω) (e : τ.comp j = C.j.comp i) :
    ∃ (D : Extension Ω) (τ' : SitedFieldEmbedding L D.Ω), τ'.comp j = D.j.comp i ∧ HasNoNewConstants D.j ∧ (FlatExt C.j → FlatExt D.j) := by
  obtain ⟨D, σ, q, r, s⟩ := exists_extension_hasNoNewConstants rich C.j
  have l : τ.range ≤ σ.range := r ▸ (h.range_le_of_hasNoNewConstants τ).trans (auxiliary_comparison (e ▸ (SitedFieldEmbedding.range_le _).2 fun _ _ X => Constants.le_baseConstantPart (C.j.range_self (i X))))
  obtain ⟨τ, rfl⟩ := exists_fEmb_lift σ τ fun _ _ X => σ.range_apply.1 (l (τ.range_self X))
  rw [← q] at e ⊢
  exact ⟨D, τ, SitedFieldEmbedding.ext fun _ _ X => σ.eq_iff.1 (fEmb_congr e X), s, .of_comp σ⟩

namespace Extension.IsFlat
variable {E : Extension K}

theorem refl (rich : Rich K) : IsFlat ⟨K, .id K⟩ := ⟨.refl K, .refl rich⟩

theorem trans {F : Extension E.Ω} (rich : Rich K) (h : E.IsFlat) (k : F.IsFlat) : IsFlat ⟨F.Ω, F.j.comp E.j⟩ := ⟨h.1.trans k.1, h.2.trans rich k.2⟩

theorem of_comp (σ : SitedFieldEmbedding E.Ω L) (h : IsFlat ⟨L, σ.comp E.j⟩) : E.IsFlat := ⟨.of_comp σ h.1, .of_comp σ h.2⟩

theorem galois (rich : Rich K) (h : E.j.range.IsGalois) : E.IsFlat := ⟨flatExt_of_isGalois rich h, .galois rich h⟩

theorem amalgam (h : E.IsFlat) (j : SitedFieldEmbedding K L) (rich : Rich L) : ∃ (C : Extension L) (τ : SitedFieldEmbedding E.Ω C.Ω), τ.comp E.j = C.j.comp j ∧ C.IsFlat :=
  let ⟨_, _, e, f⟩ := h.1.amalgam j
  let ⟨D, τ, e, s, k⟩ := h.2.amalgam rich e
  ⟨D, τ, e, k (f rich), s⟩

end Extension.IsFlat

omit [Complete K] [Complete L] in
theorem FlatExt.turn_eq (f : FlatExt j) {g : Perm Site} {Θ} (c : S.Countable) (off : ∀ s ∉ S, g s = s) (h : ∀ A : K.Sub Unit, turn Θ A = perm g A) (Z : L.Sub Unit) :
    turn (j Θ) Z = perm g Z := by
  obtain ⟨T, t, l, o, z⟩ := Site.exists_large ((Site.eventually_subset c).and ((eventually_on Θ).and (eventually_on Z)))
  obtain ⟨r, i, n⟩ := Site.exists_new ℕ t
  obtain ⟨I, 𝒰, _, K', _, _, Λ, _, ⟨e⟩⟩ := FlatTheory.imitation f (Set.countable_range r) (Set.infinite_range_of_injective i)
  have d : Disjoint (Set.range r) T := Set.disjoint_left.2 (Set.forall_mem_range.2 n)
  have fix : ∀ s ∈ Set.range r, g s = s := Set.forall_mem_range.2 fun a => off _ (mt (@l _) (n a))
  replace o := On.compl o d; replace z := On.compl z d
  have z' : On (Set.range r)ᶜ (perm g Z) := by simpa only [Set.image_compl_eq g.bijective, Site.image_of_fix fix] using On.image z g
  have o' := j.on o
  have k {L : Lin} (Θ) (X : L.Sub Unit) : turn Θ X = pack Θ X := by ext; simp [mem_turn, mem_pack, Unique.forall_iff]
  simp only [k, pack] at h ⊢
  rw [← e.eq_iff (by in_class) z', e.map_perm z fix, e.map_map _ (by in_class), e.map_inf o' (by in_class), e.map_comap _ z, e.const o]
  obtain ⟨A, a, q⟩ := Λ.surjective (e Z)
  rw [← q, ← Λ.lim_perm g a, ← Λ.lim_comap _ a, Λ.diagonal_apply, ← Λ.lim_inf (by simp) (Families.comap _ a),
    ← Λ.lim_map _ (Families.inf _ (by simp) (Families.comap _ a))]; simp only [h]

end GaussianFoundations.Nullstellensatz
