import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.MinimiserQuotient
import Gln.GaussianModel.RankTwo.BaseChange.Values.FunctionField

noncomputable section
namespace RankTwoForms.Hybrid.MultiSurfaceFunctions
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {E k k' : Lin} [Tensor E] [Tensor k] [Tensor k'] {I ι α : Type} [Countable I] {𝒰 : Ultrafilter I} [Finite ι] {R : Set Site} {ε : ℝ}
  {l : Filter ((FieldUltrapower 𝒰 E).Sub Unit)} {F : SubField (FieldUltrapower 𝒰 E)} {f : SitedFieldEmbedding E k}

theorem ultrapower_ultrapower_of_comp_eq {f' : SitedFieldEmbedding E k'} {σ : SitedFieldEmbedding k k'} (e : σ.comp f = f') (Y : (FieldUltrapower 𝒰 E).Sub ι) : σ.upow 𝒰 (f.upow 𝒰 Y) = f'.upow 𝒰 Y := by
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y; simp [← e]

structure Flats (l : Filter ((FieldUltrapower 𝒰 E).Sub Unit)) : Prop where
  flat {ε : ℝ} : 0 < ε → ∀ᶠ A in l, Flat ε A
  off {R : Set Site} : R.Countable → ∀ᶠ A in l, On Rᶜ A
  perm (g : Equiv.Perm Site) : Tendsto (perm g ·) l l

theorem Flats.indep (h : Flats l) (Y : (FieldUltrapower 𝒰 k).Sub ι) (f : SitedFieldEmbedding E k) : ∀ᶠ A in l, Indep Y (f.upow 𝒰 A) :=
  let ⟨_, c, o⟩ := exists_on Y
  (h.off c).mono fun _ a => On.indep_compl o (SitedFieldEmbedding.on _ a)

variable [Complete E] [Complete k] [Complete k']

theorem Flats.eventually (h : Flats l) (f : SitedFieldEmbedding E k) (Y : (FieldUltrapower 𝒰 k).Sub ι) (e : 0 < ε) : ∀ᶠ A in l, Flat ε (f.upow 𝒰 A) ∧ Indep Y (f.upow 𝒰 A) :=
  ((h.flat e).mono fun _ a => a.map f).and (h.indep Y f)

def Flats.field (S : Flats l) (f : SitedFieldEmbedding E k) : SubField (FieldUltrapower 𝒰 k) where
  Mem Y := ∀ ε > 0, ∀ᶠ A in l, ∃ C, Presents ε (f.upow 𝒰 A) C Y
  top {ι} _ ε e := .of_forall fun A => ⟨⊤, by simpa using (Presents.const (ι := ι) (f.upow 𝒰 A) ⊤).mono e.le⟩
  inf {ι _ X Y} x y ε e := by
    obtain ⟨δ, d, l, l'⟩ := Values.exists_small (Nat.card ι) e
    filter_upwards [x δ d, y δ d, S.eventually f X d, S.eventually f Y d] with A ⟨C, c⟩ ⟨D, d⟩ ⟨a, i⟩ ⟨_, j⟩
    obtain ⟨p, q⟩ := c.inf d a i j
    exact ⟨_, p.trans (mul_le_mul_of_nonneg_left (by linarith) (sub_pos.2 a.pos).le), by linarith⟩
  map {ι _ _ _ g X} x ε e := by
    obtain ⟨δ, d, l, l'⟩ := Values.exists_small (Nat.card ι) e
    filter_upwards [x δ d, S.eventually f X d] with A ⟨C, c⟩ ⟨a, i⟩
    exact ⟨_, (c.mono (by linarith)).excess_map_le_of_presents₂ g, by linarith [c.rk_map a i g]⟩
  comap {_ ι _ _ g X} x ε e := by
    obtain ⟨δ, d, l, l'⟩ := Values.exists_small (Nat.card ι) e
    filter_upwards [x δ d, S.eventually f X d] with A ⟨C, c⟩ ⟨a, i⟩
    exact ⟨_, (c.mono (by linarith)).excess_diagonal_comap_le i g, by linarith [c.rk_comap a i g]⟩
  closed ι _ := isClosed_of_closure_subset fun Y h ε e => by
    obtain ⟨X, x, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos e)
    filter_upwards [x _ (half_pos e), S.eventually f X e, S.eventually f Y e] with A ⟨C, c⟩ i j
    exact ⟨C, (c.near i.2 j.2).mono (by linarith [dist_comm X Y])⟩
  perm_mem g X x ε e := ((S.perm g⁻¹).eventually (x ε e)).mono fun A ⟨C, c⟩ => ⟨GaussianFoundations.perm g C, by simpa using c.perm g⟩

theorem Flats.const (h : Flats l) (X : k.Sub ι) : h.field f (udiag 𝒰 k X) := fun _ e => .of_forall fun _ => ⟨X, (Presents.const _ X).mono e.le⟩

structure IsFunctions (F : SubField (FieldUltrapower 𝒰 E)) : Prop where
  le : (udiag 𝒰 E).range ≤ F
  flats : ∃ (l : _) (h : Flats l), l.NeBot ∧ (∀ᶠ A in l, F A) ∧ F ≤ h.field (.id E)

def fieldOver (F : SubField (FieldUltrapower 𝒰 E)) (f : SitedFieldEmbedding E k) : SubField (FieldUltrapower 𝒰 k) := (udiag 𝒰 k).range ⊔ F.image (f.upow 𝒰)

theorem fieldOver_const (X : k.Sub ι) : fieldOver F f (udiag 𝒰 k X) := SubField.sup_left (SitedFieldEmbedding.range_self _ X)

theorem fieldOver_map {Y : (FieldUltrapower 𝒰 E).Sub ι} (y : F Y) : fieldOver F f (f.upow 𝒰 Y) := SubField.sup_right ⟨Y, y, rfl⟩

theorem fieldOver_le {G : SubField (FieldUltrapower 𝒰 k)} (c : ∀ ⦃ι : Type⦄ [Finite ι] (X : k.Sub ι), G (udiag 𝒰 k X))
    (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y : (FieldUltrapower 𝒰 E).Sub ι⦄, F Y → G (f.upow 𝒰 Y)) : fieldOver F f ≤ G :=
  sup_le ((SitedFieldEmbedding.range_le _).2 c) ((SubField.gc _ _ _).2 m)

namespace IsFunctions

theorem fieldOver_id (S : IsFunctions F) : fieldOver F (.id E) = F :=
  le_antisymm (fieldOver_le (fun _ _ X => S.le (SitedFieldEmbedding.range_self _ X)) (by simp)) fun _ _ _ y => by simpa using fieldOver_map (f := .id E) y

theorem exists_presents (S : IsFunctions F) [Finite α] {Y : α → (FieldUltrapower 𝒰 k).Sub ι} (y : ∀ a, fieldOver F f (Y a)) (c : R.Countable) (e : 0 < ε) :
    ∃ (A : _) (P : Set Site), F A ∧ Flat ε A ∧ P.Countable ∧ Disjoint R P ∧ On P A ∧
      ∀ a, ∃ C, Presents ε (f.upow 𝒰 A) C (Y a) ∧ ∀ U, On U (Y a) → On (U ∪ P) C := by
  obtain ⟨l, h, _, m, le⟩ := S.flats
  replace le : fieldOver F f ≤ h.field f := fieldOver_le (fun _ _ => h.const) fun _ _ Y y ε e => (le y ε e).mono fun A ⟨C, p⟩ => ⟨f C, by simpa using p.emb f⟩
  obtain ⟨δ, d, l, l'⟩ := RankTwoForms.Values.exists_small (Nat.card ι) e
  obtain ⟨A, m, flat, o, h⟩ := (m.and <| (h.flat e).and <| (h.off c).and <| eventually_all.2 fun a => (le (y a) δ d).and (h.eventually f (Y a) d)).exists
  obtain ⟨P, p, c, o⟩ := On.exists_countable o
  refine ⟨A, P, m, flat, c, Set.subset_compl_iff_disjoint_left.1 p, o, fun b => ?_⟩
  obtain ⟨⟨C, h⟩, a, i⟩ := h b
  obtain ⟨C, h, s⟩ := h.exists_on a i
  exact ⟨C, h.mono (by linarith), fun U u => s _ (On.inr (SitedFieldEmbedding.on _ o)) (On.inl u)⟩

end IsFunctions

theorem isFunctions_surf (S : Surf E) : IsFunctions S.V.field :=
  have t {ε} := S.eventually_serves (ε := ε) ∅ Set.countable_empty
  ⟨S.const_le, S.flats, ⟨fun e => (t e).mono fun _ h => ⟨h.3.1, h.3.2⟩, fun c => (S.eventually_serves ∅ c one_pos).mono fun _ h => h.2, S.tendsto_perm_flats⟩,
    inferInstance, (t one_pos).mono fun _ h => h.1, fun _ _ _ y ε e => (S.fieldOver_le_presented (f := .id E) (S.fieldOver_id.ge y) ε e).mono fun _ ⟨C, h⟩ => ⟨C, h.1, h.2⟩⟩

end RankTwoForms.Hybrid.MultiSurfaceFunctions
