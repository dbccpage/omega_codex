import Gln.GaussianModel.RationalPoints.ProfileCalculus.Profile
import Gln.GaussianModel.RationalPoints.Scalars.Defs
import Gln.GaussianModel.Foundations.Defs.FactorExchange
import Gln.GaussianModel.Foundations.Zeros.Main
import Gln.GaussianModel.Foundations.Graphs.Main
import Gln.GaussianModel.Foundations.Graphs.Heights.Main
import Gln.GaussianModel.Foundations.Graphs.Boxes.Main
import Gln.GaussianModel.Foundations.Fibres.Main
import Gln.GaussianModel.Foundations.MovingDivisors.Main
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.Main

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Rules Filter Topology Points
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ]

namespace Curve

class Equipped (k : Type) [Field k] [Module k L.M] [Scalars k L] (c : Curve L Z) : Prop extends c.C.toClass.HasScalars k where
  swaps : c.C.HasSwaps

class Spectral (c : Curve L Z) where
  κ : MeasureTheory.Measure Z
  S : Zeros.Spectrum Z
  solved : Cross.Solved c.square κ S

variable (c : Curve L Z)

def spectrum [c.Spectral] : Zeros.Spectrum Z := Spectral.S c
theorem solved [c.Spectral] : Cross.Solved c.square (Spectral.κ c) c.spectrum := Spectral.solved

instance {k : Type} [Field k] [Module k L.M] [Scalars k L] [h : c.C.toClass.HasScalars k] : c.Alg.HasScalars k :=
  h.mono fun _ _ _ => c.alg_of_const

end Curve

namespace Points

structure Axis (c : Curve L Z) where
  frame : Frame c
  g : Equiv.Perm Site

namespace Axis
variable {c : Curve L Z} (F : Axis c) {A B X : L.Sub ι}

def factor : Factor c.square := F.frame.factor.copy F.g

abbrev n : ℕ := F.frame.k
def width : ℝ := F.n
def sites : Set Site := F.factor.sites
def T (w : ℝ) : L.Sub Unit := F.factor.T w

def copy (g : Equiv.Perm Site) : Axis c := ⟨F.frame, g * F.g⟩

def Off : Class L := c.Alg ⊓ On F.sitesᶜ

def K : (Z → ℝ) → L.Sub Unit := extended F.factor.K

def value (y : c.Point) : (Z → ℝ) → L.Sub Unit := extended fun φ => perm F.g (F.frame.van (y.graph φ))

def Ideal (J : L.Sub Unit) (d : ℝ) : Prop := (J, d) ∈ closure (Set.range fun D => (F.factor.van D, c.square.degree D))

@[simp] theorem factor_width : F.factor.width = F.width := rfl
@[simp] theorem factor_sites : F.factor.sites = F.sites := rfl
@[simp] theorem factor_T : F.factor.T = F.T := rfl
theorem width_pos : 0 < F.width := F.factor.width_pos
theorem countable : F.sites.Countable := F.factor.countable

def σ : Sections c.C c.A := c.σ.copy F.g
def Φ : L.Sub (Fin F.n ⊕ Unit) := perm F.g F.frame.Φ

def S : Set Site := F.g '' F.frame.S

def put (U : L.Sub (Fin F.n × ι)) : L.Sub ι := pack (packAlong ι F.Φ) (U.reindex (.prodComm ..))

def sec (B : L.Sub ι) : L.Sub ι := F.put (F.σ.Γ F.n (sheaf B))

theorem sites_eq : F.sites = F.σ.sites ∪ F.S := Set.image_union ..
theorem packing : IsPacking F.Φ := F.frame.packing.perm _
theorem const_Φ : c.C F.Φ := c.const_perm.2 F.frame.const
theorem on_Φ : On F.S F.Φ := On.image F.frame.on _
theorem disjoint_S : Disjoint F.S F.σ.sites := (Set.disjoint_image_iff F.g.injective).2 F.frame.disjoint
theorem sub_σ : F.sitesᶜ ⊆ F.σ.sitesᶜ := by simp [sites_eq]
theorem sub_S : F.sitesᶜ ⊆ F.Sᶜ := by simp [sites_eq]
theorem dom (h : F.Off B) : F.σ.Dom (sheaf B) := F.σ.dom_sheaf (c.reg_of_alg h.1) (On.mono h.2 F.sub_σ)
theorem indep_Φ (o : On F.Sᶜ X) : Indep X F.Φ := (On.indep_compl F.on_Φ o).symm

theorem off_σ (o : On F.sitesᶜ B) : On F.Sᶜ (F.σ.Γ F.n (sheaf B)) :=
  On.mono (F.σ.on_Γ (lies_sheaf o)) (Set.union_subset F.disjoint_S.subset_compl_left F.sub_S)

section
variable {U V : L.Sub (Fin F.n × ι)}

theorem place_inf₂ : F.put (U ⊓ V) = F.put U ⊓ F.put V := (F.packing.along ι).pack_inf (U.reindex _) (V.reindex _)
theorem factorSubspace_mono (l : U ≤ V) : F.put U ≤ F.put V := pack_mono (comap_mono _ l)

theorem factorSubspace_comap (f : Mat κ ι) : F.put (U.comap (f.right _)) = (F.put U).comap f := by
  rw [put, put, ← F.packing.pack_comap]; congr 1; ext; simp

theorem place_left_eq_pack (Q : L.Sub (Fin F.n)) : F.put (Q.left ι) = (pack F.Φ Q).pow ι := by
  rw [put, ← F.packing.pack_right]; congr 1; ext; simp

theorem place_right_eq_self (o : On F.Sᶜ X) : F.put (X.right _) = X := by
  refine .trans ?_ (F.packing.pack_left (F.indep_Φ o)); rw [put]; congr 1; ext; simp

theorem rank_place (o : On F.Sᶜ U) : F.width * rk (F.put U) = rk U := by
  rw [put, F.packing.rk_packAlong (F.indep_Φ (by in_class)), rk_reindex, Nat.card_fin]; exact mul_div_cancel₀ _ F.width_pos.ne'

theorem place_sup (o : On F.Sᶜ U) (o' : On F.Sᶜ V) : F.put (U ⊔ V) = F.put U ⊔ F.put V := by
  simp only [put, reindex_eq_map, Lin.Sub.map_sup]
  exact (F.packing.along ι).pack_sup (F.indep_Φ (by in_class)).base (F.indep_Φ (by in_class)).base

end

theorem rk_sec (h : F.Off B) (b : Bdl B) : F.width * rk (F.sec B) = h0 ⊥ B F.width := by
  rw [sec, F.rank_place (F.off_σ h.2), F.σ.rk_Γ (F.dom h), H0_bot_sheaf b]; rfl

theorem sec_le (b : (F.Off ⊓ Bdl) B) (x : (F.Off ⊓ Bdl) X) (h : h0 ⊥ (B ⊔ X) F.width ≤ h0 ⊥ X F.width) : F.sec B ≤ F.sec X := by
  have s := Class.sup _ b x
  have m {Y} (y : F.Off Y) l : F.sec Y ≤ F.sec (B ⊔ X) := F.factorSubspace_mono (F.σ.Γ_mono (F.dom y) (F.dom s.1) (sheaf_mono s.2 l))
  refine (m b.1 le_sup_left).trans (eq_of_le_of_rk_le (m x.1 le_sup_right) (le_of_mul_le_mul_left ?_ F.width_pos)).ge
  rwa [F.rk_sec s.1 s.2, F.rk_sec x.1 x.2]

theorem exists_greatest (A : L.Sub ι) : ∃ X, ((F.Off ⊓ Bdl) X ∧ X ≤ A) ∧ ∀ B, (F.Off ⊓ Bdl) B → B ≤ A → F.sec B ≤ F.sec X := by
  let S : Super (L.Sub ι) := {
    P X := F.Off X ∧ (inside A).P X
    d := (inside A).d
    nonempty := ⟨⊥, by simp [inside]⟩
    sup h k := ⟨F.Off.sup h.1 k.1, (inside A).sup h.2 k.2⟩
    inf h k := ⟨F.Off.inf h.1 k.1, (inside A).inf h.2 k.2⟩
    super h k := (inside A).super h.2 k.2
    bounded := (inside A).bounded.imp fun _ h X k => h X k.2
    closed t := by simp only [and_assoc]; exact ((c.closed_alg ι).inter (On.closed F.sitesᶜ ι)).inter ((inside A).closed t) }
  obtain ⟨p, x, l⟩ := S.best_mem F.width
  refine ⟨_, ⟨⟨p, x⟩, l⟩, fun B b l' => F.sec_le b ⟨p, x⟩ ?_⟩
  have g := (F.Off ⊓ Bdl).sup b ⟨p, x⟩; have s := isSubbundlePair_bot g.2
  refine le_trans (le_of_eq ?_) (((S.le_H ⟨⟨c.reg_le_alg (Constants.regular_step s (by simp) (c.reg_of_alg g.1.1) (-F.width)),
    on_step s (by simp) g.1.2 _⟩, bundle_step s _, (step_le s _).trans (sup_le l' l)⟩ F.width).trans_eq (S.H_eq _)).trans (le_h0_bot x le_rfl _))
  simpa [S, inside] using h0_step s (-F.width)

def sections (A : L.Sub ι) : L.Sub ι := F.sec (F.exists_greatest A).choose

theorem le_sections (b : (F.Off ⊓ Bdl) B) (l : B ≤ A) : F.sec B ≤ F.sections A := (F.exists_greatest A).choose_spec.2 B b l
theorem exists_sections (A : L.Sub ι) : ∃ B, ((F.Off ⊓ Bdl) B ∧ B ≤ A) ∧ F.sections A = F.sec B := ⟨_, (F.exists_greatest A).choose_spec.1, rfl⟩

theorem sec_comap (b : (F.Off ⊓ Bdl) B) (f : Mat κ ι) : F.sec (B.comap f) = (F.sec B).comap f := by
  rw [sec, sheaf_comap f b.2, F.σ.Γ_comap _ f (F.dom b.1), F.factorSubspace_comap, sec]

theorem sec_const (h : c.C X) (o : On F.sitesᶜ X) : F.sec X = X := by
  rw [sec, F.σ.Γ_const _ h (On.mono o F.sub_σ), F.place_right_eq_self (On.mono o F.sub_S)]

@[irreducible] def Γ : Lax L L where
  toFun := F.sections
  map_top := top_unique ((F.sec_const (Class.top _) (Class.top _)).ge.trans (F.le_sections (Class.top _) le_rfl))
  map_bot := (F.exists_sections ⊥).elim fun _ h => by rw [h.2, le_bot_iff.1 h.1.2, F.sec_const (Class.bot _) (Class.bot _)]
  le_comap {_ _ _ _ f A _} l := by
    obtain ⟨B, ⟨b, k⟩, e⟩ := F.exists_sections A
    have m := Class.map (f := f) _ b
    have s := Class.comap (f := f) _ m
    grw [e, ← F.le_sections m (map_le_iff.2 (k.trans l)), ← F.sec_comap m]
    exact F.sec_le b s (by rw [sup_eq_right.2 (map_le_iff.1 le_rfl)])

theorem le_Γ (h : F.Off B) (b : Bdl B) (l : B ≤ A) : F.sec B ≤ F.Γ A := by unfold Γ; exact F.le_sections ⟨h, b⟩ l

theorem exists_Γ (A : L.Sub ι) : ∃ B, F.Off B ∧ Bdl B ∧ B ≤ A ∧ F.Γ A = F.sec B := by
  unfold Γ; exact (F.exists_sections A).imp fun _ h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem Γ_eq_sec (h : F.Off B) (b : Bdl B) (l : B ≤ A) (e : h0 ⊥ B F.width = h0 ⊥ A F.width) : F.Γ A = F.sec B := by
  obtain ⟨X, o, x, k, q⟩ := F.exists_Γ A
  exact (q.trans_le (F.sec_le ⟨o, x⟩ ⟨h, b⟩ (e ▸ h0_bot_mono (sup_le k l) le_rfl))).antisymm (F.le_Γ h b l)

theorem sections_eq_factorSubspace (h : F.Off B) (b : Bdl B) : F.Γ B = F.put (F.σ.Γ F.n (sheaf B)) := F.Γ_eq_sec h b le_rfl rfl

theorem T_eq_pack (w : ℝ) : F.T w = pack F.Φ (F.σ.T F.n w) := Hom.map_pack _

end Axis
end Points
end GaussianFoundations
