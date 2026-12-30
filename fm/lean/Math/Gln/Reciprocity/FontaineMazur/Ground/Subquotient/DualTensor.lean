import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Dual
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor
import Gln.Reciprocity.FontaineMazur.Ground.Product.Subspaces
import Gln.Reciprocity.FontaineMazur.Ground.Limit.DegreesAndSlopes

noncomputable section

open Filter hiding map_sup map_inf map_top map_bot
open Topology MetricLattice

namespace FontaineMazurTheory

variable {Λ Λ' : DepthSpace}

section

variable {E F P E' F' P' : Bundle Λ} (a : Dual E E') (b : Dual F F') (c : Dual P P')

def Dual.conj (f : BoundedLatticeHom E.Sub F.Sub) : BoundedLatticeHom E'.Sub F'.Sub where
  toFun S := b.sub (f (a.symm.sub S))
  map_sup' _ _ := by simp only [Dual.sub_sup, map_inf, Dual.sub_inf]
  map_inf' _ _ := by simp only [Dual.sub_sup, map_sup, Dual.sub_inf]
  map_top' := by simp
  map_bot' := by simp

@[simp] theorem Dual.conj_sub (f : BoundedLatticeHom E.Sub F.Sub) (S : E.Sub) :
    a.conj b f (a.sub S) = b.sub (f S) := congrArg (fun S => b.sub (f S)) (a.symm_sub_sub S)

def Dual.latConj (f : LatticeHom E.Lat F.Lat) : LatticeHom E'.Lat F'.Lat where
  toFun Y := b.lat (f (a.symm.lat Y))
  map_sup' _ _ := by simp only [Dual.lat_sup, map_inf, Dual.lat_inf]
  map_inf' _ _ := by simp only [Dual.lat_sup, map_sup, Dual.lat_inf]

theorem Dual.latConj_apply (f : LatticeHom E.Lat F.Lat) (Y : E'.Lat) :
    a.latConj b f Y = b.lat (f (a.symm.lat Y)) := rfl

def Embedding.onDuals (e : Embedding E F) : Embedding E' F' where
  sub := a.conj b e.sub
  lat := a.latConj b e.lat
  val_sub := by simp [a.sub.surjective.forall, e.dim_eq]
  val_lat := by simp [Dual.latConj_apply]
  lat_o := by simp [Dual.latConj_apply]
  lat_vadd := by simp [Dual.latConj_apply]
  lat_cut := by
    simp [a.sub.surjective.forall, a.lat.surjective.forall, Dual.latConj_apply, Dual.cut_sub, e.lat_cut]
  finDeg_sub := by simpa [a.sub.surjective.forall] using fun _ => e.finDeg_sub
  deg_sub {S} h := by
    obtain ⟨S, rfl⟩ := a.sub.surjective S
    rw [a.finDeg_sub] at h
    rw [Dual.conj_sub, b.deg_sub (e.finDeg_sub h), a.deg_sub h, e.deg_sub h, ← e.deg_sub .top, map_top]
  lat_slopesLE := by
    simp only [a.sub.surjective.forall, a.lat.surjective.forall, Dual.latConj_apply, Dual.conj_sub,
      Dual.symm_lat_lat, Dual.lat_slopesLE_iff]
    exact fun _ _ _ _ h => e.slopesGE h

private theorem sup_lat (t : Tensor E F P) (Y Y' : E.Lat) (Z : F.Lat) :
    t.lat (Y ⊔ Y') Z = t.lat Y Z ⊔ t.lat Y' Z := by
  refine (eq_of_le_of_val_le ((Monotone.of_map_inf (f := (t.lat · Z)) (t.inf_lat · · Z)).le_map_sup Y Y') ?_).symm
  have := val_sup_add_val_inf (t.lat Y Z) (t.lat Y' Z)
  simp only [← t.inf_lat, t.val_lat] at this ⊢
  linear_combination F.dim * val_sup_add_val_inf Y Y' - this

private theorem lat_sup (t : Tensor E F P) (Y : E.Lat) (Z Z' : F.Lat) :
    t.lat Y (Z ⊔ Z') = t.lat Y Z ⊔ t.lat Y Z' := sup_lat t.swap Z Z' Y

def Tensor.onDuals (t : Tensor E F P) : Tensor E' F' P' where
  left := a.conj c t.left
  right := b.conj c t.right
  val_inf := by
    simp only [a.sub.surjective.forall, b.sub.surjective.forall, Dual.conj_sub, ← Dual.sub_sup, Dual.val_sub]
    exact t.dim_sub_val_sup
  lat Y Z := c.lat (t.lat (a.symm.lat Y) (b.symm.lat Z))
  lat_o := by simp
  inf_lat _ _ _ := by rw [Dual.lat_inf, FontaineMazurTheory.sup_lat, Dual.lat_sup]
  lat_inf _ _ _ := by rw [Dual.lat_inf, FontaineMazurTheory.lat_sup, Dual.lat_sup]
  vadd_lat := by simp
  lat_vadd := by simp
  val_lat _ _ := by simp [a.dim_eq, b.dim_eq]; ring
  cut_left := by
    simp only [a.sub.surjective.forall, a.lat.surjective.forall, Dual.conj_sub, Dual.cut_sub, Dual.symm_lat_lat,
      t.inf_lat, ← t.cut_left, FontaineMazurTheory.sup_lat, implies_true]
  cut_right := by
    simp only [b.sub.surjective.forall, b.lat.surjective.forall, Dual.conj_sub, Dual.cut_sub, Dual.symm_lat_lat,
      t.lat_inf, ← t.cut_right, FontaineMazurTheory.lat_sup, implies_true]
  finDeg_left := by simpa [a.sub.surjective.forall] using fun _ => t.finDeg_left
  finDeg_right := by simpa [b.sub.surjective.forall] using fun _ => t.finDeg_right
  lat_deg_inf := by
    simp only [a.sub.surjective.forall, b.sub.surjective.forall, a.lat.surjective.forall, b.lat.surjective.forall,
      Dual.conj_sub, Dual.symm_lat_lat, Dual.finDeg_sub, ← Dual.sub_sup, Dual.val_sub]
    intro Y Z S T hS hT
    rw [c.lat_deg_sub _ ((t.finDeg_left hS).sup (t.finDeg_right hT)), a.lat_deg_sub _ hS, b.lat_deg_sub _ hT]
    have h₁ := t.lat_deg_inf Y Z hS .top
    have h₂ := t.lat_deg_inf Y Z .top hT
    have h₃ := t.lat_deg_inf Y Z .top .top
    simp only [map_top, inf_top_eq, top_inf_eq, Bundle.val_top] at h₁ h₂ h₃
    linarith [t.lat_deg_inf Y Z hS hT, t.lat_deg_sup Y Z hS hT]
  lat_deg_sup Y Z := by
    simp only [a.sub.surjective.forall, b.sub.surjective.forall, Dual.conj_sub, Dual.finDeg_sub, ← Dual.sub_sup,
      ← Dual.sub_inf]
    intro S T hS hT
    have l := t.finDeg_left hS
    have r := t.finDeg_right hT
    rw [c.lat_deg_sub _ l, c.lat_deg_sub _ r, c.lat_deg_sub _ (l.sup r), c.lat_deg_sub _ (l.inf r)]
    linarith [t.lat_deg_sup (a.symm.lat Y) (b.symm.lat Z) hS hT]
  lat_slopesLE := by
    simp only [a.sub.surjective.forall, b.sub.surjective.forall, a.lat.surjective.forall, b.lat.surjective.forall,
      Dual.conj_sub, Dual.symm_lat_lat, ← Dual.sub_sup, ← Dual.sub_inf, Dual.lat_slopesLE_iff, neg_add]
    intro Y Z S S' T T' x y hS hT
    have := (t.slopesGE (h := (t.lat Y Z).deg) hS hT).sup_of_le
      ((t.finDeg_left hS.finDeg_left).sup (t.finDeg_right hT.finDeg_left)) (sup_le_sup inf_le_left inf_le_right)
    rwa [sup_comm (t.left S), sup_inf_assoc_of_le _ (le_sup_of_le_right (t.right_mono hT.le)), t.left_inf_sup,
      inf_of_le_right hS.le, ← sup_assoc, sup_comm (t.right T'), sup_comm (_ ⊔ _)]

end

namespace Scales

variable {ι : Type} {c : Scales ι} {Λs : ι → DepthSpace} {D : c.DepthLimit Λs Λ'}
  {E F : ∀ i, Bundle (Λs i)} {E' F' : Bundle Λ'}

def BundleLimit.onDuals [c.IsTame E] (L : c.BundleLimit D E E') (d : ∀ i, Dual (F i) (E i)) (d' : Dual F' E') :
    c.BundleLimit D F F' where
  SubLim S S' := L.SubLim (fun i => (d i).sub (S i)) (d'.sub S')
  LatLim Y Y' := L.LatLim (fun i => (d i).lat (Y i)) (d'.lat Y')
  bot := by simpa using L.top
  top := by simpa using L.bot
  sup h k := by simpa only [Dual.sub_sup] using h.inf k
  inf h k := by simpa only [Dual.sub_inf] using h.sup k
  tendsto_val h := by simpa [(d _).dim_eq, d'.dim_eq] using L.tendsto_dim.sub h.tendsto_val
  exists_family S' := (L.exists_family (d'.sub S')).elim fun S h => ⟨fun i => (d i).symm.sub (S i), by simpa⟩
  exists_of_approx {S} h := d'.sub.surjective.exists.1 <| L.exists_of_approx fun ε pos => by
    obtain ⟨T, T', lim, near⟩ := h ε pos
    exact ⟨_, _, lim, by simpa using near⟩
  exists_of_degGE {S a} h := by
    have le : ∀ᶠ i in c.filter, ((d i).sub (S i)).DegGE (a * c.factor i + (⊤ : (E i).Sub).deg) :=
      h.mono fun i h => by simpa [Dual.degGE_sub_iff, (d i).deg_top]
    have lim := (c.tendsto_mul_div a).add L.best_top.tendsto_deg
    simp only [← add_div] at lim
    obtain ⟨S', hS, -⟩ := L.exists_of_degGE <|
      (le.and (c.eventually_ge_of_tendsto_div lim (sub_one_lt _))).mono fun i h => ⟨h.1.1, h.2.trans h.1.2⟩
    obtain ⟨S', rfl⟩ := d'.sub.surjective S'
    exact ⟨S', hS, by simpa [Dual.degGE_sub_iff, d'.deg_top] using hS.degGE_of_tendsto le lim⟩
  exists_best {S'} h := by
    obtain ⟨S, hS, fin, lim⟩ := L.exists_best (d'.finDeg_sub.2 h)
    refine ⟨fun i => (d i).symm.sub (S i), by simpa, by simpa, ?_⟩
    simpa [Dual.deg_sub _ (fin _), d'.deg_sub h, d'.deg_top, sub_div] using lim.sub L.best_top.tendsto_deg
  lat_o := by simpa using L.lat_o
  lat_sup h k := by simpa only [Dual.lat_sup] using h.inf k
  lat_inf h k := by simpa only [Dual.lat_inf] using h.sup k
  lat_vadd h k := by simpa using k.vadd h.neg
  lat_cut h hY hZ := by
    have key {Λ : DepthSpace} {F E : Bundle Λ} (d : Dual F E) (S : F.Sub) (Y Z) :
        d.lat (S.cut Y Z) = (d.sub S).cut (d.lat Y ⊔ d.lat Z) (d.lat Y) ⊓ d.lat Z :=
      d.symm.lat.injective (by rw [← Dual.cut_sub]; simp)
    simpa only [key] using (h.cut (hY.sup hZ) hY).inf hZ
  lat_tendsto_val h := by simpa [neg_div] using h.tendsto_val.neg
  lat_congr h near := h.of_near (by simpa using near)
  lat_exists_family Y' := (L.lat_exists_family (d'.lat Y')).elim fun Y h => ⟨fun i => (d i).symm.lat (Y i), by simpa⟩
  lat_exists_lim h le := d'.lat.surjective.exists.1 <| L.lat_exists_lim h (by simpa using le)

end Scales

theorem exists_perp (n : ℕ) : ∃ p : Submodule ℚ (Fin n → ℚ) → Submodule ℚ (Fin n → ℚ), p ⊥ = ⊤ ∧ p ⊤ = ⊥ ∧
    (∀ U V, p (U ⊔ V) = p U ⊓ p V) ∧ (∀ U V, p (U ⊓ V) = p U ⊔ p V) ∧
    ∀ U : Submodule ℚ (Fin n → ℚ), Module.finrank ℚ U + Module.finrank ℚ (p U) = n := by
  have e := (Pi.basisFun ℚ (Fin n)).toDualEquiv.symm
  refine ⟨fun U => U.dualAnnihilator.map e.toLinearMap, by simp, by simp, fun U V => ?_, fun U V => ?_, fun U => ?_⟩
  · exact (congrArg _ (Submodule.dualAnnihilator_sup_eq U V)).trans (Submodule.map_inf _ e.injective)
  · exact (congrArg _ (Subspace.dualAnnihilator_inf_eq U V)).trans (Submodule.map_sup ..)
  · exact (congrArg _ (e.finrank_map_eq _)).trans ((Subspace.finrank_add_finrank_dualAnnihilator_eq U).trans (by simp))

end FontaineMazurTheory
