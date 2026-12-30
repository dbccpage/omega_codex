import Gln.Reciprocity.FontaineMazur.Ground.Limit.Basic

noncomputable section

open Filter

namespace FontaineMazurTheory.Scales

variable {ι : Type} {c : Scales ι} {s : Set ι} (hs : s ∈ c.filter)

def restrict : Scales s where
  filter := c.filter.comap Subtype.val_injective (by simpa using hs)
  factor i := c.factor i
  factor_pos i := c.factor_pos i
  exists_tendsto := c.exists_tendsto.elim fun _ h => ⟨_, h.comp tendsto_comap⟩

theorem map_restrict : map Subtype.val ((restrict hs).filter : Filter s) = c.filter :=
  map_comap_of_mem (by simpa using hs)

theorem eventually_of_restrict {p : ι → Prop} (h : ∀ᶠ i : s in (restrict hs).filter, p i) :
    ∀ᶠ i in c.filter, p i := map_restrict hs ▸ h

private theorem extend {X : ι → Type} (x₀ : ∀ i, X i) (x : ∀ i : s, X i) :
    ∃ y : ∀ i, X i, x = fun i : s => y i := by
  classical exact ⟨fun i => if h : i ∈ s then x ⟨i, h⟩ else x₀ i, by simp⟩

variable {Λ : ι → DepthSpace} {Λ' : DepthSpace}

def DepthLimit.restrict (D : c.DepthLimit Λ Λ') : (restrict hs).DepthLimit (fun i => Λ i) Λ' where
  Lim δ δ' := ∃ η, D.Lim η δ' ∧ δ = fun i : s => η i
  exists_lim {δ C} h := by
    obtain ⟨η, rfl⟩ := extend (X := fun i => Λ i) 0 δ
    exact ⟨_, η, D.lim_of_norm_le (C := C) (eventually_of_restrict hs h), rfl⟩
  exists_family δ' := (D.exists_family δ').elim fun _ h => ⟨_, _, h, rfl⟩
  add := by rintro _ _ _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩; exact ⟨_, h.add k, rfl⟩
  smul := by rintro _ _ a ⟨_, h, rfl⟩; exact ⟨_, h.smul a, rfl⟩
  inf := by rintro _ _ _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩; exact ⟨_, h.inf k, rfl⟩
  tendsto_size := by rintro _ _ ⟨_, h, rfl⟩; exact h.tendsto_size.comp (map_restrict hs).le

variable {D : c.DepthLimit Λ Λ'}

def BundleLimit.restrict {E : ∀ i, Bundle (Λ i)} {E' : Bundle Λ'} (A : c.BundleLimit D E E') :
    (restrict hs).BundleLimit (D.restrict hs) (fun i => E i) E' where
  SubLim S S' := ∃ T, A.SubLim T S' ∧ S = fun i : s => T i
  LatLim Y Y' := ∃ Z, A.LatLim Z Y' ∧ Y = fun i : s => Z i
  bot := ⟨_, .bot, rfl⟩
  top := ⟨_, .top, rfl⟩
  sup := by rintro _ _ _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩; exact ⟨_, h.sup k, rfl⟩
  inf := by rintro _ _ _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩; exact ⟨_, h.inf k, rfl⟩
  tendsto_val := by rintro _ _ ⟨_, h, rfl⟩; exact h.tendsto_val.comp (map_restrict hs).le
  exists_family S' := (A.exists_family S').elim fun _ h => ⟨_, _, h, rfl⟩
  exists_of_approx {S} h := by
    obtain ⟨S, rfl⟩ := extend (X := fun i => (E i).Sub) ⊥ S
    refine (A.exists_of_approx fun ε pos => ?_).imp fun _ h => ⟨S, h, rfl⟩
    obtain ⟨_, T', ⟨T, l, rfl⟩, near⟩ := h ε pos
    exact ⟨T, T', l, eventually_of_restrict hs near⟩
  exists_of_degGE {S a} h := by
    obtain ⟨S, rfl⟩ := extend (X := fun i => (E i).Sub) ⊥ S
    obtain ⟨S', l, le⟩ := A.exists_of_degGE (S := S) (a := a) (eventually_of_restrict hs h)
    exact ⟨S', ⟨S, l, rfl⟩, le⟩
  exists_best h := by
    obtain ⟨S, l, fin, lim⟩ := A.exists_best h
    exact ⟨_, ⟨S, l, rfl⟩, fun i => fin i, lim.comp (map_restrict hs).le⟩
  lat_o := ⟨_, .o, rfl⟩
  lat_sup := by rintro _ _ _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩; exact ⟨_, h.sup k, rfl⟩
  lat_inf := by rintro _ _ _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩; exact ⟨_, h.inf k, rfl⟩
  lat_vadd := by rintro _ _ _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩; exact ⟨_, k.vadd h, rfl⟩
  lat_cut := by rintro _ _ _ _ _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩ ⟨_, l, rfl⟩; exact ⟨_, h.cut k l, rfl⟩
  lat_tendsto_val := by rintro _ _ ⟨_, h, rfl⟩; exact h.tendsto_val.comp (map_restrict hs).le
  lat_congr := by
    rintro _ _ Z ⟨_, h, rfl⟩ near
    obtain ⟨Z, rfl⟩ := extend (fun i => (E i).o) Z
    exact ⟨Z, h.of_near (by rw [← map_restrict hs]; exact near), rfl⟩
  lat_exists_family Y' := (A.lat_exists_family Y').elim fun _ h => ⟨_, _, h, rfl⟩
  lat_exists_lim := by
    rintro _ _ Y ⟨_, h, rfl⟩ bounded
    obtain ⟨Y, rfl⟩ := extend (fun i => (E i).o) Y
    exact ⟨_, Y, .of_boundedBy h (eventually_of_restrict hs bounded), rfl⟩

def GroundLimit.restrict {G : ∀ i, Ground (Λ i)} {G' : Ground Λ'} (L : c.GroundLimit D G G') :
    (restrict hs).GroundLimit (D.restrict hs) (fun i => G i) G' where
  toBundleLimit := L.toBundleLimit.restrict hs
  rename f := by
    constructor <;> rintro _ _ ⟨_, h, rfl⟩
    exacts [⟨_, (L.rename f).sub h, rfl⟩, ⟨_, (L.rename f).lat h, rfl⟩]
  tensor := by
    constructor
    · rintro _ _ ⟨_, h, rfl⟩; exact ⟨_, L.tensor.left h, rfl⟩
    · rintro _ _ ⟨_, h, rfl⟩; exact ⟨_, L.tensor.right h, rfl⟩
    · rintro _ _ _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩; exact ⟨_, L.tensor.lat h k, rfl⟩

end FontaineMazurTheory.Scales
