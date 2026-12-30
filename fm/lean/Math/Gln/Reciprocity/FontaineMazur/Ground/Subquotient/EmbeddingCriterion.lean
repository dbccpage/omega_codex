import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree
import Gln.Reciprocity.FontaineMazur.Ground.Slope.HarderNarasimhanSteps

noncomputable section

open Filter Topology MetricLattice

namespace FontaineMazurTheory

open Bundle

section

variable {L L' : Type*} [Lattice L] [ValuedLattice L] [Lattice L'] [ValuedLattice L']

theorem exists_latticeHom_of_rel {R : L → L' → Prop} (total : ∀ a, ∃ b, R a b)
    (sup : ∀ {a b a' b'}, R a b → R a' b' → R (a ⊔ a') (b ⊔ b')) (hval : ∀ {a b}, R a b → val b = val a) :
    ∃ f : LatticeHom L L', (∀ a, R a (f a)) ∧ ∀ {a b}, R a b → f a = b := by
  choose f hf using total
  have unique {a b} (h : R a b) : f a = b := by
    have e := hval (sup (hf a) h)
    rw [sup_idem] at e
    exact (eq_of_le_of_val_le le_sup_left (e.trans (hval (hf a)).symm).le).trans
      (eq_of_le_of_val_le le_sup_right (e.trans (hval h).symm).le).symm
  have hsup (a b) := unique (sup (hf a) (hf b))
  refine ⟨⟨⟨f, hsup⟩, fun a b => eq_of_le_of_val_le ((Monotone.of_map_sup hsup).map_inf_le a b) ?_⟩, hf, unique⟩
  have := val_sup_add_val_inf (f a) (f b)
  simp only [← hsup, hval (hf _)] at this ⊢
  linarith [val_sup_add_val_inf a b]

end

variable {Λ : DepthSpace} {E F : Bundle Λ} {S' S X : E.Sub} {δ : Λ}

def flagLat (S' S : E.Sub) (δ : Λ) (Y : E.Lat) : E.Lat := S'.cut (δ +ᵥ Y) (S.cut Y (-δ +ᵥ Y))

section

variable (h : 0 ≤ δ) (Y : E.Lat)
include h

theorem flagLat_deg_of_le (le : X ≤ S') : (flagLat S' S δ Y).deg X = Y.deg X + size δ * val X := by
  rw [flagLat, Lat.deg, Sub.cut_vol_of_le le ((Sub.cut_le _ (Y.neg_vadd_le h)).trans (Y.le_vadd h)), ← Lat.deg,
    Lat.vadd_deg]

theorem flagLat_deg_of_ge (le : S' ≤ S) (ge : S' ≤ X) :
    (flagLat S' S δ Y).deg X = (S.cut Y (-δ +ᵥ Y)).deg X + size δ * val S' := by
  rw [flagLat, Lat.deg, Sub.cut_vol_of_ge ge, inf_eq_right.2 ((Sub.cut_le _ (Y.neg_vadd_le h)).trans (Y.le_vadd h)),
    Sub.cut_vol_of_le le (Y.neg_vadd_le h), Lat.vadd_vol, Lat.deg]
  ring

theorem flagLat_deg_of_mem (ge : S' ≤ X) (le : X ≤ S) : (flagLat S' S δ Y).deg X = Y.deg X + size δ * val S' := by
  rw [flagLat_deg_of_ge h Y (ge.trans le) ge, Lat.deg, Sub.cut_vol_of_le le (Y.neg_vadd_le h), Lat.deg]

end

theorem SlopesLE.exists_flagLat_deg_le {Y : E.Lat} (h : SlopesLE Y.deg S' S 0) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : Λ, 0 ≤ δ ∧ ∀ X : E.Sub, X.FinDeg → (flagLat S' S δ Y).deg X ≤ Y.deg S' + size δ * val S' + ε := by
  obtain ⟨t, ht, small⟩ := ((eventually_ge_atTop 0).and (((tendsto_slopeExcess Y.deg (.top h.finDeg_right)).add
    ((tendsto_slopeDeficit Y.deg (.bot h.finDeg_left)).comp tendsto_neg_atTop_atBot)).eventually_le_const
    (u := ε) (by simpa))).exists
  obtain ⟨δ, hδ, rfl⟩ := exists_size_eq Λ ht
  refine ⟨δ, hδ, fun X hX => ?_⟩
  have fin := hX.inf h.finDeg_right
  have mid : X ⊓ S ⊔ S' ≤ S := sup_le inf_le_right h.le
  have h₁ := (flagLat S' S δ Y).deg_supermodular hX h.finDeg_right
  have h₂ := (flagLat S' S δ Y).deg_supermodular fin h.finDeg_left
  have h₃ := le_slopeExcess Y.deg (size δ) (hX.sup h.finDeg_right) le_sup_right le_top
  have h₄ := le_slopeDeficit Y.deg (-size δ) (fin.inf h.finDeg_left) bot_le inf_le_right
  have h₅ := h.bound (fin.sup h.finDeg_left) le_sup_right mid
  rw [flagLat_deg_of_mem hδ Y h.le le_rfl, flagLat_deg_of_ge hδ Y h.le (le_sup_of_le_right h.le)] at h₁
  rw [flagLat_deg_of_le hδ Y le_rfl, flagLat_deg_of_le hδ Y inf_le_right, flagLat_deg_of_mem hδ Y le_sup_right mid] at h₂
  have h₆ : (S.cut Y (-δ +ᵥ Y)).deg (X ⊔ S) = Y.deg (X ⊔ S) - size δ * (val (X ⊔ S) - val S) := by
    simp only [Lat.deg, Sub.cut_vol_of_ge le_sup_right, inf_eq_right.2 (Y.neg_vadd_le hδ), Lat.vadd_vol, size_neg]
    ring
  rw [Function.comp_apply] at small
  linarith

theorem exists_embedding_of_deg_le (sub : LatticeHom E.Sub F.Sub) (lat : LatticeHom E.Lat F.Lat)
    (dim : F.dim = E.dim) (val_sub : ∀ S, val (sub S) = val S) (val_lat : ∀ Y, val (lat Y) = val Y)
    (vadd : ∀ (δ : Λ) Y, lat (δ +ᵥ Y) = δ +ᵥ lat Y)
    (red : ∀ {δ : Λ}, 0 ≤ δ → ∀ S : E.Sub, lat (S.red δ) ≤ (sub S).red δ)
    (ge : ∀ {S : E.Sub}, S.FinDeg → (sub S).DegGE S.deg)
    (le : ∀ (Y) {X : F.Sub}, X.FinDeg → ∃ X₀ : E.Sub, X₀.FinDeg ∧ (lat Y).deg X ≤ Y.deg X₀) :
    ∃ e : Embedding E F, e.sub.toLatticeHom = sub ∧ e.lat = lat := by
  replace red {δ} (h : 0 ≤ δ) (S) := eq_of_le_of_val_le (red h S) (by
    rw [val_lat, Sub.val_red h, Sub.val_red h, val_sub, dim])
  have o : lat E.o = F.o := by simpa using red le_rfl ⊥
  have window {E : Bundle Λ} (S : E.Sub) (Δ : Λ) : S.window Δ = Δ +ᵥ S.red (Δ + Δ) := by
    simp [Sub.window, Sub.red, Sub.vadd_cut, vadd_vadd]
  have cut (S : E.Sub) (Y Z) : lat (S.cut Y Z) = (sub S).cut (lat Y) (lat Z) := by
    obtain ⟨Δ, hΔ, h, h'⟩ := ((eventually_ge_atTop 0).and
      ((Sub.eventually_cut_eq Y Z).and (Sub.eventually_cut_eq (lat Y) (lat Z)))).exists
    rw [h, h', SupHomClass.map_sup, InfHomClass.map_inf, window, window, vadd, red (add_nonneg hΔ hΔ)]
  have vol (Y S) : (lat Y).vol (sub S) = Y.vol S := by simp only [Lat.vol, ← o, ← cut, val_lat]
  have key {Y : E.Lat} {S' S} (h : SlopesLE Y.deg S' S 0) {X : F.Sub} (hX : X.FinDeg) (h₁ : sub S' ≤ X)
      (h₂ : X ≤ sub S) : (lat Y).deg X ≤ Y.deg S' := by
    refine le_of_forall_pos_le_add fun ε pos => ?_
    obtain ⟨δ, hδ, bound⟩ := h.exists_flagLat_deg_le pos
    obtain ⟨X₀, fin, hle⟩ := le (flagLat S' S δ Y) hX
    rw [show lat (flagLat S' S δ Y) = flagLat (sub S') (sub S) δ (lat Y) by simp only [flagLat, cut, vadd],
      flagLat_deg_of_mem hδ _ h₁ h₂, val_sub] at hle
    linarith [bound X₀ fin]
  have deg {S : E.Sub} (h : S.FinDeg) : (sub S).deg = S.deg :=
    le_antisymm (by simpa [o] using key (Y := E.o) (.refl h) (ge h).1 le_rfl le_rfl) (ge h).2
  refine ⟨⟨⟨sub, eq_of_le_of_val_le le_top (dim.trans (val_sub ⊤).symm).le,
    CompleteMetricLattice.eq_bot_of_val_nonpos ((val_sub ⊥).trans E.val_bot).le⟩, lat, val_sub, val_lat, o, vadd, cut,
    fun h => (ge h).1, deg, fun {Y S' S a} h => ?_⟩, rfl, rfl⟩
  change SlopesLE _ (sub S') (sub S) a
  refine ⟨OrderHomClass.mono sub h.le, (ge h.finDeg_left).1, (ge h.finDeg_right).1, fun {X} hX h₁ h₂ => ?_⟩
  obtain ⟨δ, -, one⟩ := exists_size_eq Λ zero_le_one
  have := key (Y := (-a) • δ +ᵥ Y) ((h.shift fun X => Lat.vadd_deg ..).mono (by simp [one])) hX h₁ h₂
  rw [vadd, Lat.vadd_deg, Lat.vadd_deg, size_smul, one] at this
  simp only [Lat.deg, vol, deg h.finDeg_left, val_sub] at this ⊢
  linarith

end FontaineMazurTheory
