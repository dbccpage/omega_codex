import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.TestDistance
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section
namespace RankTwoForms.ValuedLimit
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {I ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {𝒰 : Ultrafilter I} {F : I → Lin} [∀ i, Tensor (F i)] {t : ∀ i, Tests (F i)}
  (V : ValuedLimit 𝒰 F t) {S : Set Site} {c : ℝ}

theorem point_ultralimit₂ (X : ∀ i, (F i).Sub ι) : V.point (ulim 𝒰 X) = V.lim X := rfl

theorem exists_lim (Y : V.K.Sub ι) : ∃ X : ∀ i, (F i).Sub ι, HasLim X ∧ V.lim X = Y := by
  obtain ⟨Z, rfl⟩ := V.surjective Y; obtain ⟨X, h, rfl⟩ := exists_ultralimit_eq Z; exact ⟨X, h, rfl⟩

section
variable (X Y : ∀ i, (F i).Sub ι) (Z : ∀ i, (F i).Sub κ) (Q : ∀ i, (F i).Sub Unit) [HasLim X] [HasLim Y] [HasLim Z] [HasLim Q]

@[simp] theorem lim_top : V.lim (fun i => (⊤ : (F i).Sub ι)) = ⊤ := by simp [lim]
@[simp] theorem lim_bot : V.lim (fun i => (⊥ : (F i).Sub ι)) = ⊥ := by simp [lim]
@[simp] theorem lim_prod : V.lim (fun i => (X i).prod (Z i)) = (V.lim X).prod (V.lim Z) := by simp [lim]
@[simp] theorem lim_reindex (e : ι ≃ κ) : V.lim (fun i => (X i).reindex e) = (V.lim X).reindex e := by simp [lim]
@[simp] theorem lim_left : V.lim (fun i => (X i).left κ) = (V.lim X).left κ := by simp [lim]
@[simp] theorem lim_right : V.lim (fun i => (X i).right κ) = (V.lim X).right κ := by simp [lim]
@[simp] theorem lim_pow : V.lim (fun i => (Q i).pow κ) = (V.lim Q).pow κ := by simp [lim]
@[simp] theorem lim_perm (g) : V.lim (fun i => perm g (X i)) = perm g (V.lim X) := by simp [lim]

@[simp] theorem lim_pi (X : ∀ i, α → (F i).Sub ι) [∀ a, HasLim (X · a)] :
    V.lim (fun i => Lin.Sub.pi (X i)) = .pi fun a => V.lim (X · a) := by simp [lim]

@[simp] theorem lim_sigma {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ i a, (F i).Sub (ι a)) [∀ a, HasLim (X · a)] :
    V.lim (fun i => sigma (X i)) = sigma fun a => V.lim (X · a) := by simp [lim]

@[simp] theorem lim_comap_fst : V.lim (fun i => (X i).comap (.fst : Mat (ι ⊕ κ) ι)) = (V.lim X).comap .fst := by
  rw [lim, ultralimit_comap]; exact V.point.map_comap_fst _

@[simp] theorem lim_comap_snd : V.lim (fun i => (X i).comap (.snd : Mat (κ ⊕ ι) ι)) = (V.lim X).comap .snd := by
  rw [lim, ultralimit_comap]; exact V.point.map_comap_snd _

@[simp] theorem lim_relSymm (R : ∀ i, (F i).Sub (ι ⊕ κ)) [HasLim R] : V.lim (fun i => (R i).relSymm) = (V.lim R).relSymm := by
  rw [lim, ultralimit_relSymm]; exact V.point.map_relSymm _

@[simp] theorem lim_relOfMat (f : Mat ι κ) : V.lim (fun _ => relOfMat f) = relOfMat f := by
  rw [lim, ultralimit_relOfMat]; exact V.point.map_relOfMat f

theorem rk_lim (X : ∀ i, (F i).Sub ι) : rk (V.lim X) = rk (ulim 𝒰 X) := V.point.rk_eq _

theorem tendsto_rk : Tendsto (fun i => rk (X i)) 𝒰 (𝓝 (rk (V.lim X))) := V.rk_lim X ▸ tendsto_rk_ultralimit 𝒰 X

theorem map_lim_le (f : Mat ι κ) : (V.lim X).map f ≤ V.lim fun i => (X i).map f := by simpa [lim] using V.point.map_le _ f
theorem lim_comap_le (f : Mat κ ι) : (V.lim fun i => (X i).comap f) ≤ (V.lim X).comap f := by simpa [lim] using V.point.comap_le _ f
theorem lim_inf_le : (V.lim fun i => X i ⊓ Y i) ≤ V.lim X ⊓ V.lim Y := by rw [lim, ultralimit_inf]; exact V.point.inf_le ..
theorem sup_lim_le : V.lim X ⊔ V.lim Y ≤ V.lim fun i => X i ⊔ Y i := by simp only [lim, ultralimit_sup]; exact V.point.sup_le ..

end

variable {X Y : ∀ i, (F i).Sub ι} {Z : ∀ i, (F i).Sub κ} {Q : ∀ i, (F i).Sub Unit} [HasLim X] [HasLim Y] [HasLim Z] [HasLim Q]

theorem rk_lim_eq (h : Tendsto (fun i => rk (X i)) 𝒰 (𝓝 c)) : rk (V.lim X) = c := tendsto_nhds_unique (V.tendsto_rk X) h
theorem rk_lim_le (h : ∀ᶠ i in 𝒰, rk (X i) ≤ c) : rk (V.lim X) ≤ c := le_of_tendsto (V.tendsto_rk X) h
theorem le_rk_lim (h : ∀ᶠ i in 𝒰, c ≤ rk (X i)) : c ≤ rk (V.lim X) := ge_of_tendsto (V.tendsto_rk X) h

theorem lim_eq_bot_iff : V.lim X = ⊥ ↔ Tendsto (fun i => rk (X i)) 𝒰 (𝓝 0) := by
  rw [← ultralimit_eq_bot_iff, ← rk_eq_zero, rk_lim, rk_eq_zero]

theorem excess_lim_le₂ (h : ∀ᶠ i in 𝒰, exc (X i) (Y i) ≤ c) : exc (V.lim X) (V.lim Y) ≤ c := (V.point.excess_spec_le ..).trans (excess_ultralimit_le h)
theorem dist_lim_le (h : ∀ᶠ i in 𝒰, dist (X i) (Y i) ≤ c) : dist (V.lim X) (V.lim Y) ≤ c := (V.point.dist_le ..).trans (dist_ultralimit_le h)

theorem rk_map_lim_le {f : Mat ι κ} (h : ∀ᶠ i in 𝒰, rk ((X i).map f) ≤ c) : rk ((V.lim X).map f) ≤ c :=
  (rk_mono (V.map_lim_le X f)).trans (V.rk_lim_le h)

theorem le_rk_inf_lim (h : ∀ᶠ i in 𝒰, c ≤ rk (X i ⊓ Y i)) : c ≤ rk (V.lim X ⊓ V.lim Y) :=
  (V.le_rk_lim h).trans (rk_mono (V.lim_inf_le X Y))

theorem lim_mono (h : ∀ᶠ i in 𝒰, X i ≤ Y i) : V.lim X ≤ V.lim Y := V.point.mono (ultralimit_mono₄ h)

@[gcongr] theorem lim_le_lim (h : ∀ i, X i ≤ Y i) : V.lim X ≤ V.lim Y := V.lim_mono (.of_forall h)

theorem lim_congr (h : ∀ᶠ i in 𝒰, X i = Y i) : V.lim X = V.lim Y := congrArg V.point.toFun (ultralimit_congr₄ h)

theorem lim_le_of_tendsto (h : Tendsto (fun i => exc (X i) (Y i)) 𝒰 (𝓝 0)) : V.lim X ≤ V.lim Y := V.point.mono (ultralimit_le_iff.2 h)

theorem lim_eq_of_tendsto (h : Tendsto (fun i => dist (X i) (Y i)) 𝒰 (𝓝 0)) : V.lim X = V.lim Y :=
  congrArg V.point.toFun (ultralimit_eq_iff.2 h)

theorem lim_le_comap {f : Mat ι κ} (h : ∀ᶠ i in 𝒰, X i ≤ (Z i).comap f) : V.lim X ≤ (V.lim Z).comap f :=
  (V.lim_mono h).trans (V.lim_comap_le Z f)

theorem map_lim_le_lim {f : Mat ι κ} (h : ∀ᶠ i in 𝒰, (X i).map f ≤ Z i) : (V.lim X).map f ≤ V.lim Z :=
  (V.map_lim_le X f).trans (V.lim_mono h)

theorem on_lim (h : ∀ᶠ i in 𝒰, On S (X i)) : On S (V.lim X) := V.point.on (on_ultralimit h)

theorem indep_lim {T} (d : Disjoint S T) (x : ∀ᶠ i in 𝒰, On S (X i)) (z : ∀ᶠ i in 𝒰, On T (Z i)) : Indep (V.lim X) (V.lim Z) :=
  ⟨S, V.on_lim x, On.mono (V.on_lim z) d.subset_compl_left⟩

theorem lim_tens {T} (d : Disjoint S T) (x : ∀ᶠ i in 𝒰, On S (X i)) (z : ∀ᶠ i in 𝒰, On T (Z i)) :
    V.lim (fun i => (X i).tens (Z i)) = (V.lim X).tens (V.lim Z) := by
  rw [lim, ultralimit_tens]; exact V.point.map_tens ⟨S, on_ultralimit x, On.mono (on_ultralimit z) d.subset_compl_left⟩

theorem lim_inf_pow {T} (d : Disjoint S T) (x : ∀ᶠ i in 𝒰, On S (X i)) (q : ∀ᶠ i in 𝒰, On T (Q i)) :
    V.lim (fun i => X i ⊓ (Q i).pow ι) = V.lim X ⊓ (V.lim Q).pow ι := by
  rw [lim, ultralimit_inf, ultralimit_pow]; exact V.point.map_inf_pow ⟨S, on_ultralimit x, On.mono (on_ultralimit q) d.subset_compl_left⟩

theorem lim_sup_pow {T} (d : Disjoint S T) (x : ∀ᶠ i in 𝒰, On S (X i)) (q : ∀ᶠ i in 𝒰, On T (Q i)) :
    V.lim (fun i => X i ⊔ (Q i).pow ι) = V.lim X ⊔ (V.lim Q).pow ι := by
  rw [lim, ultralimit_sup, ultralimit_pow]; exact V.point.map_sup_pow ⟨S, on_ultralimit x, On.mono (on_ultralimit q) d.subset_compl_left⟩

end RankTwoForms.ValuedLimit
