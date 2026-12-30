import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Stencil.DeterminedConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Defs

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second.Stencils

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od late norm_hom)
open scoped ENNReal NNReal

set_option maxHeartbeats 800000

variable {K Λ V ι κ : Type} [OpField K] [Ring Λ] [AddCommGroup V] [Module Λ V] [Fintype ι] [Fintype κ] {G : Gauge Λ} {d : ℕ} {X : Polarised K Unit d}
  {φ φ' : ℚ → ℚ → X.Lim → Module.End Λ V} {U U' Rel : ℚ → Submodule Λ V} {Z Z' : Bool → ℚ → Submodule Λ V} {δ η : ℝ≥0∞} {T : ℚ} {p : Letter X.Lim}

theorem joined_map (h : Joined G φ U Z Rel δ p) (f : ℚ → Module.End Λ V) (inj : Function.Injective (f p.tgt)) (la : p.src ≤ T) (lb : p.tgt ≤ T) (top : ∀ t ≤ T, (U t).map (f t) = U' t)
    (bot : ∀ j, ∀ t ≤ T, (Z j t).map (f t) = Z' j t) (comm : f p.tgt * φ p.src p.tgt p.val = φ' p.src p.tgt p.val * f p.src) : Joined G φ' U' Z' (fun t => (Rel t).map (f t)) δ p := by
  refine ⟨?_, fun j => ?_, fun j => ?_⟩ <;> simp only [← top _ la, ← bot _ _ la, ← bot _ _ lb, ← Submodule.map_inf _ inj, ← Submodule.map_sup]
  · rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← comm, Module.End.mul_eq_comp, Submodule.map_comp]; exact (G.map_le ..).trans h.defect
  exacts [(G.map_le ..).trans (h.total j), (G.map_le ..).trans (h.single j)]

theorem joined_single (h : Joined G φ U Z Rel δ p) (j) : letI B := Z true p.tgt ⊓ Z false p.tgt; G ((Rel p.tgt ⊔ B) ⊓ Z j p.tgt) B ≤ δ := by
  rw [sup_comm, sup_inf_assoc_of_le _ (by cases j <;> simp)]
  exact (Fixed.le_of_sup G (sup_comm ..).le).trans ((Fixed.le_of_inf G le_rfl fun _ m k => by cases j; exacts [⟨k, m.2⟩, ⟨m.2, k⟩]).trans (h.single j))

theorem joined_rig {ζ} {ℒ : Finset (consts X.Lim)} {act : consts X.Lim →+* Module.End Λ V} (one : 1 ∈ ℒ) (h : ∀ l ∈ ℒ, Joined G φ U Z Rel δ ⟨T, T, l⟩)
    (top : ∀ c, U T ≤ (U T).comap (act c)) (bot : ∀ j c, Z j T ≤ (Z j T).comap (act c)) (rel : ∀ c : consts X.Lim, Lies (range (ζ : Site ↪ Site))ᶜ c.1 → Rel T ≤ (Rel T).comap (act c))
    (le : Rel T ≤ U T) (fin : ∀ A B : Submodule Λ V, G A B ≠ ∞) (same : ∀ l ∈ ℒ, ∀ ξ ∈ U T, φ T T l ξ = act (moveConsts ζ l) ξ) : letI B := Z true T ⊓ Z false T
    IsRig G ζ ℒ act (U T ⊔ B) (Z true T) B (Rel T ⊔ B) δ := by
  have both (c) : Z true T ⊓ Z false T ≤ (Z true T ⊓ Z false T).comap (act c) := inf_le_inf (bot _ c) (bot _ c)
  have sup {A : Submodule Λ V} {c} (a : A ≤ A.comap (act c)) := sup_le (a.trans (Submodule.comap_mono le_sup_left)) ((both c).trans (Submodule.comap_mono le_sup_right))
  refine ⟨(sup <| top ·), bot _, both, (sup <| rel · ·), ⟨sup_le_sup_right le _, le_sup_right, inf_le_left⟩, fin _ _,
    (G.anti_right (sup_le_sup_right le_sup_left _)).trans ((Fixed.le_of_sup G (sup_le_sup_left (inf_le_left.trans le_sup_right) _)).trans ((h 1 one).total true)),
    joined_single (h 1 one) true, fun l m => (Fixed.le_of_sup G ?_).trans (h l m).defect⟩
  rw [Submodule.map_sup]
  exact sup_le_sup (by rintro _ ⟨ξ, k, rfl⟩; exact ⟨ξ, k, same l m ξ (le k)⟩) ((Submodule.map_le_iff_le_comap.2 (both _)).trans le_sup_right)

theorem cut_single (h : Joined G φ U Z Rel δ ⟨T, T, 1⟩) {D : ι → ℚ} {c : ι → κ → X.Lim} (k : ∀ r l, Joined G φ U Z Rel δ ⟨D r, T, c r l⟩) (j)
    (total : ∀ r, G (U (D r)) (Rel (D r) ⊔ Z j (D r)) ≤ δ) (stable : ∀ r l, Z j (D r) ≤ (Z j T).comap (φ (D r) T (c r l))) {a : ι → κ → Module.End Λ V} {e : Module.End Λ V}
    (sub : ∀ r, Rel (D r) ≤ U (D r)) (rel : Rel T ≤ (Rel T).comap e) (bot : Z j T ≤ (Z j T).comap e) (keeps : ∀ r l, Z j T ≤ (Z j T).comap (a r l))
    (idem : e * e = e) (fix : ∀ r l, e * a r l = a r l) (near : ∀ r l, letI A := Rel T ⊔ Z true T ⊓ Z false T; G (A.map (a r l)) A ≤ η) :
    letI S := ⨆ r, (U (D r)).map (∑ l, a r l * φ (D r) T (c r l))
    G ((Rel T).map e ⊓ ((Z j T).map e ⊔ S)) ((Z (!j) T).map e ⊔ S) ≤ Fintype.card ι * (δ + Fintype.card κ * (δ + η)) + δ := by
  have single := joined_single h j
  have defect (r l) := (k r l).defect
  have le : Rel T ≤ Rel T ⊔ Z true T ⊓ Z false T := le_sup_left
  have both : Z true T ⊓ Z false T ≤ Z (!j) T := by cases j <;> simp
  dsimp only at single defect
  generalize Rel T ⊔ Z true T ⊓ Z false T = A at single defect near le
  set S := ⨆ r, (U (D r)).map (∑ l, a r l * φ (D r) T (c r l))
  have fixed : S ≤ LinearMap.eqLocus e .id := iSup_le fun r => by rintro _ ⟨ξ, -, rfl⟩; simp [show ∀ l ξ, e (a r l ξ) = _ from fun l => LinearMap.congr_fun (fix r l)]
  refine (Fixed.through G _ (S ⊓ A ⊔ Z j T) _).trans (add_le_add ((Fixed.le_of_sup G (X' := S) (inf_le_right.trans (sup_le
    ((Submodule.map_le_iff_le_comap.2 bot).trans (le_sup_right.trans le_sup_right)) le_sup_left))).trans ((G.iSup_le_sum ..).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun r _ => ?_).trans (nsmul_eq_mul ..).le))) ((Fixed.le_of_sup G ?_).trans ((G.anti_right (le_sup_of_le_left (Submodule.map_mono both))).trans
        ((G.map_le e ..).trans single))))
  · set m := ∑ l, a r l * φ (D r) T (c r l)
    have inside : (Rel (D r)).map m ≤ S := le_iSup_of_le r (Submodule.map_mono (sub _))
    refine (G.triangle ..).trans (add_le_add ((G.map_le m ..).trans (total r)) ((Fixed.le_of_sup G (X' := (Rel (D r)).map m) ?_).trans
      ((Fixed.le_of_inf G (X' := ⨆ l, ((Rel (D r)).map (φ (D r) T (c r l))).map (a r l)) (Y' := A) ?_ fun _ x y => Submodule.mem_sup_left (S := S ⊓ A) ⟨inside x, y⟩).trans ((G.iSup_le_sum ..).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (G.triangle ..).trans (add_le_add ((G.map_le ..).trans (defect r l)) (near r l))).trans (nsmul_eq_mul ..).le)))))
    · rw [Submodule.map_sup]
      exact sup_le_sup_left (le_sup_of_le_right (by rintro _ ⟨ξ, x, rfl⟩; rw [LinearMap.sum_apply]; exact sum_mem fun l _ => keeps r l (stable r l x))) _
    rintro _ ⟨ξ, x, rfl⟩; rw [LinearMap.sum_apply]; exact Submodule.sum_mem_iSup fun l => ⟨_, ⟨ξ, x, rfl⟩, rfl⟩
  rintro _ ⟨⟨⟨ξ, x, rfl⟩, -⟩, y⟩
  obtain ⟨u, mu, v, mv, eq⟩ := Submodule.mem_sup.1 y
  rw [← idem, Module.End.mul_apply, ← eq, idem, map_add, add_comm, show e u = u from fixed mu.1]
  exact Submodule.add_mem_sup ⟨v, ⟨(A.add_mem_iff_right mu.2).1 (eq ▸ le (rel x)), mv⟩, rfl⟩ (Submodule.mem_sup_right mu.1)

end FormsAsCovers.Summit.Robustness.Second.Stencils
