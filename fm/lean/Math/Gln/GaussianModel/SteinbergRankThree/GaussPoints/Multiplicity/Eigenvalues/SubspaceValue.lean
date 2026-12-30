import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.EigenvalueTheorem
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

noncomputable section
namespace SteinbergRankThree.Gauss.MatrixValuedPoint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField RankTwoForms.Eigen
open scoped ENNReal

variable {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

section
variable {L L' : Lin} [Ranked L'] [Complete L'] {φ : OpHom L L'} {Z : L.Sub ι} {Z' : L.Sub κ}

variable (φ) in
def push (Z : L.Sub ι) : L'.Sub ι := sSup {Y | ∃ (μ : Type) (_ : Finite μ) (a : L.Map μ ι) (b : _), φ.Rel a b ∧ (∀ v, a v ∈ Z) ∧ b.range = Y}

theorem mem_push {a : L.Map μ ι} {b} (r : φ.Rel a b) (h : ∀ v, a v ∈ Z) (v) : b v ∈ push φ Z :=
  (le_sSup ⟨μ, _, a, b, r, h, rfl⟩ : b.range ≤ push φ Z) (by simp)

theorem push_le {Y} (h : ∀ (μ : Type) [Finite μ] (a : L.Map μ ι) b, φ.Rel a b → (∀ v, a v ∈ Z) → ∀ v, b v ∈ Y) : push φ Z ≤ Y :=
  sSup_le <| by
    rintro _ ⟨μ, _, a, b, r, m, rfl⟩ _ n
    obtain ⟨v, -, rfl⟩ := Lin.Map.mem_image.1 n
    exact h μ a b r m v

theorem apply_mem_push {c : L.Map ι κ} {d} (r : φ.Rel c d) (h : ∀ v ∈ Z, c v ∈ Z') {v} (m : v ∈ push φ Z) : d v ∈ push φ Z' :=
  Lin.Map.mem_preimage.1 <| push_le (fun _ _ _ _ s n v => Lin.Map.mem_preimage.2 (mem_push (φ.comp r s) (fun v => h _ (n v)) v)) m

theorem push_mono {Y} (l : Z ≤ Y) : push φ Z ≤ push φ Y := fun _ => apply_mem_push .one fun _ m => l m

@[simp] theorem push_bot : push φ (⊥ : L.Sub ι) = ⊥ := bot_unique <| push_le fun μ _ a b r h v => by
  obtain rfl : a = 0 := Lin.Map.ext fun v => by simpa using h v
  simp [φ.unique r .zero]

theorem isCompl_push {C} (i : IsCompl Z C) {p} (r : φ.Rel (projAlong i) p) : IsCompl (push φ Z) (push φ C) := by
  have s := OpHom.Rel.one.sub r
  refine .of_eq (bot_unique fun v m => ?_) (top_unique fun v _ => ?_)
  · have a := apply_mem_push (Z' := ⊥) r (fun v m => by simpa [projAlong_eq_zero]) (mem_inf.1 m).2
    have b := apply_mem_push (Z' := ⊥) s (fun v m => by simp [(projAlong_eq_self i).2 m]) (mem_inf.1 m).1
    simp at a; simpa [a] using b
  · exact mem_sup.2 ⟨_, mem_push r (projAlong_mem i) v, _, mem_push s (sub_projAlong_mem i) v, by simp⟩

end

theorem rk_add_of_isCompl {L : Lin} [Ranked L] {X Y : L.Sub ι} (i : IsCompl X Y) : rk X + rk Y = Nat.card ι := by
  rw [← rk_sup_add_inf, i.sup_eq_top, i.inf_eq_bot]; simp

variable {E : Lin} [Tensor E] [ValuedField E] {R S : Set Site} (z : Eigenvalue E R) {Z C : E.Sub ι} {g : Equiv.Perm Site}

theorem push_perm (f : ∀ s ∈ R, g s = s) (Z : E.Sub ι) : push z.hom (perm g Z) = perm g (push z.hom Z) := by
  have le {g : Equiv.Perm Site} (f : ∀ s ∈ R, g s = s) (Z : E.Sub ι) : push z.hom Z ≤ perm g⁻¹ (push z.hom (perm g Z)) := sSup_le <| by
    rintro _ ⟨μ, _, a, b, r, m, rfl⟩
    have l : perm g a.range ≤ perm g Z := (perm g).le_iff.2 fun _ n => by obtain ⟨v, -, rfl⟩ := Lin.Map.mem_image.1 n; exact m v
    rw [← (perm g).le_iff, perm_perm_inv]
    exact le_sSup ⟨μ, _, _, _, z.map_perm f r, fun v => l (by simp), by simp⟩
  exact le_antisymm (by simpa using le (inv_fix f) (perm g Z)) (by simpa using (perm g).le_iff.2 (le f Z))

theorem on_push (c : R.Countable) (o : On (R ∪ S) Z) : On S (push z.hom Z) := by
  obtain ⟨T, l, t, o⟩ := On.exists_countable o
  have a : On (R ∪ T) (push z.hom Z) := (on_iff (c.union t)).2 fun g f => by
    rw [← push_perm z fun s m => f s (.inl m), On.fixed o fun s m => f s (.inr m)]
  have b : On Rᶜ (push z.hom Z) := by
    rw [push, sSup_eq_iSup']
    refine on_iSup ?_
    rintro ⟨_, μ, _, a, b, r, -, rfl⟩
    exact Class.HasMap.image (P := On Rᶜ) (z.on r (by simp)) (Class.top _)
  exact On.mono (On.inter a b) (by grind)

theorem poleLen_of_within {a : E.Map ι κ} (w : a.act (ball 0) ≲ ball 0) : poleLen a.graph ≠ ∞ := by
  obtain ⟨t, l⟩ := w
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top <| poleLen_le_of_ball (le_max_right t 0) fun v m =>
    l (act_ball a t ▸ (mem_act _).2 ⟨v, ball_le_ball (le_max_left ..) m, rfl⟩)

theorem exists_proj (c : R.Countable) (o : On Rᶜ Z) : ∃ (D : _) (i : IsCompl Z D), On Rᶜ D ∧ red Z ⊔ red D = ⊤ ∧ lat Z ⊔ lat D = ball 0 ∧
    (projAlong i).act (ball 0) = lat Z := by
  obtain ⟨D, d, t, r⟩ := exists_integral_compl_off le_top c o (Class.top _)
  have s := red_sup_of_disjoint r
  have l : lat Z ⊔ lat D = ball 0 := by rw [← lat_sup s, t, lat_top]
  refine ⟨D, ⟨disjoint_of_red r, codisjoint_iff.2 t⟩, d, by simp [← s, t], l, ?_⟩
  rw [act_projAlong _ (by simpa only [lat, inf_comm] using l), inf_comm, lat]

theorem push_const (c : R.Countable) (o : On Rᶜ Z) : push z.hom Z = z.emb Z := by
  have le {Z : E.Sub ι} (o : On Rᶜ Z) : z.emb Z ≤ push z.hom Z := by
    obtain ⟨a, q, p, rfl⟩ := exists_integral_range c o
    exact le_sSup ⟨ι, _, a, _, z.off q (by simp [p]), by simp, by simp⟩
  obtain ⟨D, i, d, -, -, a⟩ := exists_proj c o
  have j := isCompl_push i (z.off (hasMap_projAlong i o d) (poleLen_of_within (by rw [a]; within)))
  refine (eq_of_le_of_rk_le (le o) ?_).symm
  linarith [rk_add_of_isCompl i, rk_add_of_isCompl j, rk_mono (le d), z.emb.rk_eq Z, z.emb.rk_eq D]

theorem rk_push (c : R.Countable) (o : On Rᶜ C) (i : IsCompl Z C) {p} (r : z.hom.Rel (projAlong i) p) : rk (push z.hom Z) = rk Z := by
  have := rk_add_of_isCompl (isCompl_push i r)
  rw [push_const z c o, z.emb.rk_eq] at this
  linarith [rk_add_of_isCompl i]

end SteinbergRankThree.Gauss.MatrixValuedPoint
