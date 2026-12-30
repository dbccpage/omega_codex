import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.RationalDegrees
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.TranslationSequences
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Modules

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal
open Layer (deg gens)
open scoped ENNReal
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {R 𝔾 : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] {S : Square L n}
  (Φ : ℚ × ℚ → ℚ × ℚ → S.R → R) {U U' : Set (Label n)} {𝔞 𝔟 : Set ((ℚ × ℚ) × S.R)} {p q : (ℚ × ℚ) × S.R} {t t₀ τ : ℚ} {C T : ℝ}

def mat (t : ℚ) (p : (ℚ × ℚ) × S.R) : R := Φ (t - p.1.1, 0) (t, p.1.2) p.2

def down (t : ℚ) (𝔞 : Set ((ℚ × ℚ) × S.R)) : Set (ℝ × R) := (fun p => ((p.1.2 : ℝ), mat Φ t p)) '' 𝔞

def modulo (t : ℚ) (𝔞 : Set ((ℚ × ℚ) × S.R)) : Set (ℝ × R) := insert (0, 1 - mat Φ t (0, 1)) (down Φ t 𝔞)

abbrev rel (t : ℚ) (U : Set (Label n)) : Set (ℝ × R) := modulo Φ t (basis S U)

structure Push (Y : Geometry R) (c : ℝ≥0∞) (τ : ℚ) (𝓢 : Graded (ℚ × ℚ) S.R) : Prop extends IsRep 𝓢 Φ where
  le : 𝓢 ≤ S.graded
  mem {a b : ℚ × ℚ} {f : S.R} : f ∈ 𝓢.sec (b - a) → Φ a b f ∈ sec R (b.2 - a.2 : ℚ)
  shift {a b a' b' : ℚ × ℚ} {f : S.R} : f ∈ 𝓢.sec (b - a) → f ∈ 𝓢.sec (b' - a') → a.1 = a'.1 → b.1 = b'.1 → Φ a b f = Φ a' b' f
  len {a : ℚ × ℚ} {Gen Rel : Set ((ℚ × ℚ) × (Unit → S.R))} : (∀ p ∈ Gen ∪ Rel, ∀ ω, p.2 ω ∈ 𝓢.sec p.1) → a.1 ≤ τ →
    Y.G (spanOf (fun t : ℚ => Y.Γ t) (push true Φ a Gen) a.2) (spanOf (fun t : ℚ => Y.Γ t) (push true Φ a Rel) a.2) =
      c * S.G (spanOf (S.Γ <| deg ·) Gen a) (spanOf (S.Γ <| deg ·) Rel a)
  spans (U : Set (Label n)) : Layer.Spans S (S.rels U)
  pure : S.IsPure

namespace Push
variable {Φ} {Y : Geometry R} {c : ℝ≥0∞} {𝓢 : Graded (ℚ × ℚ) S.R} (h : Push Φ Y c τ 𝓢)
include h

theorem mat_eq {a b} (m : p ∈ 𝓢.all) (e : b - a = p.1) : Φ a b p.2 = mat Φ b.1 p := h.shift (e ▸ m) (by simpa using! m) (by simp [← e]) rfl

theorem mat_mem (m : p ∈ 𝓢.all) : mat Φ t p ∈ sec R p.1.2 := by simpa using! h.mem (a := (t - p.1.1, 0)) (b := (t, p.1.2)) (f := p.2) (by simpa using! m)

theorem mat_mul (a : p ∈ 𝓢.all) (b : q ∈ 𝓢.all) (e : t₀ + p.1.1 = t) : mat Φ t p * mat Φ t₀ q = mat Φ t (p.1 + q.1, p.2 * q.2) := by
  have := h.mul (a := (t, 0) - p.1 - q.1) (b := (t, 0) - p.1) (c := (t, 0)) (Graded.mem_sub a _) (Graded.mem_sub b _)
  rw [h.mat_eq a (sub_sub_cancel ..), h.mat_eq b (sub_sub_cancel ..), h.mat_eq (p := (p.1 + q.1, p.2 * q.2)) (𝓢.mul_mem a b) (by dsimp only; abel)] at this
  simpa [← e] using this.symm

theorem one_mat (m : p ∈ 𝓢.all) : mat Φ t (0, 1) * mat Φ t p = mat Φ t p := by simpa using h.mat_mul (p := (0, 1)) 𝓢.one_mem m (add_zero t)

theorem mat_one (m : p ∈ 𝓢.all) (e : t₀ + p.1.1 = t) : mat Φ t p * mat Φ t₀ (0, 1) = mat Φ t p := by simpa using h.mat_mul (q := (0, 1)) m 𝓢.one_mem e

theorem one_mem : mat Φ t (0, 1) ∈ sec R 0 := by simpa using h.mat_mem (t := t) (p := (0, 1)) 𝓢.one_mem

theorem isGens (sub : 𝔞 ⊆ 𝓢.all) (count : 𝔞.Countable := by exact basis_countable) : IsGens (modulo Φ t 𝔞) :=
  .insert ⟨count.image _, Set.forall_mem_image.2 fun _ m => h.mat_mem (sub m), Set.forall_mem_image.2 fun _ _ => cast_mem _⟩
    (sub_mem (const_mem (Subring.one_mem _)) h.one_mem) (zero_mem _)

theorem len_down (a : 𝔞 ⊆ 𝓢.all) (b : 𝔟 ⊆ 𝓢.all) (le : t ≤ τ) (T : ℚ) :
    Y.G (Y.ideal (down Φ t 𝔞) T) (Y.ideal (modulo Φ t 𝔟) T) = c * S.space₂.excess (gens 𝔞) (gens 𝔟) (deg (t, T)) := by
  let F (𝔞 : Set ((ℚ × ℚ) × S.R)) := (fun p => (p.1, fun _ : Unit => p.2)) '' 𝔞
  have left {𝔞} (a : 𝔞 ⊆ 𝓢.all) : spanOf (fun t : ℚ => Y.Γ t) (push true Φ (t, T) (F 𝔞)) T = (Y.ideal (down Φ t 𝔞) T).map (.pi fun _ => .id) := by
    simp only [spanOf, push, F, ideal_eq, down, iSup_image, Submodule.map_iSup, Space.im, Space.times, ← Submodule.map_comp, Rat.cast_sub]
    exact biSup_congr fun p m => by rw [h.mat_eq (a m) (sub_sub_cancel ..)]; rfl
  have right (𝔞) : spanOf (S.Γ <| deg ·) (F 𝔞) (t, T) = (S.space₂.ideal S.Γ (gens 𝔞) (deg (t, T))).map (.pi fun _ => .id) := by
    simp only [spanOf, F, Image.Space₂.ideal, iSup_image, Submodule.map_iSup, ← Submodule.map_comp, _root_.map_sub]; rfl
  have := h.len (a := (t, T)) (Gen := F 𝔞) (Rel := F 𝔟) (by rintro _ (⟨p, m, rfl⟩ | ⟨p, m, rfl⟩) _; exacts [a m, b m]) le
  rw [left a, left b, right, right, Y.G.map_eq fun _ _ e => congrFun e ()] at this
  refine .trans ?_ (this.trans (congrArg _ (S.G.map_eq (fun _ _ e => congrFun e ()) ..)))
  have fix {𝔞} (a : 𝔞 ⊆ 𝓢.all) : (Y.ideal (down Φ t 𝔞) T).map (Y.act (mat Φ t (0, 1))) = Y.ideal (down Φ t 𝔞) T := by
    simp only [ideal_eq, down, iSup_image, Submodule.map_iSup]
    exact biSup_congr fun p m => by rw [← Space.times, ← Y.times_mul, h.one_mat (a m)]
  refine le_antisymm (Y.G.anti_right (ideal_mono (Set.subset_insert ..))) ((Y.G.map_le (Y.act (mat Φ t (0, 1))) ..).trans' ?_)
  rw [modulo, Set.insert_eq, ideal_union, Submodule.map_sup, fix a, fix b, ideal_eq (I := {_}), iSup_singleton, ← Space.times, ← Y.times_mul]
  simp [mul_sub, h.one_mat (p := (0, 1)) 𝓢.one_mem]

theorem len_modulo (a : 𝔞 ⊆ 𝓢.all) (b : 𝔟 ⊆ 𝓢.all) (le : t ≤ τ) (T : ℚ) :
    Y.G (Y.ideal (modulo Φ t 𝔞) T) (Y.ideal (modulo Φ t 𝔟) T) = c * S.space₂.excess (gens 𝔞) (gens 𝔟) (deg (t, T)) := by
  rw [← h.len_down a b le, modulo, Set.insert_eq, ideal_union, sup_comm, Y.G.sup_left,
    Y.G.eq_zero (Y := _ ⊔ _) (le_sup_of_le_right (ideal_mono (I := {_}) (J := modulo Φ t 𝔟) (Set.singleton_subset_iff.2 (.inl rfl)))), add_zero]

theorem excess_basis (𝔠 D) : S.space₂.excess 𝔠 (gens (basis S U)) (deg D) = S.space₂.excess 𝔠 (S.rels U) (deg D) :=
  le_antisymm (Layer.excess_le_of_right_eq_zero (basis_spans (h.spans U) D)) (S.G.anti_right (S.space₂.ideal_mono gens_basis))

theorem coker (sub : basis S U ⊆ 𝓢.all) (le : t ≤ τ) (T : ℚ) : Y.G (Y.Γ T) (Y.ideal (rel Φ t U) T) = c * S.colength U (t, T) := by
  have one : {(0, 1)} ⊆ 𝓢.all := Set.singleton_subset_iff.2 𝓢.one_mem
  have : Y.ideal (modulo Φ t {(0, 1)}) T = Y.Γ T := (Y.ideal_le (h.isGens one (Set.countable_singleton _)).mem _).antisymm fun ξ x => by
    rw [modulo, down, Set.image_singleton, ideal_eq, iSup_pair]
    exact Submodule.mem_sup.2 ⟨_, ⟨ξ, by simpa, rfl⟩, _, ⟨ξ, by simpa, rfl⟩, by simp [sub_smul]⟩
  rw [← this, h.len_modulo one sub le, h.excess_basis]; simp [Image.Space₂.excess, Square.colength_eq]; rfl

theorem len_denom (sub : basis S U ⊆ 𝓢.all) (le : t ≤ τ) (m : p ∈ 𝓢.all) (d : S.IsDenom (deg p.1) p.2) (e : t₀ + p.1.1 = t) (T : ℚ) :
    Y.G (Y.im (mat Φ t p) T) (Y.ideal (rel Φ t U) (p.1.2 + T)) = c * S.colength U (t₀, T) := by
  have := h.len_down (Set.singleton_subset_iff.2 m) sub le (p.1.2 + T)
  rw [h.excess_basis, down, Set.image_singleton, ideal_eq, iSup_singleton, gens, Set.image_singleton, Rat.cast_add, add_sub_cancel_left] at this
  rw [← h.pure d, this]; simp [Layer.deg_apply, ← e, add_comm]; rfl

variable (nice : Nice 𝔾 Y C)
include nice

theorem mat_mem_idealSections_modulo {𝔠} (m : p ∈ 𝓢.all) (sub : 𝔟 ⊆ 𝓢.all) (count : 𝔟.Countable) (le : t ≤ τ) (zero : ∀ T > p.1.2, S.space₂.excess {(deg p.1, p.2)} 𝔠 (deg (t, T)) = 0)
    (spans : ∀ D, S.space₂.excess 𝔠 (gens 𝔟) (deg D) = 0) : mat Φ t p ∈ secs Y.toSpace (modulo Φ t 𝔟) p.1.2 :=
  nice.mem_idealSections_of_im_le_cl (h.isGens sub count) (h.mat_mem m) fun n => le_cl.2 <| by
    have := h.len_down (Set.singleton_subset_iff.2 m) sub le (p.1.2 + 1 / (n + 1))
    rw [down, Set.image_singleton, ideal_eq, iSup_singleton, gens, Set.image_singleton] at this
    simpa using this.trans (mul_eq_zero_of_right _ (S.G.zero_trans (zero _ (lt_add_of_pos_right _ (by positivity))) (spans _)))

theorem eqn_mem (sub : basis S U ⊆ 𝓢.all) (le : t ≤ τ) (m : p ∈ S.eqs 𝓢 U) : mat Φ t p ∈ secs Y.toSpace (rel Φ t U) p.1.2 :=
  h.mat_mem_idealSections_modulo (𝔠 := S.rels U) nice m.1 sub basis_countable le (fun _ _ => S.G.eq_zero (S.space₂.ideal_mono (Set.singleton_subset_iff.2 ⟨Graded.mem_of_le h.le m.1, m.2⟩)))
    (basis_spans (h.spans U))

theorem rel_le (a : basis S U ⊆ 𝓢.all) (b : basis S U' ⊆ 𝓢.all) (le : t ≤ τ) (sub : U' ⊆ U) : ∀ p ∈ rel Φ t U, p.2 ∈ secs Y.toSpace (rel Φ t U') p.1 :=
  Set.forall_mem_insert.2 ⟨(h.isGens b).secs (.inl rfl), Set.forall_mem_image.2 fun _ m => h.eqn_mem nice b le ⟨a m, (basis_subset m).2.subset sub⟩⟩

theorem takes (sub : basis S U ⊆ 𝓢.all) (le : t ≤ τ) (m : p ∈ 𝓢.all) (e : t₀ + p.1.1 = t) : Takes Y.toSpace p.1.2 (mat Φ t p) (rel Φ t₀ U) (rel Φ t U) :=
  .of_gens (h.mat_mem m) <| Set.forall_mem_insert.2 ⟨by simp [mul_sub, h.mat_one m e], Set.forall_mem_image.2 fun q k => by
    simpa [h.mat_mul m (sub k) e] using h.eqn_mem nice (p := (p.1 + q.1, p.2 * q.2)) sub le
      ⟨𝓢.mul_mem m (sub k), (basis_subset k).2.mul_left (S.poly_mem (Graded.mem_of_le h.le m))⟩⟩

theorem denom (sub : basis S U ⊆ 𝓢.all) (le : t ≤ τ) (le₀ : t₀ ≤ τ) (m : p ∈ 𝓢.all) (d : S.IsDenom (deg p.1) p.2) (e : t₀ + p.1.1 = t) (r : T ∈ rationalSubring) {ξ} (x : ξ ∈ Y.Γ T) :
    mat Φ t p • ξ ∈ cl Y.toSpace (rel Φ t U) (p.1.2 + T) ↔ ξ ∈ cl Y.toSpace (rel Φ t₀ U) T := by
  simpa using (Embeds.of_len (fun _ : Unit => h.isGens sub) (h.isGens sub) (fun _ => h.takes nice sub le m e) (by
    rintro _ ⟨T, rfl⟩; simp [h.coker sub le₀, h.len_denom sub le m d e])).iff r fun _ => x

theorem inf_le (a : basis S U ⊆ 𝓢.all) (b : basis S U' ⊆ 𝓢.all) (both : basis S (U ∪ U') ⊆ 𝓢.all) (le : t ≤ τ) (sep : S.Separated 1 U U') (T : ℚ) :
    cl Y.toSpace (rel Φ t U) T ⊓ cl Y.toSpace (rel Φ t U') T ≤ cl Y.toSpace (rel Φ t (U ∪ U')) T := by
  have sum := Y.G.inf_right (cl Y.toSpace (rel Φ t U) T) (cl Y.toSpace (rel Φ t U') T) (cl Y.toSpace (rel Φ t (U ∪ U')) T)
  rw [inf_eq_right.2 (cl_le (h.rel_le nice both b le Set.subset_union_right)), G_cl, G_cl, G_cl] at sum
  refine le_cl.2 (nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left ((Y.G.closure_left ..).trans_ne (h.isGens a).ne_top)).1 (sum.ge.trans ?_)))
  rw [add_zero, cl, Y.G.closure_left, Y.G.closure_left, h.len_modulo a b le, h.len_modulo a both le, h.excess_basis, h.excess_basis]
  refine mul_le_mul_right ((S.G.triangle ..).trans ((add_le_add (S.G.inf_le_add ..) (inf_rels h.pure sep _).le).trans ?_)) _
  rw [add_zero]; exact (add_le_add (S.G.eq_zero (S.space₂.ideal_mono gens_basis)).le le_rfl).trans (zero_add _).le

end Push
end FormsAsCovers.Blur.ModuleRanks.Formula
