import Gln.Reciprocity.FontaineMazur.Windows.DigitProfiles

open Filter Topology NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Window

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ α β : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

open LatticeBox

variable {a b : κ → DigitProfile} {U U' : SampleSpace → κ → 𝓞 F} {t : ℝ≥0}

omit [Fintype κ] [DecidableEq κ] in
theorem dilate_le_smul (le : a ≤ t • b) (u : ℝ) : (fun k => dilate u (a k)) ≤ t • fun k => dilate u (b k) :=
  fun k => dilate_mono u (le k)

namespace AlwaysFull

variable (h : AlwaysFull X a U)
include h

omit [DecidableEq κ] in
theorem isLocal : IsLocal U := (h.full 0).isLocal

theorem of_le_smul (le : b ≤ t • a) : AlwaysFull X b U :=
  ⟨fun k => (h.oneDigit k).of_le_smul (le k), fun u => (h.full u).of_le_smul (dilate_le_smul le u)⟩

theorem of_le (le : b ≤ a) : AlwaysFull X b U := h.of_le_smul (t := 1) (by rwa [one_smul])

omit [DecidableEq κ] in
protected theorem dilate (v : ℝ) : AlwaysFull X (fun k => dilate v (a k)) U :=
  ⟨fun k => (h.oneDigit k).dilate v, fun u => by simpa using h.full (u + v)⟩

omit [DecidableEq κ] in
theorem add_of_independent (indep : Independent U U') : AlwaysFull X a (U + U') :=
  ⟨h.oneDigit, fun u => (h.full u).add_of_independent indep⟩

theorem comp {e : ι → κ} (he : e.Injective) : AlwaysFull X (a ∘ e) (U · ∘ e) :=
  ⟨fun _ => h.oneDigit _, fun u => (h.full u).comp_of_injective he⟩

omit [DecidableEq κ] in
theorem of_path_eq (hU : IsLocal U') (eq : path X a U' = path X a U) : AlwaysFull X a U' :=
  ⟨h.oneDigit, fun u => (h.full u).of_digitPoint_eq hU (congrFun eq u)⟩

omit [DecidableEq κ] in
theorem smul_right {r : 𝓞 F} (ne : r ≠ 0) : AlwaysFull X a (r • U) :=
  h.of_path_eq (h.isLocal.comp (r • ·)) (funext fun _ => digitPoint_smul_right h.isLocal ne)

theorem linearMap {T : (κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F} (det : T.det ≠ 0) (graded : ∀ i j, T.toMatrix' i j ≠ 0 → a i ≤ a j) :
    AlwaysFull X a (T ∘ U) := h.of_path_eq (h.isLocal.comp T)
  (funext fun u => X.digitPoint_linearMap h.isLocal det fun i j ne => dilate_mono u (graded i j ne))

theorem perm (g : LocalPerm) : AlwaysFull X a (g • U) := ⟨h.oneDigit, fun u =>
  (hasFullNorm_and_reduce_eq (h.full u).isCompactlySupported (h.isLocal.smul g)
    (by rw [← smul_digitPoint, norm_group_smul, (h.full u).norm_sq_eq])).1⟩

end AlwaysFull

omit [Fintype κ] [DecidableEq κ] in
theorem hasWindowModulus_dilate {p n : ℕ} (hp : p.Prime) {lo hi : ℝ} (pos : 0 < lo) (ratio : hi ≤ p ^ n * lo)
    (inside : ∀ k, (a k).IsSupportedIn 1 lo hi) (u : ℝ) : HasWindowModulus p (p ^ n) fun k => dilate u (a k) := by
  simpa using hasWindowModulus_of_isSupportedIn (w := n) hp (by positivity) (by grw [ratio, mul_assoc])
    fun k => isSupportedIn_dilate u (inside k)

theorem alwaysFull_intCast {p n : ℕ} (hp : p.Prime) {lo hi : ℝ} (pos : 0 < lo) (ratio : hi ≤ p ^ n * lo)
    (inside : ∀ k, (a k).IsSupportedIn 1 lo hi) {Y : SampleSpace → κ → ℤ} {Z : SampleSpace → α}
    (hY : UniformMod (Pi.basisFun ℤ κ) (p ^ n) Y Z) : AlwaysFull X a fun o k => Y o k :=
  ⟨fun k => ⟨_, pos, _, inside k⟩, fun u => (hasWindowModulus_dilate hp pos ratio inside u).hasFullNorm_intCast hY⟩

theorem alwaysFull_hom {R : Type} [CommRing R] (C : SplittingHoms F R κ) {ω : Module.Basis κ ℤ R} {p n : ℕ} (hp : p.Prime)
    {lo hi : ℝ} (pos : 0 < lo) (ratio : hi ≤ p ^ n * lo) (inside : ∀ k, (a k).IsSupportedIn 1 lo hi) {Y : SampleSpace → R}
    {Z : SampleSpace → α} (hY : UniformMod ω (p ^ n) Y Z) : AlwaysFull X a (C.hom ∘ Y) :=
  ⟨fun k => ⟨_, pos, _, inside k⟩, fun u => (hasWindowModulus_dilate hp pos ratio inside u).hasFullNorm_hom hY⟩

theorem alwaysFull_val {p n : ℕ} (hp : p.Prime) {lo : ℝ} (pos : 0 < lo) (inside : ∀ k, (a k).IsSupportedIn 1 lo (p ^ n * lo))
    {E : SampleSpace → κ → ZMod (p ^ n)} (hE : Uniform E) : AlwaysFull X a fun o k => (E o k).val := by
  have : NeZero p := ⟨hp.ne_zero⟩
  simpa [boxRep] using alwaysFull_intCast (X := X) hp pos le_rfl inside (uniformMod_boxRep _ hE hE.isLocal.independent_unit)

theorem hasFullNorm_sumElim {c : ι → DigitProfile} {T : SampleSpace → ι → 𝓞 F} (h : X.HasFullNorm a U) (h' : X.HasFullNorm c T)
    (obtuse : ⟪X.digitPoint a U, X.digitPoint c T⟫ ≤ 0) : X.HasFullNorm (Sum.elim a c) (concat U T) := by
  have compact : ∀ k, (Sum.elim a c k).IsCompactlySupported := Sum.rec h.isCompactlySupported h'.isCompactlySupported
  have loc := h.isLocal.concat h'.isLocal
  refine (hasFullNorm_and_reduce_eq compact loc ?_).1
  have h1 := profileInner_le_inner_digitPoint compact loc Sum.inl rfl rfl h.norm_sq_eq.ge
  have h2 := profileInner_le_inner_digitPoint compact loc Sum.inr rfl rfl h'.norm_sq_eq.ge
  have h3 := inner_add_inner_le (X.digitPoint (Sum.elim a c) (concat U T)) (X.digitPoint a U) (X.digitPoint c T)
  have h4 := sq_nonneg (dist (X.digitPoint (Sum.elim a c) (concat U T)) (X.digitPoint a U ∔ X.digitPoint c T))
  rw [dist_sq_eq, norm_coneAdd_sq, h.norm_sq_eq, h'.norm_sq_eq] at h4
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at h1 h2
  rw [show profileInner (Sum.elim a c) (Sum.elim a c) = profileInner a a + profileInner c c from Fintype.sum_sum_type _]
  linarith

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem dilate_sumElim (u : ℝ) (a : κ → DigitProfile) (c : ι → DigitProfile) :
    (fun k => dilate u (Sum.elim a c k)) = Sum.elim (fun k => dilate u (a k)) fun k => dilate u (c k) :=
  Sum.comp_elim (dilate u) a c

theorem AlwaysFull.sumElim {c : ι → DigitProfile} {T : SampleSpace → ι → 𝓞 F} (h : AlwaysFull X a U) (h' : AlwaysFull X c T)
    (obtuse : ∀ u, ⟪path X a U u, path X c T u⟫ ≤ 0) : AlwaysFull X (Sum.elim a c) (concat U T) :=
  ⟨Sum.rec h.oneDigit h'.oneDigit, fun u => dilate_sumElim u a c ▸ hasFullNorm_sumElim (h.full u) (h'.full u) (obtuse u)⟩

theorem AlwaysFull.sumElim_of_independent {c : ι → DigitProfile} {T : SampleSpace → ι → 𝓞 F} (h : AlwaysFull X a U)
    (h' : AlwaysFull X c T) (indep : Independent U T) : AlwaysFull X (Sum.elim a c) (concat U T) :=
  h.sumElim h' fun _ => (indep.inner_eq_zero (X := X) dependsOnVar_digitPoint dependsOnVar_digitPoint).le

end FontaineMazurTheory.Window
