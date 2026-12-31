import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.GreatestSubspace

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {M N Y Z : K.Mod ι} {E : K.Sub κ} {U V : K.Mod κ} {s t : ℝ}
  {S T : Set Site}

structure Basis (M : K.Mod ι) (E : K.Sub κ) where
  rel : K.Sub (κ ⊕ ι)
  source : rel.map .fst = E
  kernel : rel.comap .inl = ⊥
  image : (sub rel).relImage (ball 0) = M

namespace Basis
variable (b : Basis M E)

theorem iso : GraphIso b.rel ⊥ E (core M) (span M) :=
  ⟨b.source, b.kernel, by simpa [relImage_top] using congr(span $b.image), by simpa [relImage_bot] using congr(core $b.image)⟩

theorem sub_iso : GraphIso (sub b.rel) ⊥ (sub E) (sub (core M)) (sub (span M)) := by simpa using b.iso.hom sub

include b in
theorem rk_eq : rk E = freeRk M := by simpa [freeRk] using b.iso.rk_sub

def down (Y : K.Mod ι) : K.Mod κ := (sub b.rel).relPreimage Y

def up (U : K.Mod κ) : K.Mod ι := (sub b.rel).relImage U

@[gcongr] theorem down_mono (h : Y ≤ Z) : b.down Y ≤ b.down Z := relPreimage_mono le_rfl h
@[gcongr] theorem up_mono (h : U ≤ V) : b.up U ≤ b.up V := relImage_mono le_rfl h
@[gcongr] theorem down_within (h : Y ≲ Z) : b.down Y ≲ b.down Z := Within.rfl.relPreimage h
@[gcongr] theorem up_within (h : U ≲ V) : b.up U ≲ b.up V := Within.rfl.relImage h
@[simp] theorem down_sub (A : K.Sub ι) : b.down (sub A) = sub (b.rel.relPreimage A) := by simp [down]
@[simp] theorem up_sub (A : K.Sub κ) : b.up (sub A) = sub (b.rel.relImage A) := by simp [up]
@[simp] theorem span_down (Y : K.Mod ι) : span (b.down Y) = b.rel.relPreimage (span Y) := by simp [down]
@[simp] theorem span_up (U : K.Mod κ) : span (b.up U) = b.rel.relImage (span U) := by simp [up]
@[simp] theorem core_down (Y : K.Mod ι) : core (b.down Y) = b.rel.relPreimage (core Y) := by simp [down]
@[simp] theorem core_up (U : K.Mod κ) : core (b.up U) = b.rel.relImage (core U) := by simp [up]
@[simp] theorem down_twist (t : ℝ) (Y : K.Mod ι) : b.down (twist t Y) = twist t (b.down Y) := by simp [down]
@[simp] theorem up_twist (t : ℝ) (U : K.Mod κ) : b.up (twist t U) = twist t (b.up U) := by simp [up]
@[simp] theorem up_lat : b.up (lat E) = M := by simpa only [b.source, b.image, up] using relImage_lat_source b.rel
@[simp] theorem up_ball (t : ℝ) : b.up (ball t) = twist t M := by simpa [up] using congr(twist t $b.image)
@[simp] theorem down_le (Y : K.Mod ι) : b.down Y ≤ sub E := by simpa [down] using b.sub_iso.symm.relImage_le
@[simp] theorem up_le (U : K.Mod κ) : b.up U ≤ sub (span M) := b.sub_iso.relImage_le
@[simp] theorem le_up (U : K.Mod κ) : sub (core M) ≤ b.up U := b.sub_iso.le_relImage
@[simp] theorem relImage_source : b.rel.relImage E = span M := b.iso.relImage_source
@[simp] theorem relImage_bot : b.rel.relImage ⊥ = core M := b.iso.relImage_kernel
@[simp] theorem relPreimage_span : b.rel.relPreimage (span M) = E := by simpa using b.iso.symm.relImage_source
@[simp] theorem relPreimage_core : b.rel.relPreimage (core M) = ⊥ := by simpa using b.iso.symm.relImage_kernel
@[simp] theorem relPreimage_le (A : K.Sub ι) : b.rel.relPreimage A ≤ E := by simpa using b.iso.symm.relImage_le

theorem rk_relPreimage (A : K.Sub ι) : rk (b.rel.relPreimage A) = exc (A ⊓ span M) (core M) := by simpa using b.iso.symm.rk_relImage A

@[simp] theorem down_up (U : K.Mod κ) : b.down (b.up U) = U ⊓ sub E := by simp [down, up, b.sub_iso.relPreimage_relImage]
theorem up_down (Y : K.Mod ι) : b.up (b.down Y) = Y ⊓ sub (span M) ⊔ sub (core M) := b.sub_iso.relImage_relPreimage Y
theorem up_down_of_le (l : Y ≤ sub (span M)) (c : core M ≤ core Y) : b.up (b.down Y) = Y := by simp [up_down, l, le_core_iff.1 c]
@[simp] theorem down_self : b.down M = lat E := by simpa [-down_up] using b.down_up (lat E)

theorem down_sup (l : Y ≤ sub (span M)) (Z : K.Mod ι) : b.down (Y ⊔ Z) = b.down Y ⊔ b.down Z := by simpa [down] using b.sub_iso.symm.relImage_sup l Z

theorem down_inf (l : core M ≤ core Y) (Z : K.Mod ι) : b.down (Y ⊓ Z) = b.down Y ⊓ b.down Z := by
  simpa [down] using b.sub_iso.symm.relImage_inf (le_core_iff.1 l) Z

theorem up_sup (l : U ≤ sub E) (V : K.Mod κ) : b.up (U ⊔ V) = b.up U ⊔ b.up V := b.sub_iso.relImage_sup l V
@[simp] theorem up_inf (U V : K.Mod κ) : b.up (U ⊓ V) = b.up U ⊓ b.up V := b.sub_iso.relImage_inf bot_le V

@[simp] theorem down_inf_twist (Y : K.Mod ι) (t : ℝ) : b.down (Y ⊓ twist t M) = b.down Y ⊓ ball t := by
  rw [inf_comm, b.down_inf (by simp), inf_comm]; simp [twist_lat, ← inf_assoc]

@[simp] theorem down_inf_self (Y : K.Mod ι) : b.down (Y ⊓ M) = b.down Y ⊓ ball 0 := by simpa only [twist_zero] using b.down_inf_twist Y 0

@[simp] theorem down_sup_twist (Y : K.Mod ι) (t : ℝ) : b.down (Y ⊔ twist t M) = b.down Y ⊔ twist t (lat E) := by
  rw [sup_comm, b.down_sup (by simp [le_sub_span]), sup_comm]; simp

theorem down_le_ball (l : Y ≤ twist t M) : b.down Y ≤ ball t := (b.down_mono l).trans (by simp [twist_lat])

theorem down_le_iff : b.down Y ≤ V ↔ Y ⊓ sub (span M) ≤ b.up V := by
  refine ⟨fun h => le_sup_left.trans ((b.up_down Y).ge.trans (b.up_mono h)), fun h => ?_⟩
  simpa using b.down_mono ((b.up_down Y).le.trans (sup_le h (b.le_up V)))

theorem down_le_down_iff : b.down Y ≤ b.down Z ↔ Y ⊓ sub (span M) ≤ Z ⊔ sub (core M) := by
  rw [down_le_iff, up_down, sup_comm, ← sup_inf_assoc_of_le _ (by simp), sup_comm]; simp

theorem down_within_down_iff : b.down Y ≲ b.down Z ↔ Y ⊓ sub (span M) ≲ Z ⊔ sub (core M) :=
  exists_congr fun t => by rw [← down_twist, down_le_down_iff]; simp

theorem len_down' (Y Z : K.Mod ι) (w : Y ⊓ sub (span M) ≲ Z ⊔ sub (core M) := by within) :
    len (b.down Y) (b.down Z) = len (Y ⊓ sub (span M)) (Z ⊔ sub (core M)) := by simpa [down] using b.sub_iso.symm.len_relImage' Y Z w

theorem len_down (l : span Y ≤ span M) (c : core M ≤ core Z) (w : Y ≲ Z := by within) : len (b.down Y) (b.down Z) = len Y Z := by
  rw [b.len_down' Y Z, inf_eq_left.2 (span_le_iff.1 l), sup_eq_left.2 (le_core_iff.1 c)]

theorem len_up (l : U ≤ sub E) (w : U ≲ V := by within) : len (b.up U) (b.up V) = len U V := b.sub_iso.len_relImage l bot_le w

theorem len_down_ball (Y : K.Mod ι) (t : ℝ) (w : Y ≲ M := by within) : len (b.down Y) (ball t) = len Y (twist t M) := by
  rw [← b.len_down w.span_le (by simp), down_twist, down_self, twist_lat, inf_comm, len_inf_of_le (b.down_le Y)]

theorem len_down_sup_ball (Y Z : K.Mod ι) (t : ℝ) (w : Y ≲ M := by within) : len (b.down Y) (b.down Z ⊔ ball t) = len Y (Z ⊔ twist t M) := by
  rw [← b.len_down w.span_le (by simp), down_sup_twist, twist_lat, inf_comm, ← sup_inf_assoc_of_le _ (b.down_le Z), len_inf_of_le (b.down_le Y)]

theorem lies_down (o : On S b.rel) (y : Lies S Y) : Lies S (b.down Y) := (Lies S).relPreimage (lies_sub.2 o) y
theorem lies_up (o : On S b.rel) (u : Lies S U) : Lies S (b.up U) := (Lies S).relImage (lies_sub.2 o) u

@[simps] def copy (g : Equiv.Perm Site) {F : K.Sub κ} (m : move g M = N) (e : perm g E = F) : Basis N F where
  rel := perm g b.rel
  source := by rw [← Hom.map_map, b.source, e]
  kernel := by rw [← Hom.map_comap, b.kernel, Lax.map_bot]
  image := by simpa [m] using congr(move g $b.image)

theorem down_copy (g) {F : K.Sub κ} (m : move g M = N) (e : perm g E = F) (Y : K.Mod ι) : (b.copy g m e).down (move g Y) = move g (b.down Y) := by
  simp [down]

end Basis

theorem nonempty_basis (r : rk E = freeRk M) : Nonempty (Basis M E) := by
  obtain ⟨S, e⟩ := exists_image M
  obtain ⟨R, F, i, m⟩ := exists_graphIso_relImage S
  let b : Basis M F := ⟨R, i.source, i.kernel, m.trans e⟩
  obtain ⟨Q, j, -, l⟩ := exists_integral_iso (r.trans b.rk_eq.symm)
  exact ⟨R.relComp Q, (i.relComp j).source, (i.relComp j).kernel, by rw [Hom.map_relComp, relImage_relComp, l]; exact b.up_lat⟩

theorem exists_basis (M : K.Mod ι) : ∃ E : K.Sub ι, Data.const E ∧ Nonempty (Basis M E) := by
  obtain ⟨E, c, -, -, r⟩ := (const_isRich (K := K)).exists_between (ι := ι) (t := freeRk M) (Class.bot _) (Class.top _) bot_le (by simp)
    ((freeRk_le M).trans (rk_mono le_top))
  exact ⟨E, c, nonempty_basis r⟩

theorem nonempty_basis_span (M : K.Mod ι) (w : M ≲ ball 0 := by within) : Nonempty (Basis M (span M)) := nonempty_basis (freeRk_eq M).symm

theorem exists_basis_fresh {A : Set Site} (r : rk E = freeRk M) (cS : S.Countable) (cA : A.Countable) (m : Lies S M) (e : On S E) :
    ∃ (b : Basis M E) (T : Set Site), T.Countable ∧ Disjoint S T ∧ Disjoint A T ∧ On (S ∪ T) b.rel := by
  obtain ⟨b⟩ := nonempty_basis r
  obtain ⟨g, T, f, h⟩ := exists_perm_fresh cS cA b.rel
  exact ⟨b.copy g (Lies.fixed m f) (On.fixed e f), T, h⟩

theorem exists_basis_off {A : Set Site} (r : rk E = freeRk M) (c : A.Countable) (m : Lies Aᶜ M) (e : On Aᶜ E) : ∃ b : Basis M E, On Aᶜ b.rel := by
  obtain ⟨S, l, n, m⟩ := Lies.exists_countable m
  obtain ⟨S', l', n', e⟩ := On.exists_countable e
  obtain ⟨b, T, -, -, d, o⟩ := exists_basis_fresh r (n.union n') c (Lies.inl m) (On.inr e)
  exact ⟨b, by sites⟩

theorem exists_basis_indep {X : K.Sub μ} (a : Apart M (sub X)) (w : M ≲ ball 0 := by within) : ∃ b : Basis M (span M), Indep b.rel X := by
  obtain ⟨S, x, m⟩ := a.symm
  obtain ⟨A, l, c, x⟩ := On.exists_countable (lies_sub.1 x)
  have m := Lies.mono m (Set.compl_subset_compl.2 l)
  obtain ⟨b, o⟩ := exists_basis_off (freeRk_eq M).symm c m (Lies.span m)
  exact ⟨b, Indep.symm ⟨A, x, o⟩⟩

theorem len_twist_eq_freeRk (M : K.Mod ι) (h : 0 ≤ t) : len M (twist t M) = t * freeRk M := by
  obtain ⟨E, -, ⟨b⟩⟩ := exists_basis M
  rw [← b.len_down_ball M t, b.down_self, len_lat_ball E h, b.rk_eq]

theorem len_le_mul_freeRk (h : 0 ≤ t) (l : twist t M ≤ N) : len M N ≤ t * freeRk M := (len_mono_right M l).trans_eq (len_twist_eq_freeRk M h)

end RankTwoForms.ValuedField
