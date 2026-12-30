import Gln.GaussianModel.Foundations.Laurent.TwoVariables.GenericPointRadius
import Gln.GaussianModel.Foundations.Laurent.Transport.Basic
import Gln.GaussianModel.Foundations.Laurent.Transport.Slopes

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Label Ser
variable {F F' : Type} [OpField F] [OpField F'] {ι : Type*}
  {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H]
  {σ τ D D' E : ℝ} {n p q : ℕ}

theorem Ser.Lifts.valAt {A X : Ser (Ser F)} (h : Lifts A X) (z : 0 ≤ D) (v : A ∈ ValAt 0 (-D)) : X ∈ ValAt (2 * D) (-D) := ValAt.of_approx fun n => by
  let S : Subring (Ser (Ser F)) := { ValAt (2 * D) 0 with one_mem' := ValAt.one, mul_mem' := fun h k => ValAt.mul_le h k }
  have e : A * A - A ∈ ValAt 0 (-2 * D) := sub_mem (ValAt.mul_le v v) (ValAt.mono v (by linarith))
  have w := ValAt.mono_radius (s := 2 * D) v (by linarith)
  obtain ⟨y, m, k⟩ := h.approx (S := S) (ValAt.mono (ValAt.tail e h.error (by linarith)) (by linarith)) n
  exact ⟨_, add_mem w (ValAt.mul_le (sub_mem (add_mem w w) (ValAt.mono ValAt.one (by linarith))) m), k⟩

theorem Ser.ord_pow_sub_one (z : (n : Scalar F) ≠ 0) : ord ((1 + t F) ^ n - 1) = 1 := by
  have : algebraMap _ (Ser F) ((1 + t F) ^ n - 1 - C.scalar n * t F) ∈ Val 2 := by
    clear z; induction n with
    | zero => simp
    | succ n k =>
      rw [show (1 + t F) ^ (n + 1) - 1 - C.scalar (n + 1 : ℕ) * t F = (1 + t F) * ((1 + t F) ^ n - 1 - C.scalar n * t F) + C.scalar n * t F ^ 2 by simp; ring,
        map_add, map_mul, map_mul _ _ (_ ^ 2)]
      exact add_mem (Val.mul_le Val.scalar k (by simp)) (Val.mul_le Val.C Val.scalar (by simp))
  have c := (map_ne_zero C.scalar).2 z
  have o : ord (C.scalar n * t F) = 1 := by rw [ord_mul c t_ne_zero, ord_C]; simp
  exact o ▸ (ord_eq_of_sub (mul_ne_zero c t_ne_zero) this (by rw [o]; simp)).2

namespace Cover
variable {Y Y' : Cover (Ser F) G} {Z : Cover (Ser F) H}

theorem liftSet_subset {Z Z' : Cover (Ser (Ser F)) G} {m : Link (Ser F) G} (h : Z.toLink.EntryIdempotentsMem (ValAt (F := F) 0 (-D))) (k : Z'.toLink.EntryIdempotentsMem (ValAt (F := F) 0 (-D')))
    (p : m.Poles E) (z : 0 ≤ D + E + D') : liftSet Z Z' m ⊆ ValAt (F := F) (2 * (D + E + D')) (-(D + E + D')) :=
  (isClosed_valAt ..).closure_subset_iff.2 fun _ ⟨_, l, s⟩ => l.valAt z <| s _ fun _ _ _ _ _ _ _ =>
    ValAt.mul_le (ValAt.mul (h _ _ _) (ValAt.C (p _ _ _))) (k _ _ _)

theorem Poles.slopeLE (h : Y.Poles D) : Y.SlopeLE (6 * D) := by
  obtain ⟨M, i, v, m⟩ := Y.exists_between deforms_taylor deforms_C
  obtain rfl := i.eq_between deforms_taylor deforms_C v
  have := h.nonneg
  exact ⟨by linarith, (m.mono (liftSet_subset (E := D) h.link.in_taylor h.link.in_C (by simpa) (by linarith))).slopeLE.mono (by linarith)⟩

namespace SlopeLE

theorem meromorphic (h : Y.SlopeLE σ) : Y.Meromorphic := let ⟨c, k⟩ := h.link _ (lt_add_one σ); ⟨-c, fun a b B => by simpa using (k a b B).2 0⟩
theorem mono (h : Y.SlopeLE σ) (l : σ ≤ τ) : Y.SlopeLE τ := ⟨h.nonneg.trans l, h.link.mono l⟩
theorem push (h : Y.SlopeLE σ) (π : G →ₜ* H) : (Y.push π).SlopeLE σ := ⟨h.nonneg, by simpa using h.link.push π⟩
theorem prod (h : Y.SlopeLE σ) (k : Z.SlopeLE σ) : (Y.prod Z).SlopeLE σ := ⟨h.nonneg, by simpa using h.link.prod k.link⟩

theorem of_iso (h : Y'.SlopeLE σ) (i : Y ≋ Y') (k : Y.Meromorphic) : Y.SlopeLE σ := by
  obtain ⟨m, i⟩ := i; obtain ⟨D, p⟩ := i.meromorphic k h.meromorphic
  exact ⟨h.nonneg, i.transport_eq ▸ ((p.in_taylor.slopeLE.mono h.nonneg).mul h.link).mul (p.in_C.slopeLE.mono h.nonneg).inv⟩

theorem slope_le (h : Y.SlopeLE σ) : Y.slope ≤ σ := csInf_le ⟨0, fun _ h => h.nonneg⟩ h

end SlopeLE

theorem slope_nonneg (Y : Cover (Ser F) G) : 0 ≤ Y.slope := Real.sInf_nonneg fun _ h => h.nonneg

theorem Meromorphic.slopeLE (h : Y.Meromorphic) : Y.SlopeLE Y.slope := ⟨Y.slope_nonneg, fun r l =>
  let ⟨_, k, l⟩ := exists_lt_of_csInf_lt (s := {σ | Y.SlopeLE σ}) ⟨_, h.choose_spec.slopeLE⟩ l; k.link r l⟩

theorem slopeLE_iff : Y.SlopeLE σ ↔ Y.Meromorphic ∧ Y.slope ≤ σ := ⟨fun h => ⟨h.meromorphic, h.slope_le⟩, fun h => h.1.slopeLE.mono h.2⟩
theorem tame_iff : Y.Tame ↔ Y.Meromorphic ∧ Y.slope = 0 := by rw [Tame, slopeLE_iff, Y.slope_nonneg.ge_iff_eq']

theorem Isomorphic.slope_eq (i : Y ≋ Y') (h : Y.Meromorphic) (k : Y'.Meromorphic) : Y.slope = Y'.slope :=
  (k.slopeLE.of_iso i h).slope_le.antisymm (h.slopeLE.of_iso i.symm k).slope_le

theorem slopeLE_of_push [Finite ι] {H : ι → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, CGroup (H i)]
    (π : ∀ i, G →ₜ* H i) (inj : ∀ g, (∀ i, π i g = 1) → g = 1) (z : 0 ≤ σ) (h : ∀ i, (Y.push (π i)).SlopeLE σ) : Y.SlopeLE σ := ⟨z, fun r l => by
  have := Fintype.ofFinite ι
  choose c k using fun i => (h i).link r l
  simp only [transport_push] at k
  exact ⟨_, fun a b => in_of_separating (ValAt r) (isClosed_valAt r) ValAt.one ValAt.mul (fun i => (map_continuous (π i)).measurable)
    (fun x y e => mul_inv_eq_one.1 (inj _ (by simp [e]))) fun i => k i a b⟩⟩

@[simp] theorem slopeLE_map_iff {φ : F →ₒ F'} : (Y.image (Ser.map φ)).SlopeLE σ ↔ Y.SlopeLE σ := by
  constructor <;> exact fun h => ⟨h.1, by simpa [Link.slopeLE_map_iff (scales_map φ)] using h.2⟩

@[simp] theorem slope_map (φ : F →ₒ F') : (Y.image (Ser.map φ)).slope = Y.slope := by simp [slope]

theorem SlopeLE.subst {s : Scalar (Ser F)} (h : Y.SlopeLE σ) (p : 0 < ord s) : (Y.image (subst s)).SlopeLE (ord s * σ) := by
  have z := ne_zero_of_ord p
  have o : (0 : ℝ) ≤ ord s * σ := mul_nonneg (mod_cast p.le) h.nonneg
  obtain ⟨u, d⟩ : ∃ u, u = C.scalar s⁻¹ * taylor.scalar s - 1 := ⟨_, rfl⟩
  have e : taylor.scalar s = C.scalar s * (1 + u) := by simp [d, z]
  obtain rfl | n := eq_or_ne u 0
  · have : taylor.comp (Ser.subst s) = C.comp (Ser.subst s) := weak_ext (Null.discrete F).ser.ser (by simp) (by simpa [p] using e)
    refine ⟨o, ?_⟩
    rw [transport, between_image, this, between_self (deforms_C.comp _), ← Link.image_image]
    exact (h.meromorphic.choose_spec.link.subst p).in_C.slopeLE.mono o
  replace d : algebraMap _ _ u = C (algebraMap _ (Ser F) s⁻¹) * taylor (algebraMap _ _ s) - 1 := by rw [d, map_sub, map_one, map_mul]; rfl
  have v : algebraMap _ (Ser (Ser F)) u ∈ ValAt 0 0 := d ▸ sub_mem (ValAt.mul_le (ValAt.C Val.scalar) (ValAt.taylor Val.scalar) (by simp)) ValAt.one
  have l : (1 : ℝ) ≤ ord u := (scalar_mem_val_iff n).1 <| mem_val_one.2 ⟨v.1, by
    rw [d, map_sub, coeff_C_mul (Val.series (deforms_taylor.val _)), deforms_taylor.coeff, OpHom.id_apply, ← map_mul, inv_mul_cancel₀ z]; simp⟩
  have q : 0 < ord u := Int.cast_pos.1 (one_pos.trans_le l)
  refine ⟨o, Y.transport_subst p q e ▸ (Link.SlopeLE.subst ?_ o q v).mono (div_le_self o l)⟩
  simpa [Link.slopeLE_map_iff (scales_subst p), p.ne'] using h.link

theorem slopeLE_subst_iff {s : Scalar (Ser F)} (o : ord s = 1) : (Y.image (subst s)).SlopeLE σ ↔ Y.SlopeLE σ :=
  let ⟨u, p, _, e⟩ := exists_subst_inverse o
  ⟨fun h => by simpa [p, e] using h.subst (s := u) (by omega), fun h => by simpa [o] using h.subst (s := s) (by omega)⟩

theorem slopeLE_expand_iff (z : (n : Scalar F) ≠ 0) : (Y.image (expand n)).SlopeLE σ ↔ Y.SlopeLE (σ / n) := by
  have y : n ≠ 0 := fun e => by simp [e] at z
  have o := ord_pow_sub_one z
  have e (p : 0 ≤ σ) : (Y.image (expand n)).transport.SlopeLE σ ↔ Y.transport.SlopeLE (σ / n) := by
    rw [← Link.slopeLE_map_iff (scales_expand y), expand, Y.transport_subst (u := (Ser.map C).scalar ((1 + t F) ^ n - 1)) (ord_t_pow_pos y)
      (by rw [ord_map]; omega) (by simp [mul_pow]), Link.slopeLE_subst_iff p o]
  have s : 0 ≤ σ / n ↔ 0 ≤ σ := by rw [le_div_iff₀ (by positivity), zero_mul]
  exact ⟨fun h => ⟨s.2 h.1, (e h.1).1 h.2⟩, fun h => ⟨s.1 h.1, (e (s.1 h.1)).2 h.2⟩⟩

theorem slope_expand (z : (n : Scalar F) ≠ 0) : (Y.image (expand n)).slope = n * Y.slope := by
  have y : (n : ℝ) ≠ 0 := fun e => by simp [Nat.cast_eq_zero.1 e] at z
  rw [slope, slope, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg n.cast_nonneg]; congr 1; ext
  simp [mem_smul_set_iff_inv_smul_mem₀ y, slopeLE_expand_iff z, inv_mul_eq_div]

theorem isIso_atRadius (h : Y.transport.EntryIdempotentsMem (ValAt (F := F) (p / q) E)) (hp : p ≠ 0) (hq : q ≠ 0) : Y.transport.Bounded (atRadius p q) ∧
    (Y.image (radius p q)).IsIso (Y.image ((expand q).comp (Ser.map C))) (Y.transport.value (atRadius p q)) := by
  have b {m : Link (Ser (Ser F)) G} {r a} (h : m.EntryIdempotentsMem (ValAt (F := F) r a)) (l : r ≤ p / q) : m.Bounded (atRadius p q) := ⟨_, h.mono (valAt_le_dom hq l a)⟩
  have m := SlopeLE.meromorphic ⟨by positivity, h.slopeLE⟩
  refine ⟨b h le_rfl, ?_⟩
  convert Y.isIso_transport.value (b h le_rfl) <;> symm
  · exact Bounded.value_eq (b m.choose_spec.link.in_taylor (by positivity)) (by simp [hp, hq, m.series])
  · exact Bounded.value_eq (b m.choose_spec.link.in_C (by positivity)) (by simp [m.series])

theorem SlopeLE.in_valAt (h : Y.SlopeLE σ) (k : Y.Poles D) : Y.transport.EntryIdempotentsMem (ValAt (F := F) σ (-(2 * D))) := fun a b B => ValAt.of_gt fun r l => by
  obtain ⟨p, q, hp, hq, x, y⟩ := exists_radius h.nonneg l
  obtain ⟨c, v⟩ := h.link _ x
  obtain ⟨d, i⟩ := isIso_atRadius v hp hq
  have := i.poles (k.image (scales_radius hp hq)) (k.image ((scales_expand hq).comp (scales_map C))) a b B
  rw [Link.value_apply, d.apply] at this
  exact ValAt.mono_radius ((ValAt.atRadius_mem_iff (v a b B) hq le_rfl).1 (Val.mono this (by linarith))) y.le

theorem SlopeLE.iso_radius (h : Y.SlopeLE (p / q)) (hp : p ≠ 0) (hq : q ≠ 0) : Y.image (radius p q) ≋ Y.image ((expand q).comp (Ser.map C)) :=
  (isIso_atRadius (h.in_valAt h.meromorphic.choose_spec) hp hq).2.iso

theorem IsIso.transport_radius {m} (h : (Y.image (radius p q)).IsIso (Y'.image (Ser.map C)) m) (hp : p ≠ 0) (hq : q ≠ 0) :
    Y.transport.image (Ser.map (radius p q)) = m.image (slide p) * (m.image C)⁻¹ := by
  have := h.between_eq (deforms_slide (p := p)) deforms_C
  rwa [between_image, between_image, slide_comp_radius hp hq, ← map_transport, ← slide_comp_map (p := p), between_self (deforms_slide.comp _),
    ← Link.image_image, ← toLink_image, (h.right.image _).eq] at this

theorem slopeLE_of_iso_radius (i : Y.image (radius p q) ≋ Y'.image (Ser.map C)) (h : Y.Meromorphic) (k : Y'.Meromorphic) (hp : p ≠ 0) (hq : q ≠ 0) :
    Y.SlopeLE (p / q) := by
  obtain ⟨m, i⟩ := i
  obtain ⟨D, v⟩ := i.meromorphic (h.image (scales_radius hp hq)) (k.map C)
  refine ⟨by positivity, (Link.slopeLE_map_iff (scales_radius hp hq)).1 (i.transport_radius hp hq ▸ ?_)⟩
  exact (Link.EntryIdempotentsMem.slopeLE (m := m.image _) fun a b B => ValAt.slide hp (v a b B)).mul (v.in_C.slopeLE.mono p.cast_nonneg).inv

namespace Tame

theorem slopeLE (h : Y.Tame) : Y.SlopeLE 0 := h
theorem meromorphic (h : Y.Tame) : Y.Meromorphic := h.slopeLE.meromorphic
theorem slope_eq (h : Y.Tame) : Y.slope = 0 := (tame_iff.1 h).2
theorem push (h : Y.Tame) (π : G →ₜ* H) : (Y.push π).Tame := h.slopeLE.push π
theorem prod (h : Y.Tame) (k : Z.Tame) : (Y.prod Z).Tame := h.slopeLE.prod k
theorem of_iso (h : Y'.Tame) (i : Y ≋ Y') (k : Y.Meromorphic) : Y.Tame := h.slopeLE.of_iso i k
theorem map (h : Y.Tame) (φ : F →ₒ F') : (Y.image (Ser.map φ)).Tame := slopeLE_map_iff.2 h

theorem subst (h : Y.Tame) (s) : (Y.image (subst s)).Tame := by
  by_cases p : 0 < ord s
  exacts [(h.slopeLE.subst p).mono (by simp), by simpa [subst_of_not_ord_pos p]]

theorem expand (h : Y.Tame) (n) : (Y.image (expand n)).Tame := h.subst _

theorem iso_dilate (h : Y.Tame) : Y.image ((dilate (1 + t F)).comp (Ser.map C)) ≋ Y.image (Ser.map C) := by
  have b {m : Link (Ser (Ser F)) G} {a} (h : m.EntryIdempotentsMem (ValAt (F := F) 0 a)) : m.Bounded Ser.swap :=
    ⟨⌈-a⌉₊, h.mono fun _ v => Val₂.mono (valAt_zero (F := F) ▸ v) (neg_le.1 (Nat.le_ceil _)) (by simp)⟩
  obtain ⟨D, k⟩ := h.meromorphic
  convert (Y.isIso_transport.value (b (h.slopeLE.in_valAt k))).iso <;> symm
  · exact Bounded.value_eq (b k.link.in_taylor) (by simp [h.meromorphic.series, swap_taylor])
  · exact Bounded.value_eq (b k.link.in_C) (by simp [h.meromorphic.series])

end Tame

theorem Poles.tame (h : Y.Poles 0) : Y.Tame := h.slopeLE.mono (by simp)
@[simp] theorem tame_one : (1 : Cover (Ser F) G).Tame := poles_one.tame
@[simp] theorem tame_map_iff {φ : F →ₒ F'} : (Y.image (Ser.map φ)).Tame ↔ Y.Tame := slopeLE_map_iff
theorem tame_expand_iff (z : (n : Scalar F) ≠ 0) : (Y.image (expand n)).Tame ↔ Y.Tame := by simp [Tame, slopeLE_expand_iff z]

theorem tame_of_push [Finite ι] {H : ι → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, CGroup (H i)]
    (π : ∀ i, G →ₜ* H i) (inj : ∀ g, (∀ i, π i g = 1) → g = 1) (h : ∀ i, (Y.push (π i)).Tame) : Y.Tame := slopeLE_of_push π inj le_rfl h

theorem Meromorphic.tame_of_iso (h : Y.Meromorphic) (i : Y.image (Ser.expand n) ≋ Y) (z : (n : Scalar F) ≠ 0) (o : n ≠ 1) : Y.Tame :=
  tame_iff.2 ⟨h, eq_zero_of_mul_eq_self_left (mod_cast o) ((slope_expand z).symm.trans (i.slope_eq (h.expand n) h))⟩

end Cover
end GaussianFoundations.Laurent
