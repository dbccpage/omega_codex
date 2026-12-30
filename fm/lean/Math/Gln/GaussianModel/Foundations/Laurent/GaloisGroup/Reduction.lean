import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Basic

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Label
variable {R : Type} [OpField R] {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H] {Y : Cover R G} {N : Subgroup G} {π : H →ₜ* G}
set_option linter.unusedSectionVars false

@[simp] theorem range_subHom : (subHom N : N →* G).range = N := N.range_subtype

theorem Label.In.of_subgroup [c : IsClosed (N : Set G)] {v : Label R N} {S : Set R} (h : (v.map Subtype.val).In S) : v.In S := fun B => by
  by_cases b : MeasurableSet B
  · have m : MeasurableSet (Subtype.val '' B) := c.measurableSet.subtype_image b
    simpa [m] using h (Subtype.val '' B)
  · simpa [junk _ b] using h ∅

namespace Cover

theorem connected_iff_push {Z : Cover R H} (i : Injective π) : Z.Connected ↔ (Z.push π).HasGroup (π : H →* G).range := by
  rw [MonoidHom.range_eq_map]
  exact ⟨(·.hasGroup.push π), fun h => connected_iff.2 fun _ k => Subgroup.map_injective (f := π.1) i (h.eq_of_le (k.push π) (Subgroup.map_mono le_top))⟩

variable [c : IsClosed (N : Set G)] {Z Z' : Cover R N}

theorem IsSection.exists_reduction {s : Frame →[Sym] Label R (G ⧸ N)} (h : Y.IsSection s) {r : G ⧸ N → G} (m : Measurable r) (e : ∀ t, ↑(r t) = t) :
    ∃ (Z : Cover R N) (n : Link R G), (Z.push (subHom N)).IsIso Y n ∧ ∀ a b, a ⫫ b →
      n a b = ((s a).map r)⁻¹ * Y a b ∧ (Z a b).map Subtype.val = ((s a).map r)⁻¹ * Y a b * (s b).map r := by
  obtain ⟨f, u, k, p, q⟩ : ∃ f u, Y.Monodromy (AlgClosure.emb R) (AlgClosure.action R) u f ∧ (∀ d, f d ∈ N) ∧
      ∀ a, (s a).image (AlgClosure.emb R) = (u a).map (↑) QuotientGroup.measurable_coe := by
    obtain ⟨f, u, k⟩ := Y.exists_hom
    obtain ⟨g, p, q⟩ := QuotientGroup.mk_surjective.exists.1 (k.exists_point h)
    exact ⟨_, _, k.translate g, fun d => by simpa [QuotientGroup.eq, mul_assoc] using (p d).symm, by simp [q]⟩
  let v : Frame →[Sym] Label _ N := mapOn u (fun x => ⟨(r x)⁻¹ * x, QuotientGroup.eq.1 (e _)⟩) ((m.comp QuotientGroup.measurable_coe).inv.mul measurable_id).subtype_mk
  have : (AlgClosure.action R).Moves v ⟨f.codRestrict N p, f.continuous.subtype_mk _⟩ := fun d a => by
    simp only [v, mapOn_apply, image_map, k.3 d a, map_map]; congr; ext; simp [p, mul_assoc]; rfl
  obtain ⟨Z, j⟩ := this.exists_cover k.1
  obtain ⟨n, i, t⟩ := (j.push (subHom N)).exists_isIso k
  refine ⟨Z, n, i, fun a b ab => ?_⟩
  obtain ⟨P, x⟩ := k.2.exists_joint ab
  have y := And.intro congr($t a b) (j.2 ab)
  simp only [toLink_image, Link.image_apply] at x y
  simp [← Label.image_inj (R := R) (AlgClosure.emb R), q, x, y, ab, v, mul_assoc]

theorem reduces_iff_push : Y.Reduces N ↔ ∃ Z : Cover R N, Z.push (subHom N) ≋ Y := by
  refine ⟨fun ⟨_, _, h⟩ => ?_, fun ⟨Z, i⟩ => ((reduces_top.push _).of_iso i).mono (Subgroup.map_subtype_le _) c⟩
  obtain ⟨r, m, e⟩ := exists_representatives N
  exact (h.exists_reduction m e).imp fun _ => .imp fun _ => And.left

theorem Isomorphic.connected_iff_hasGroup (i : Z.push (subHom N) ≋ Y) : Z.Connected ↔ Y.HasGroup N := by
  rw [connected_iff_push (π := subHom N) Subtype.val_injective, range_subHom, i.hasGroup_iff]

theorem HasGroup.exists_reduction (h : Y.HasGroup N) : ∃ Z : Cover R N, Z.Connected ∧ Z.push (subHom N) ≋ Y :=
  (reduces_iff_push.1 h.1).imp fun _ i => ⟨i.connected_iff_hasGroup.2 h, i⟩

variable [N.Normal]

variable (N) in
def _root_.GaussianFoundations.Laurent.normalHom (g : G) : N →ₜ* N :=
  ⟨(MulAut.conjNormal g).toMonoidHom, ((IsTopologicalGroup.continuous_conj g).comp continuous_subtype_val).subtype_mk _⟩

@[simp] theorem _root_.GaussianFoundations.Laurent.normalHom_apply (g : G) (x) : (normalHom N g x : G) = g * x * g⁻¹ := rfl

theorem Isomorphic.exists_coset (i : Z'.push (subHom N) ≋ Z.push (subHom N)) : ∃ g, Z' ≋ Z.push (normalHom N g) := by
  obtain ⟨f, h⟩ := Z.exists_hom; obtain ⟨f', k⟩ := Z'.exists_hom
  refine (((k.push _).iso_iff (h.push _)).1 i).imp fun g e => k.iso ?_
  convert h.push (normalHom N g); ext d
  have := congr($e d); simp at this; simp [this, mul_assoc]

theorem iso_of_index {σ : R →ₒ R} {Z : ℕ → Cover R N} (s : ∀ n, Z (n + 1) ≋ (Z n).image σ) (i : (Z 1).push (subHom N) ≋ (Z 0).push (subHom N)) :
    Z N.index ≋ Z 0 := by
  obtain ⟨g, e⟩ := i.exists_coset
  have k n : Z n ≋ (Z 0).push (normalHom N (g ^ n)) := by
    induction n with
    | zero => rw [show normalHom N (g ^ 0) = .id N by ext; simp, push_id]
    | succ n h =>
      refine (s n).trans ((h.image σ).trans ?_)
      convert ((s 0).symm.trans e).push (normalHom N (g ^ n)) using 1 <;> simp
      congr 1; ext; simp [pow_succ, mul_assoc]
  refine (k _).trans ?_
  convert (Z 0).push_conjHom ⟨_, N.pow_index_mem g⟩⁻¹; ext; simp

end Cover
end GaussianFoundations.Laurent
