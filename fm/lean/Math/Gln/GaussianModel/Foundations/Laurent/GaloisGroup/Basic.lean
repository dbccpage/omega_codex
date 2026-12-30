import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Monodromy
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.OperatorGaloisTheory

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Label AlgClosure
variable {R R' L : Type} [OpField R] [OpField R'] [OpField L] {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H] {Δ : Type} [Group Δ] [TopologicalSpace Δ]
  {T : Type*} [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T] [StandardBorelSpace T]
  {Y Y' : Cover R G} {Z : Cover R H} {f f' : AbsGal R →ₜ* G} {Γ Γ' N : Subgroup G} {φ : R →ₒ R'}
set_option linter.unusedSectionVars false

theorem range_hom_comp (π : G →ₜ* H) (f : Δ →ₜ* G) : (π.comp f : Δ →* H).range = (f : Δ →* G).range.map π := (MonoidHom.map_range ..).symm

namespace OpHom
variable (φ)

def toClosure : AlgClosure R →ₒ AlgClosure R' := ((galois R).isGalois.exists_lift ((emb R').comp φ)).choose

@[simp] theorem toClosure_comp : φ.toClosure.comp (emb R) = (emb R').comp φ := ((galois R).isGalois.exists_lift _).choose_spec
@[simp] theorem toClosure_emb (x) : φ.toClosure (emb R x) = emb R' (φ x) := congr($φ.toClosure_comp x)

theorem exists_toGal : ∃ r : AbsGal R' →ₜ* AbsGal R, ∀ d x, action R' d (φ.toClosure x) = φ.toClosure (action R (r d) x) :=
  (galois R).exists_restriction (faithful R) _ _ (by simp [(galois R').fixes])

def toGal : AbsGal R' →ₜ* AbsGal R := φ.exists_toGal.choose

theorem act_toClosure : ∀ d x, action R' d (φ.toClosure x) = φ.toClosure (action R (φ.toGal d) x) := φ.exists_toGal.choose_spec

end OpHom

namespace Cover

theorem exists_solution [AlgClosed R] (Y : Cover R G) : ∃ u, Y.Solves u := iso_one_iff.1 (AlgClosed.iso_one Y)

def HasHom (Y : Cover R G) (f : AbsGal R →ₜ* G) : Prop := ∃ u, Y.Monodromy (emb R) (action R) u f

theorem exists_hom (Y : Cover R G) : ∃ f, Y.HasHom f :=
  let ⟨u, s⟩ := (Y.image (emb R)).exists_solution; (s.exists_monodromy (galois R)).imp fun _ h => ⟨u, h⟩

theorem exists_of_hom (f : AbsGal R →ₜ* G) : ∃ Y : Cover R G, Y.HasHom f :=
  let ⟨u, m⟩ := (galois R).exists_label (faithful R) f; (m.exists_cover (galois R)).imp fun _ h => ⟨u, h⟩

namespace HasHom

theorem conj (g : G) : Y.HasHom f → Y.HasHom ((conjHom g).comp f) := fun ⟨_, h⟩ => ⟨_, h.translate g⟩
theorem push (π : G →ₜ* H) : Y.HasHom f → (Y.push π).HasHom (π.comp f) := fun ⟨_, h⟩ => ⟨_, h.push π⟩
theorem prod {g} : Y.HasHom f → Z.HasHom g → (Y.prod Z).HasHom (f.prod g) := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.prod k⟩
theorem image (φ : R →ₒ R') : Y.HasHom f → (Y.image φ).HasHom (f.comp φ.toGal) := fun ⟨_, h⟩ => ⟨_, h.image (galois R') φ.toClosure_comp φ.act_toClosure⟩
theorem of_iso : Y.HasHom f → Y ≋ Y' → Y'.HasHom f := fun ⟨_, h⟩ ⟨_, i⟩ => (h.of_isIso i.inv).imp fun _ => And.left
theorem iso : Y.HasHom f → Y'.HasHom f → Y ≋ Y' := fun ⟨_, h⟩ ⟨_, k⟩ => (h.exists_isIso k).imp fun _ => And.left
theorem iso_iff : Y.HasHom f → Y'.HasHom f' → (Y ≋ Y' ↔ ∃ g, f' = (conjHom g).comp f) := fun ⟨_, h⟩ ⟨_, k⟩ => h.iso_iff k
theorem hasGroup : Y.HasHom f → Y.HasGroup (f : AbsGal R →* G).range := fun ⟨_, h⟩ => h.hasGroup

end HasHom

theorem hasHom_one : (1 : Cover R G).HasHom 1 := let ⟨_, h⟩ := (1 : Cover R G).exists_hom; push_trivial (Y := (1 : Cover R G)) (H := G) ▸ h.push 1

theorem push_conjHom (Y : Cover R G) (g : G) : Y.push (conjHom g) ≋ Y := let ⟨_, h⟩ := Y.exists_hom; (h.push _).iso (h.conj g)

theorem exists_group (Y : Cover R G) : ∃ Γ, Y.HasGroup Γ := let ⟨_, h⟩ := Y.exists_hom; ⟨_, h.hasGroup⟩

theorem Reduces.isClosed (h : Y.Reduces Γ) : IsClosed (Γ : Set G) := h.1

theorem Reduces.of_conjLE (h : Y.Reduces Γ) (l : ConjLE Γ N) (c : IsClosed (N : Set G)) : Y.Reduces N :=
  let ⟨_, _, k⟩ := Y.exists_hom; (k.reduces_iff c).2 ((k.hasGroup.2 h).trans l)

namespace HasGroup
variable (h : Y.HasGroup Γ)
include h

theorem isClosed : IsClosed (Γ : Set G) := h.1.1

theorem reduces_iff : Y.Reduces N ↔ IsClosed (N : Set G) ∧ ConjLE Γ N := ⟨fun k => ⟨k.1, h.2 k⟩, fun k => h.1.of_conjLE k.2 k.1⟩

theorem unique (k : Y.HasGroup Γ') : ∃ g, Γ.map (conjHom g : G →ₜ* G) = Γ' := (h.2 k.1).antisymm (k.2 h.1) k.isClosed

theorem eq_of_le (k : Y.Reduces N) (l : N ≤ Γ) : N = Γ := (h.2 k).eq_of_le h.isClosed l
theorem eq_of_normal [Γ.Normal] (k : Y.HasGroup Γ') : Γ' = Γ := h.eq_of_le k.1 (k.2 h.1).le

theorem exists_hom : ∃ f, Y.HasHom f ∧ (f : AbsGal R →* G).range = Γ :=
  let ⟨f, k⟩ := Y.exists_hom; let ⟨g, e⟩ := k.hasGroup.unique h; ⟨_, k.conj g, (range_hom_comp _ f).trans e⟩

theorem of_iso (i : Y ≋ Y') : Y'.HasGroup Γ := let ⟨_, k, e⟩ := h.exists_hom; e ▸ (k.of_iso i).hasGroup

theorem push (π : G →ₜ* H) : (Y.push π).HasGroup (Γ.map π) := by
  obtain ⟨f, k, rfl⟩ := h.exists_hom; exact range_hom_comp π f ▸ (k.push π).hasGroup

theorem conj (g : G) : Y.HasGroup (Γ.map (conjHom g : G →ₜ* G)) := (h.push _).of_iso (Y.push_conjHom g)

theorem exists_image (φ : R →ₒ R') : ∃ N ≤ Γ, (Y.image φ).HasGroup N := by
  obtain ⟨f, k, rfl⟩ := h.exists_hom; refine ⟨_, ?_, (k.image φ).hasGroup⟩; exact fun _ ⟨_, e⟩ => ⟨_, e⟩

theorem exists_section_iff : (∃ s : Frame →[Sym] Label R T, Y.IsSection s) ↔ ∃ t : T, ∀ g ∈ Γ, g • t = t := by
  obtain ⟨f, ⟨u, k⟩, rfl⟩ := h.exists_hom
  exact ⟨fun ⟨_, s⟩ => (k.exists_point s).imp fun _ e => forall_mem_range.2 e.1, fun ⟨_, e⟩ => (k.exists_section (forall_mem_range.1 e)).imp fun _ => And.left⟩

end HasGroup

theorem Reduces.exists_group (h : Y.Reduces N) : ∃ Γ ≤ N, Y.HasGroup Γ :=
  let ⟨_, k⟩ := Y.exists_group; let ⟨g, l⟩ := k.2 h; ⟨_, Subgroup.map_le_iff_le_comap.2 l, k.conj g⟩

theorem hasGroup_iff_minimal : Y.HasGroup Γ ↔ Minimal Y.Reduces Γ :=
  ⟨fun h => ⟨h.1, fun _ k l => (h.eq_of_le k l).ge⟩, fun h => let ⟨_, l, k⟩ := h.1.exists_group; h.eq_of_le k.1 l ▸ k⟩

theorem Reduces.mono (h : Y.Reduces Γ) (l : Γ ≤ N) (c : IsClosed (N : Set G)) : Y.Reduces N := h.of_conjLE (.of_le l) c
theorem Reduces.of_iso (h : Y.Reduces N) (i : Y ≋ Y') : Y'.Reduces N := let ⟨_, l, k⟩ := h.exists_group; (k.of_iso i).1.mono l h.1
theorem Reduces.image (φ : R →ₒ R') : Y.Reduces N → (Y.image φ).Reduces N := fun ⟨c, _, h⟩ => ⟨c, _, h.image φ⟩
@[simp] theorem reduces_top : Y.Reduces ⊤ := let ⟨_, h⟩ := Y.exists_group; h.1.mono le_top isClosed_univ

theorem Reduces.push (h : Y.Reduces N) (π : G →ₜ* H) : (Y.push π).Reduces (N.map π) :=
  let ⟨_, l, k⟩ := h.exists_group; (k.push π).1.mono (Subgroup.map_mono l) (h.1.isCompact.image π.continuous).isClosed

theorem Isomorphic.reduces_iff (i : Y ≋ Y') : Y.Reduces N ↔ Y'.Reduces N := ⟨(·.of_iso i), (·.of_iso i.symm)⟩
theorem Isomorphic.hasGroup_iff (i : Y ≋ Y') : Y.HasGroup Γ ↔ Y'.HasGroup Γ := ⟨(·.of_iso i), (·.of_iso i.symm)⟩

theorem hasGroup_image_iff (h : ∀ N, (Y.image φ).Reduces N → Y.Reduces N) : (Y.image φ).HasGroup Γ ↔ Y.HasGroup Γ := by
  rw [hasGroup_iff_minimal, hasGroup_iff_minimal, funext fun N => propext ⟨h N, .image φ⟩]

theorem Reduces.of_surjective (h : (Y.image φ).Reduces N) (s : Surjective φ) : Y.Reduces N := by
  obtain ⟨ψ, -, e⟩ := φ.exists_inverse s; simpa [e] using h.image ψ

theorem hasGroup_image_of_surjective (s : Surjective φ) : (Y.image φ).HasGroup Γ ↔ Y.HasGroup Γ := hasGroup_image_iff fun _ h => h.of_surjective s

theorem HasGroup.exists_of_image (h : (Y.image φ).HasGroup N) : ∃ Γ ≥ N, Y.HasGroup Γ := by
  obtain ⟨Γ, k⟩ := Y.exists_group
  obtain ⟨N, l, j⟩ := k.exists_image φ
  obtain ⟨g, rfl⟩ := j.unique h
  exact ⟨_, Subgroup.map_mono l, k.conj g⟩

theorem hasGroup_bot : Y.HasGroup ⊥ ↔ Y ≋ 1 := by
  refine ⟨fun h => ?_, fun i => MonoidHom.range_one (G := AbsGal R) (N := G) ▸ (hasHom_one.of_iso i.symm).hasGroup⟩
  obtain ⟨f, k, e⟩ := h.exists_hom
  obtain rfl : f = 1 := ContinuousMonoidHom.ext fun d => e.le ⟨d, rfl⟩
  exact k.iso hasHom_one

theorem reduces_bot : Y.Reduces ⊥ ↔ Y ≋ 1 := Iff.trans ⟨fun h => ⟨h, fun _ => .of_le bot_le⟩, (·.1)⟩ hasGroup_bot

theorem HasGroup.iso_one_iff (h : Y.HasGroup Γ) : Y ≋ 1 ↔ Γ = ⊥ := hasGroup_bot.symm.trans ⟨(·.eq_of_normal h), (· ▸ h)⟩

theorem push_iso_one {π : G →ₜ* H} : Y.push π ≋ 1 ↔ Y.Reduces (π : G →* H).ker := by
  obtain ⟨Γ, h⟩ := Y.exists_group
  rw [(h.push π).iso_one_iff, Subgroup.map_eq_bot_iff]
  exact ⟨(h.1.mono · (isClosed_singleton.preimage π.continuous)), fun k => (h.2 k).le⟩

theorem quotient_iso_one [N.Normal] [IsClosed (N : Set G)] : Y.push (quotHom N) ≋ 1 ↔ Y.Reduces N :=
  push_iso_one.trans (congrArg Y.Reduces (QuotientGroup.ker_mk' N)).to_iff

theorem HasGroup.exists_normal [IsTopologicalGroup Δ] [CompactSpace Δ] (h : Y.HasGroup Γ) {ρ : OpAction Δ R'} (o : ρ.Over φ) :
    ∃ N ≤ Γ, (Y.image φ).HasGroup N ∧ (∀ g ∈ Γ, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧ (ρ.Faithful → N.relIndex Γ ∣ Nat.card Δ) := by
  obtain ⟨f, ⟨u, k⟩, rfl⟩ := h.exists_hom
  obtain ⟨τ, e⟩ := o.isGalois.exists_lift (emb R)
  have t x : τ (φ x) = emb R x := congr($e x)
  obtain ⟨A, c, m, p⟩ := (galois R).exists_subgroup τ fun x => ⟨_, t x⟩
  have : CompactSpace A := isCompact_iff_compactSpace.1 c.isCompact
  refine ⟨A.map f, A.map_le_range _, ?_, ?_, fun i => ?_⟩
  · convert (k.image (τ := .id _) (r := subHom A) p e.symm fun _ _ => rfl).hasGroup; ext; simp
  · rintro _ ⟨d, rfl⟩ _ ⟨a, n, rfl⟩
    obtain ⟨g, q⟩ := o.conjugate τ ((action R d⁻¹).comp τ) (by ext1; simp [t, (galois R).fixes])
    replace q x : action R d⁻¹ (τ x) = τ (ρ g x) := congr($q x)
    exact ⟨d * a * d⁻¹, (m _).2 fun x => by simp only [OpAction.mul_apply]; rw [q, (m a).1 n, ← q]; simp, by simp⟩
  obtain ⟨r, q⟩ := o.exists_restriction i τ (action R) (by simp [t, (galois R).fixes])
  rw [← Subgroup.index_comap]
  refine (Subgroup.index_dvd_of_le (H := r.ker) (K := (A.map f.1).comap f.1) fun d (z : r d = 1) => ⟨d, (m d).2 (by simp [q, z]), rfl⟩).trans ?_
  exact Subgroup.index_ker r.1 ▸ Subgroup.card_subgroup_dvd_card _

theorem connected_iff : Y.Connected ↔ ∀ N, Y.Reduces N → N = ⊤ := ⟨fun h _ k => (h.2 k).eq_top, fun h => ⟨reduces_top, fun k => .of_le (h _ k).ge⟩⟩
theorem HasGroup.connected_iff (h : Y.HasGroup Γ) : Y.Connected ↔ Γ = ⊤ := ⟨fun k => (k.2 h.1).eq_top, fun e => show Y.HasGroup ⊤ from e ▸ h⟩
theorem HasHom.connected_iff (h : Y.HasHom f) : Y.Connected ↔ Surjective f := h.hasGroup.connected_iff.trans MonoidHom.range_eq_top
theorem Isomorphic.connected_iff (i : Y ≋ Y') : Y.Connected ↔ Y'.Connected := i.hasGroup_iff

namespace Connected

theorem hasGroup (h : Y.Connected) : Y.HasGroup ⊤ := h
theorem of_iso (h : Y.Connected) (i : Y ≋ Y') : Y'.Connected := i.connected_iff.1 h
theorem of_image (h : (Y.image φ).Connected) : Y.Connected := connected_iff.2 fun _ k => (h.2 (k.image φ)).eq_top
theorem image (h : Y.Connected) (s : Surjective φ) : (Y.image φ).Connected := (hasGroup_image_of_surjective s).2 h
theorem push (h : Y.Connected) {π : G →ₜ* H} (s : Surjective π) : (Y.push π).Connected := (h.hasGroup.push π).connected_iff.2 (Subgroup.map_top_of_surjective _ s)
theorem subsingleton (h : Y.Connected) (i : Y ≋ 1) : Subsingleton G := Subgroup.subsingleton_iff.1 (subsingleton_of_bot_eq_top (h.hasGroup.iso_one_iff.1 i).symm)

theorem exists_central (h : Y.Connected) {m n} (i : Y.IsIso Y' m) (j : Y.IsIso Y' n) :
    ∃ z ∈ Subgroup.center G, ∀ a b, a ⫫ b → n a b = (m a b).map (· * z) := by
  obtain ⟨f, u', k⟩ := Y'.exists_hom
  obtain ⟨u, i, p⟩ := k.of_isIso i
  obtain ⟨v, j, q⟩ := k.of_isIso j
  obtain ⟨z, rfl, e⟩ := i.exists_translate j
  have c : ∀ g, g * z = z * g := ((HasHom.connected_iff ⟨u, i⟩).1 h).forall.2 fun d => by simpa [mul_assoc] using congr(z * $e d).symm
  refine ⟨z, Subgroup.mem_center_iff.2 c, fun a b ab => (Label.image_inj (emb R)).1 ?_⟩
  obtain ⟨P, x, y⟩ := (Apart.labels (by apart : u a ⫫ u' b)).exists_pair
  rw [Label.image_map, ← Link.image_apply, ← Link.image_apply, p, q]; simp [ab, ← x, ← y, mul_assoc, c _⁻¹]

theorem isIso_unique (h : Y.Connected) (z : Subgroup.center G = ⊥) {m n} (i : Y.IsIso Y' m) (j : Y.IsIso Y' n) : m = n :=
  Link.ext (by simpa [z] using h.exists_central j i)

end Connected
end Cover
end GaussianFoundations.Laurent
