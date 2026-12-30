import Gln.GaussianModel.Foundations.Laurent.Transport.Defs
import Gln.GaussianModel.Foundations.Laurent.Transport.IsomorphismLifting

noncomputable section
namespace GaussianFoundations.Laurent
open Label Ser
open Link (Comp)
variable {F F' K K' K'' : Type} [OpField F] [OpField F'] [OpField K] [OpField K'] [OpField K''] {T : Type*} [MeasurableSpace T]
  {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H]
  {a b : Frame} {φ ψ χ : K →ₒ Ser K'} {ρ : K →ₒ K'}
set_option linter.unusedSectionVars false

namespace Ser.Deforms
variable (d : Deforms φ ρ)
include d

theorem poles_label (u : Label K T) : (u.image φ).Poles 0 := fun _ => by simp [d.val]
theorem poles_link (m : Link K G) : (m.image φ).Poles 0 := fun _ _ => d.poles_label _
theorem poles (Y : Cover K G) : (Y.image φ).Poles 0 := d.poles_link _
theorem value_label (u : Label K T) : (u.image φ).value atZero = u.image ρ := (d.poles_label u).bounded.value_eq (by simp [d.coeff])
theorem value_link (m : Link K G) : (m.image φ).value atZero = m.image ρ := Link.ext (by simp [d.value_label])
theorem value (Y : Cover K G) : (Y.image φ).value atZero = Y.image ρ := (d.poles Y).bounded.value_eq (by simp [d.coeff])

end Ser.Deforms

namespace Cover

section
variable {Y Y' : Cover K G} {Z : Cover K H} {m : Link K G} {M : Link (Ser K') G}

theorem between_image (Y : Cover K'' G) (ι : K'' →ₒ K) : (Y.image ι).between φ ψ = Y.between (φ.comp ι) (ψ.comp ι) := by simp [between]

variable (d : Deforms φ ρ) (e : Deforms ψ ρ)
include d e

variable (Y) in
theorem exists_between : ∃ M, (Y.image φ).IsIso (Y.image ψ) M ∧ M.value atZero = Y.toLink.image ρ ∧ M.EntryIdempotentsMem (liftSet (Y.image φ) (Y.image ψ) (Y.toLink.image ρ)) :=
  exists_lift (d.poles Y) (e.poles Y) (by rw [d.value, e.value]; exact isIso _)

theorem between_spec : (Y.image φ).IsIso (Y.image ψ) (Y.between φ ψ) ∧ (Y.between φ ψ).value atZero = Y.toLink.image ρ := by
  simp only [between, toLink_image, e.value_link]
  exact Classical.epsilon_spec ((exists_between Y d e).imp fun _ h => And.intro h.1 h.2.1)

variable (Y) in
theorem isIso_between : (Y.image φ).IsIso (Y.image ψ) (Y.between φ ψ) := (between_spec d e).1

variable (Y) in
theorem poles_between : (Y.between φ ψ).Poles 0 := (Y.isIso_between d e).poles_zero (d.poles Y) (e.poles Y)

theorem value_between : (Y.between φ ψ).value atZero = Y.toLink.image ρ := (between_spec d e).2

theorem coeff_between (a b B) : coeff 0 (Y.between φ ψ a b B) = ρ (Y a b B) := by
  rw [← atZero_apply, ← (Y.poles_between d e).bounded.apply, ← Link.value_apply, value_between d e]; rfl

theorem IsIso.eq_between (i : (Y.image φ).IsIso (Y.image ψ) M) (v : M.value atZero = Y.toLink.image ρ) : M = Y.between φ ψ :=
  i.eq_of_atZero (Y.isIso_between d e) (d.poles Y) (e.poles Y) (v.trans (value_between d e).symm)

theorem IsIso.eq_between_of_coeff (i : (Y.image φ).IsIso (Y.image ψ) M) (v : ∀ a b B, coeff 0 (M a b B) = ρ (Y a b B)) : M = Y.between φ ψ :=
  i.eq_between d e ((i.poles_zero (d.poles Y) (e.poles Y)).bounded.value_eq v)

omit e in
theorem between_self : Y.between φ φ = Y.toLink.image φ := ((isIso _).eq_between d d (d.value_link _)).symm

theorem inv_between : (Y.between φ ψ)⁻¹ = Y.between ψ φ :=
  (Y.isIso_between d e).inv.eq_between e d (by rw [(Y.poles_between d e).bounded.value_inv, value_between d e, ← Link.image_inv, toLink_inv])

theorem comp_between (f : Deforms χ ρ) : Comp (Y.between φ ψ) (Y.between ψ χ) (Y.between φ χ) := by
  have i := Y.isIso_between d e; have j := Y.isIso_between e f
  have := (i.comp j).value (Y.poles_between d e).bounded (Y.poles_between e f).bounded
  rw [value_between d e, value_between e f] at this
  exact (i.mul j).eq_between d f (this.unique (Y.comp.image ρ)) ▸ i.comp j

theorem between_push (π : G →ₜ* H) : (Y.push π).between φ ψ = (Y.between φ ψ).push π := .symm <|
  IsIso.eq_between d e (by simpa using (Y.isIso_between d e).push π) (by simp [(Y.poles_between d e).bounded.value_push, value_between d e])

theorem between_prod : (Y.prod Z).between φ ψ = (Y.between φ ψ).prod (Z.between φ ψ) := .symm <|
  IsIso.eq_between d e (by simpa using (Y.isIso_between d e).prod (Z.isIso_between d e))
    (by simp [(Y.poles_between d e).bounded.value_prod (Z.poles_between d e).bounded, value_between d e])

theorem map_between (ι : K' →ₒ K'') : (Y.between φ ψ).image (Ser.map ι) = Y.between ((Ser.map ι).comp φ) ((Ser.map ι).comp ψ) :=
  IsIso.eq_between_of_coeff (d.map ι) (e.map ι) (by simpa using (Y.isIso_between d e).image (Ser.map ι))
    (by simp [(Y.poles_between d e).meromorphic.series, coeff_between d e])

theorem subst_between (s) : (Y.between φ ψ).image (subst s) = Y.between ((subst s).comp φ) ((subst s).comp ψ) := by
  by_cases p : 0 < ord s; swap; · simp [subst_of_not_ord_pos p]
  exact IsIso.eq_between_of_coeff (d.subst s) (e.subst s) (by simpa using (Y.isIso_between d e).image (subst s))
    (by simp [coeff_zero_subst p, Link.poles_zero_iff.1 (Y.poles_between d e), coeff_between d e])

theorem IsIso.between_mul (h : Y.IsIso Y' m) : Y.between φ ψ * m.image ψ = m.image φ * Y'.between φ ψ := by
  have i := Y.isIso_between d e; have j := Y'.isIso_between d e
  have x := (i.comp (h.image ψ)).value (Y.poles_between d e).bounded (e.poles_link m).bounded
  have y := ((h.image φ).comp j).value (d.poles_link m).bounded (Y'.poles_between d e).bounded
  simp only [value_between d e, d.value_link, e.value_link] at x y
  exact (i.mul (h.image ψ)).eq_of_atZero ((h.image φ).mul j) (d.poles Y) (e.poles Y') ((x.unique (h.left.image ρ)).trans ((h.right.image ρ).unique y))

theorem IsIso.between_eq (h : Y.IsIso Y' m) : Y.between φ ψ = m.image φ * Y'.between φ ψ * (m.image ψ)⁻¹ := by
  rw [← h.between_mul d e, ((Y.isIso_between d e).comp (h.image ψ)).div_right.eq]

theorem IsSection.between [StandardBorelSpace T] [MulAction G T] [MeasurableSMul₂ G T] {s : Frame →[Sym] Label K T} (h : Y.IsSection s) (ab : a ⫫ b) :
    (Y.between φ ψ a b).IsAct ((s b).image ψ) ((s a).image φ) := by
  have r (φ : K →ₒ Ser K') a B : (Y.image φ).Respects a ((s a).image φ B) := fun c ca _ A =>
    (commute_image φ).2 (show (s a).Commute (Y a c) by rw [← Y.inv_apply, commute_inv]; exact (h ca).commute.symm) B A
  have i := Y.isIso_between d e
  have x : (Y.between φ ψ a b).Commute ((s b).image ψ) := .symm fun B => i.commute_of_respects ab (respects_of_apart (by apart)) (r ψ b B)
  have y : (Y.between φ ψ a b).Commute ((s a).image φ) := .symm fun B => i.commute_of_respects ab (r φ a B) (respects_of_apart (by apart))
  have p := (Y.poles_between d e a b).bounded; have q := (e.poles_label (s b)).bounded
  refine ⟨x, (p.pair q).map.eq_of_value (d.poles_label _).bounded contracts_atZero (y.pair_left (Apart.labels (by apart))).map_left
    ((IsAct.value ⟨x, rfl⟩ p q).eq.symm.trans ?_)⟩
  rw [← Link.value_apply, value_between d e, d.value_label, e.value_label, ← (h ab).eq]; simp [act]

theorem Solves.between {u} (h : Y.Solves u) : Y.between φ ψ = .ratio (imageOn u φ) (imageOn u ψ) := Link.ext fun a b ab => by
  obtain ⟨x, y⟩ := IsSection.between d e (Y := Y) (s := u) (fun _ _ e => ⟨(h.isMul e).1, (h.isMul e).2⟩) ab
  simpa [ab] using (IsMul.div_right ⟨x, y⟩).eq.symm

end

variable (Y : Cover (Ser F) G) (Z : Cover (Ser F) H)

theorem isIso_transport : (Y.image taylor).IsIso (Y.image C) Y.transport := Y.isIso_between deforms_taylor deforms_C
theorem poles_transport : Y.transport.Poles 0 := Y.poles_between deforms_taylor deforms_C
@[simp] theorem transport_mem_val (a b B) : Y.transport a b B ∈ Val 0 := Link.poles_zero_iff.1 Y.poles_transport a b B
@[simp] theorem value_transport : Y.transport.value atZero = Y.toLink := (value_between deforms_taylor deforms_C).trans (by simp)
@[simp] theorem coeff_transport (a b B) : coeff 0 (Y.transport a b B) = Y a b B := coeff_between deforms_taylor deforms_C a b B
@[simp] theorem transport_push (π : G →ₜ* H) : (Y.push π).transport = Y.transport.push π := between_push deforms_taylor deforms_C π
@[simp] theorem transport_prod : (Y.prod Z).transport = Y.transport.prod Z.transport := between_prod deforms_taylor deforms_C

@[simp] theorem transport_C (X : Cover F G) : (X.image C).transport = (X.toLink.image C).image C := by
  rw [transport, between_image, show taylor.comp C = C.comp (C (F := F)) by ext; simp, between_self (deforms_C.comp C), Link.image_image]

@[simp] theorem transport_one : (1 : Cover (Ser F) G).transport = 1 := by simpa using transport_C (1 : Cover F G)

theorem map_transport (ι : Ser F →ₒ K) : Y.transport.image (Ser.map ι) = Y.between ((Ser.map ι).comp taylor) (C.comp ι) := by
  simp [transport, map_between deforms_taylor deforms_C]

theorem subst_transport (u) : Y.transport.image (subst u) = Y.between ((subst u).comp taylor) C := by simp [transport, subst_between deforms_taylor deforms_C]

theorem between_shift : Y.between shift C = Y.transport.image (dilate (t F)⁻¹) := (Y.subst_transport _).symm

@[simp] theorem transport_map (φ : F →ₒ F') : (Y.image (Ser.map φ)).transport = Y.transport.image (Ser.map (Ser.map φ)) := by
  rw [map_transport, transport, between_image, taylor_comp_map]

theorem transport_subst {s : Scalar (Ser F)} {u} (p : 0 < ord s) (q : 0 < ord u) (e : taylor.scalar s = C.scalar s * (1 + u)) :
    (Y.image (subst s)).transport = (Y.transport.image (Ser.map (subst s))).image (subst u) := by
  rw [map_transport, subst_between (deforms_taylor.map _) (deforms_C.comp (subst s)), transport, between_image, taylor_comp_subst p q e,
    ← OpHom.comp_assoc (subst s) C, subst_comp_C]

variable {Y} in
theorem IsIso.transport_eq {Y' m} (h : Y.IsIso Y' m) : Y.transport = m.image taylor * Y'.transport * (m.image C)⁻¹ := h.between_eq deforms_taylor deforms_C

def _root_.GaussianFoundations.Laurent.Ser.corner : Fin 4 → Ser F →ₒ Ser (Ser (Ser F)) := ![C.comp C, C.comp taylor, (Ser.map C).comp taylor, (Ser.map taylor).comp taylor]

theorem isIso₁₀ : (Y.image (corner 1)).IsIso (Y.image (corner 0)) (Y.transport.image C) := by simpa [corner] using Y.isIso_transport.image C

theorem isIso₂₀ : (Y.image (corner 2)).IsIso (Y.image (corner 0)) (Y.transport.image (Ser.map C)) := by
  simpa [corner] using Y.isIso_transport.image (Ser.map C)

theorem isIso₃₁ : (Y.image (corner 3)).IsIso (Y.image (corner 1)) (Y.transport.image (Ser.map taylor)) := by
  simpa [corner] using Y.isIso_transport.image (Ser.map taylor)

theorem _root_.GaussianFoundations.Laurent.Ser.under_comp_C : (under taylor).comp C = (Ser.map C).comp (taylor (F := F)) := OpHom.ext fun _ => deforms_taylor.under_C

theorem isIso₃₂ : (Y.image (corner 3)).IsIso (Y.image (corner 2)) (Y.transport.image (under taylor)) := by
  simpa [corner, under_comp_taylor, under_comp_C] using Y.isIso_transport.image (under taylor)

theorem comp₃₁₀ : Comp (Y.transport.image (Ser.map taylor)) (Y.transport.image C) (Y.transport.image groupLaw) := by
  have := Y.isIso_transport.between_mul deforms_groupLaw deforms_C
  have e : groupLaw.comp C = C.comp (C (F := Ser F)) := by ext; simp
  rw [between_image, between_image, groupLaw_comp_taylor, ← map_transport, ← e, between_self (deforms_groupLaw.comp C), ← Link.image_image] at this
  exact this.trans (Y.isIso_transport.right.image groupLaw).eq ▸ Y.isIso₃₁.comp Y.isIso₁₀

theorem comp₃₂₀ : Comp (Y.transport.image (under taylor)) (Y.transport.image (Ser.map C)) (Y.transport.image groupLaw) := by
  have := Y.isIso_transport.between_mul (φ := under taylor) (by simpa using (deforms_taylor (F := F)).under) deforms_C
  rw [between_image, between_image, under_comp_taylor, under_comp_C, ← map_transport, ← map_transport, Y.comp₃₁₀.eq] at this
  exact this ▸ Y.isIso₃₂.comp Y.isIso₂₀

end Cover
end GaussianFoundations.Laurent
