import Gln.GaussianModel.QuaternionForms.Cone.GaloisExtensionPlaces
import Gln.GaussianModel.QuaternionForms.Disc.Comparison.Theorems
import Gln.GaussianModel.QuaternionForms.Specialisation.Points.Subfield

noncomputable section
namespace QuaternionForms.Translations
open GaussianFoundations.Laurent Set Function Filter Topology Cone
open GaussianFoundations (Flow)
variable {K L E : Type} [CField K] [CField L] [VField E] {α : Translations K Flow.line} {Z : Flow}

namespace Place.Germ
variable {β : Translations L Z} {o : β.Place} (A : o.Germ)

theorem isValuation_comp : IsValuation fun a => v (A.ι a) := by
  refine ValuedSub.isValuation A.ι (fun _ m => A.finite.2 (o.z.finite.const_mem m)) fun ε p => ?_
  obtain ⟨x, w⟩ := exists_within (E := A.F) (s := ε / 3) (s' := ε / 2) (by linarith)
  obtain ⟨a, l⟩ := A.dense x ε
  exact ⟨a, ε / 3, ε / 2, by linarith, by linarith, by
    simpa using w.add (b := -(x - A.ι a)) (by rw [v_neg]; exact l.trans_lt' (mod_cast half_lt_self p))⟩

theorem exists_scales [VComplete E] (x : L →ₒ E) (h : ∀ a, 0 ≤ v (x a) ↔ a ∈ o.z.finite) : ∃ t y, Scales t y ∧ ∀ a, y (A.ι a) = x a := by
  let F := A.isValuation_comp.Field
  let x' : F →ₒ E := x
  replace h (a : F) : 0 ≤ v (x' a) ↔ 0 ≤ v a := (h a).trans A.finite.symm
  let y := SubAux.toInt (x'.toNHom.comp (𝒪.incl F)) fun a => (h _).2 a.v_nonneg
  obtain ⟨ξ, w⟩ := exists_within (E := F) one_lt_two
  let η : 𝒪 F := .mk ξ (w.le.trans' (by simp))
  have top : y.depth ≠ ⊤ := fun e => (w.unit.map x').ne_zero congr(($(y.depth_eq_top_iff.1 e η (w.rks_eq_zero one_pos)) : E))
  have zero : y.depth ≠ 0 := fun e => by
    have k := (rks_eq_one_iff.1 (len_eq_zero_iff.1 ((NHom.len_depth (x := y) (a := η) (.inr w.unit)).trans (by simp [e])))).2
    have := (rks_eq_one_iff (s := 0)).2 ⟨w.unit, by simpa [show (y η : E) = x' ξ from rfl, ← SubAux.map_inverse, h] using k⟩
    simp [w.rks_eq_zero one_pos] at this
  obtain ⟨φ, e, s⟩ := y.exists_opHom top
  have eq : Special.ofHom φ = .ofHom x' := Special.ext_entire fun a m => by rw [Special.ofHom_apply, Special.ofHom_apply]; exact e (Entire.toInt F (.mk a m))
  obtain rfl : φ = x' := OpHom.ext fun a => by simpa using congrArg (· a) eq
  have p := ENNReal.toReal_pos zero top
  exact ⟨_, ValuedFieldHom.Dense.exists_scales (E := F) (φ := ⟨A.ι, fun _ => rfl⟩) A.dense ⟨p, fun a => (s _ p (by simp [top]) a).1⟩⟩

end Place.Germ

variable (X : α.Extension Z) {o : X.β.Place} {o₀ : α.Place}

theorem Extension.Above.exists_covers {X : α.Extension Z} {o} (h : X.Above o o₀) (A : o₀.Germ) (B : o.Germ) :
    ∃ (M : Type) (_ : VField M) (T : Scaling M o.D) (φ : A.F →ᵥ M) (π : ScaledHom o.D o₀.D) (e : X.L →ₒ M) (j : M →ₒ B.F) (t : ℝ), T.Covers A.S φ π ∧
      Scales t j ∧ (∀ a, j (e a) = B.ι a) ∧ (∀ a, e (X.i a) = φ (A.ι a)) ∧ ∀ σ a, B.S σ (j a) = j (T σ a) := by
  obtain ⟨t, y, sy, ey⟩ := A.exists_scales (B.ι.comp X.i) fun a => B.finite.trans (by simpa using SetLike.ext_iff.1 h a)
  have := X.out.compactSpace
  have faith : (X.β.action (MonoidHom.ker (lineHom Z))).Faithful := fun g e => Subtype.ext (inv_eq_one.1 (X.β.faithful _ e))
  obtain ⟨M, _, e, i, j, H, ρ, je, ji, cl, ov, eq, -⟩ := X.out.galois.exists_compositum faith B.ι y fun a => ⟨_, ey a⟩
  replace je (a) : j (e a) = B.ι a := congr($je a)
  replace ji (a) : j (i a) = y a := congr($ji a)
  have : CompactSpace H := isCompact_iff_compactSpace.1 cl.isCompact
  let _ := ov.vField
  have sj : Scales t j := ⟨sy.pos, by
    simpa using ov.mul_v_eq j (.id M) sy.pos one_pos (by simpa [ji] using sy.v_map) fun x => (ov.vHom.v_map x).trans (by simp)⟩
  have ei (a) : e (X.i a) = i (A.ι a) := j.injective (by rw [je, ji, ey]; rfl)
  have const {P : M → Prop} (p : ∀ a, P (i a)) : ∀ c ∈ consts M, P c := fun _ ⟨a, _, e⟩ => e ▸ p a
  have gen (S : ConstSubfield M) (p : ∀ a, i a ∈ S) (q : ∀ a, e a ∈ S) (a) : a ∈ S := ov.mem_of_fixing S.isOpSubfield p fun d k => by
    rw [show d = 1 from Subtype.ext (faith _ fun a => e.injective ((eq d a).symm.trans (k _ (q a)))), ρ.one_apply]
  let π : ScaledHom o.D o₀.D := ⟨⟨.mk' (fun σ => ⟨_, h.map.le ⟨σ, σ.2, rfl⟩⟩) fun σ τ => Subtype.ext (Z.pos_mul σ τ), (continuous_pos (D := o.D)).subtype_mk _⟩, fun _ => rfl⟩
  have comm (σ a) : B.S σ (y a) = y (A.S (π σ) a) := congr($(ValuedFieldHom.Dense.ext (E := A.isValuation_comp.Field) (φ := ⟨A.ι, fun _ => rfl⟩) A.dense
    (Scales.comp ⟨expPosition_pos σ, B.S.v_apply σ⟩ sy) (sy.comp ⟨expPosition_pos _, A.S.v_apply (π σ)⟩) fun a : K => show B.S σ (y (A.ι a)) = y (A.S _ (A.ι a)) by
      rw [A.equivariant, ey, ey]; exact (B.equivariant ..).trans (congrArg _ (X.out.apply_map ..))) a)
  obtain ⟨S, s⟩ := B.S.exists_rescale (Rescale.scales B.F (inv_pos.2 sy.pos)) Rescale.surjective_of (by simp)
  suffices ∃ T : Scaling M o.D, T.Covers A.S ov.vHom π ∧ ∀ σ a, S σ (sj.toRescale a) = sj.toRescale (T σ a) from
    let ⟨T, c, k⟩ := this; ⟨M, _, T, _, π, e, j, t, c, sj, je, ei, fun σ a => (Rescale.of t⁻¹).injective ((s σ (j a)).symm.trans (k σ a))⟩
  refine Scaling.exists_covers_of_dense (φ := ov.vHom) S ov (fun _ => .rfl) (Rescale.surjective_of.forall.2 fun x r => ?_)
    (fun t => let ⟨σ, m, e⟩ := h.map.ge t.2; ⟨⟨σ, m⟩, Subtype.ext e⟩) (fun σ a => (s ..).trans (congrArg _ ?_)) (fun σ a => ?_) (fun g => ?_) fun V n => ?_
  · obtain ⟨a, l⟩ := B.dense x (r / t⁻¹)
    exact ⟨e a, by rwa [Scales.toRescale_apply, ← map_sub, (Rescale.scales B.F (inv_pos.2 sy.pos)).le_v_iff, je]⟩
  · change B.S σ (j (i a)) = j (i _); rw [ji, ji, comm]
  · let R := ConstSubfield.ofRange j fun c m => let ⟨a, _, k⟩ := B.mem_consts.1 m; ⟨e a, (je a).trans k⟩
    have p (a) : B.S σ (j (i a)) ∈ R := ⟨i (A.S (π σ) a), show j _ = _ by rw [ji, ji, comm]⟩
    exact (gen (R.preimage ((B.S σ).comp j) (const p)) p (fun a => ⟨e (X.β σ a), by simp [je, B.equivariant]⟩) a).imp
      fun _ k => (congrArg (Rescale.of t⁻¹) k).trans (s σ (j a)).symm
  · have m : g.1.1⁻¹ ∈ o.D := fun a => (Place.smul_apply ..).symm.trans congr($(Place.ext_finite (o := g.1.1⁻¹ • o) (o' := o) (CSubring.ext fun a => by
      rw [Place.mem_smul, ← B.finite, ← B.finite, ← je, ← je, sj.v_nonneg_iff, sj.v_nonneg_iff, ← ov.v_apply (φ := ov.vHom) g (e a), eq]; rfl)).z a)
    have p (a) : B.S ⟨_, m⟩ (j (i a)) = j (ρ g (i a)) := by rw [ov.fixes, ji, comm, show π ⟨_, m⟩ = 1 from Subtype.ext g.1⁻¹.2, A.S.one_apply]
    exact ⟨⟨_, m⟩, fun a => (s _ (j a)).trans <| congrArg (Rescale.of t⁻¹)
      (gen (.equalizer ((B.S ⟨_, m⟩).comp j) (j.comp (ρ g)) (const p)) p (by simp [eq, je, B.equivariant]) a)⟩
  obtain ⟨ε, p, sub⟩ := Metric.mem_nhds_iff.1 n
  exact Metric.eventually_nhds_iff.2 ⟨ε, p, fun g l σ => sub (show dist (σ.1 * g * σ.1⁻¹) 1 < ε by
    rwa [← dist_mul_right _ _ σ.1, ← dist_mul_left σ.1⁻¹, inv_mul_cancel_right, inv_mul_cancel_left, one_mul, inv_mul_cancel])⟩

end QuaternionForms.Translations
