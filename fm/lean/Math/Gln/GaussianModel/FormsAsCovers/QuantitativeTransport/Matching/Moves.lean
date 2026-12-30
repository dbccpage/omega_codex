import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.SubsystemProducts

noncomputable section
namespace FormsAsCovers.Rate.Match
open GaussianFoundations GaussianFoundations.Laurent Grand.Variety Set
open scoped Pointwise

variable {k F : Type} [OpField k] [OpField F] [Consts k F] {N N' Z : Set F} {a b : F}

def far (Z : Set F) : Submonoid F where
  carrier := {a | ∀ z ∈ Z, a ⫫ z}
  one_mem' _ _ := .of_fixed smul_one
  mul_mem' h l z m := (h z m).of₂ (l z m) fun g p q => by rw [smul_mul', p, q]

theorem far_anti (h : N ⊆ Z) : far Z ≤ far N := fun _ m z n => m z (h n)

theorem far_symm (h : N ⊆ far Z) : Z ⊆ far N := fun _ m _ n => (h n _ m).symm

theorem apart_of_far (h : N ⊆ far Z) (f : N.Finite) (g : Z.Finite) : (Subtype.val : N → F) ⫫ (Subtype.val : Z → F) :=
  have := f.to_subtype; have := g.to_subtype
  pi_apart.2 fun a => (pi_apart.2 fun z : Z => (h a.2 z z.2).symm).symm

theorem exists_sites (h : N ⊆ far Z) (f : N.Finite) (g : Z.Finite) : ∃ T : Set Site, T.Countable ∧ (∀ z ∈ Z, Lies T z) ∧ ∀ a ∈ N, Lies Tᶜ a :=
  let ⟨T, c, p, q⟩ := (apart_of_far h f g).exists_countable
  ⟨T, c, fun z m => q.apply ⟨z, m⟩, fun a m => p.apply ⟨a, m⟩⟩

namespace Sections
variable (S : Sections k F) (δ : ℝ)

structure Moved (n : ℕ) (U : Set (F × F)) (θ : F) : Prop where
  finite : U.Finite
  one : 1 ∈ Prod.fst '' U
  unit : IsUnit θ
  mem : ∀ t ∈ U, t.2 ∈ S.sec n
  near : ∃ y : F, ‖y‖ ≤ δ ∧ ∀ t ∈ U, y ∣ θ * t.1 - t.2

def Movable (N : Set F) : Prop := ∃ U θ, S.Moved δ 1 U θ ∧ Prod.fst '' U = N

variable {S δ} {δ' : ℝ} {n n' : ℕ} {U U' : Set (F × F)} {θ θ' : F}

theorem IsMove.moved {b} (h : S.IsMove δ N b) (f : N.Finite) (one : 1 ∈ N) : ∃ θ, S.Moved δ 1 ((fun f => (ev f, b f)) '' N) θ :=
  let ⟨θ, y, u, l, h⟩ := h
  ⟨θ, f.image _, ⟨_, ⟨1, one, rfl⟩, map_one ev⟩, u, forall_mem_image.2 (h · · |>.1), y, l, forall_mem_image.2 (h · · |>.2)⟩

theorem Moved.copy (h : S.Moved δ n U θ) (g : Laurent.Sym) : S.Moved δ n ((g • ·) '' U) (g • θ) := by
  obtain ⟨⟨y, l, d⟩, t, m, e⟩ := And.intro h.near h.one
  exact ⟨h.finite.image _, ⟨_, ⟨t, m, rfl⟩, by simp [e]⟩, h.unit.map (MulSemiringAction.toRingHom _ _ g), forall_mem_image.2 fun t m => S.copy g (h.mem t m),
    g • y, by simpa, forall_mem_image.2 fun t m => by simpa [smul_sub] using map_dvd (MulSemiringAction.toRingHom _ _ g) (d t m)⟩

theorem Movable.copy (g : Laurent.Sym) : S.Movable δ N → S.Movable δ ((g • ·) '' N)
  | ⟨_, _, h, e⟩ => ⟨_, _, h.copy g, by simp only [← e, image_image]; rfl⟩

theorem Movable.mono (l : N' ⊆ N) (one : 1 ∈ N') : S.Movable δ N → S.Movable δ N' := by
  rintro ⟨U, θ, h, rfl⟩
  have e : Prod.fst '' (U ∩ Prod.fst ⁻¹' N') = N' := by rwa [image_inter_preimage, inter_eq_right]
  exact ⟨_, θ, ⟨h.finite.inter_of_left _, e.ge one, h.unit, fun t m => h.mem t m.1, h.near.imp fun _ p => ⟨p.1, fun t m => p.2 t m.1⟩⟩, e⟩

theorem Movable.finite : S.Movable δ N → N.Finite | ⟨_, _, h, e⟩ => e ▸ h.finite.image _

theorem IsMove.movable {b} (h : S.IsMove δ N b) (f : N.Finite) (one : 1 ∈ N) : S.Movable δ N := by
  obtain ⟨⟨θ, h⟩, g, e⟩ := And.intro (h.moved f one) (exists_move_on TestsBoundedBy.even f.countable)
  convert Movable.copy g⁻¹ ⟨_, _, h, rfl⟩
  simp only [image_image]
  exact (EqOn.image_eq_self fun s m => inv_smul_eq_iff.2 (e s m)).symm

theorem Movable.exists_far (h : S.Movable δ N) (f : Z.Finite) (l : N ⊆ far Z) : ∃ U θ, S.Moved δ 1 U θ ∧ Prod.fst '' U = N ∧ U ⊆ (far Z).prod (far Z) := by
  obtain ⟨U, θ, h, rfl⟩ := h
  have := h.finite.to_subtype
  obtain ⟨g, fix, new⟩ := (apart_of_far l (h.finite.image _) f).exists_copy fun t : U => t.1.2
  replace fix t (m : t ∈ U) : g • t.1 = t.1 := congrFun fix ⟨_, t, m, rfl⟩
  exact ⟨_, _, h.copy g, (image_image ..).trans (image_congr fix), image_subset_iff.2 fun t m =>
    ⟨l ⟨t, m, (fix t m).symm⟩, fun z n => ((new.apply ⟨t, m⟩).symm.apply ⟨z, n⟩).symm⟩⟩

theorem fst_mul {K : Type} [Monoid K] {U U' : Set (F × K)} : Prod.fst '' (U * U') = Prod.fst '' U * Prod.fst '' U' := image_mul (MonoidHom.fst F K)

theorem Moved.mul (h : S.Moved δ n U θ) (l : S.Moved δ' n' U' θ') (sub : Prod.fst '' U ⊆ Z) (off : U' ⊆ (far Z).prod (far Z)) :
    S.Moved (δ + δ') (n + n') (U * U') (θ * θ') := by
  obtain ⟨⟨y, p, d⟩, y', q, d'⟩ := And.intro h.near l.near
  obtain ⟨z, a, b, le⟩ := exists_gcd y (θ * y')
  refine ⟨h.finite.mul l.finite, by simpa only [fst_mul, mul_one] using mul_mem_mul h.one l.one, h.unit.mul l.unit,
    forall_mem_image2.2 fun t m t' m' => S.mul (h.mem t m) (l.mem t' m'), z, le.trans (add_le_add p ((rank_mul_le_right ..).trans q)),
    forall_mem_image2.2 fun t m t' m' => ?_⟩
  convert dvd_add (((Dvd.intro _ a).trans (d t m)).mul_right t'.2) (((Dvd.intro _ b).trans (mul_dvd_mul_left θ (d' t' m'))).mul_right t.1) using 1
  simp only [Prod.fst_mul, Prod.snd_mul, sub_mul, mul_sub, mul_assoc, ((off m').1 _ (sub ⟨t, m, rfl⟩)).commute.eq, ((off m').2 _ (sub ⟨t, m, rfl⟩)).commute.eq]
  abel

theorem Moved.union (h : S.Moved δ n U θ) (l : S.Moved δ' n U' θ) : S.Moved (δ + δ') n (U ∪ U') θ := by
  obtain ⟨⟨y, p, d⟩, y', q, d'⟩ := And.intro h.near l.near
  obtain ⟨z, a, b, le⟩ := exists_gcd y y'
  exact ⟨h.finite.union l.finite, image_mono subset_union_left h.one, h.unit, fun t => Or.rec (h.mem t) (l.mem t), z, by linarith,
    fun t => Or.rec (fun m => (Dvd.intro _ a).trans (d t m)) fun m => (Dvd.intro _ b).trans (d' t m)⟩

theorem Moved.exists_one (h : S.Moved δ n U θ) : ∃ c, (1, c) ∈ U ∧ 1 - δ ≤ ‖c‖ ∧ S.Moved δ n {(1, c)} θ := by
  obtain ⟨⟨y, p, d⟩, ⟨_, c⟩, m, rfl⟩ := And.intro h.near h.one
  refine ⟨c, m, ?_, toFinite _, by simp, h.unit, by simpa using h.mem _ m, y, p, by simpa using d _ m⟩
  obtain ⟨⟨z, e⟩, τ, i⟩ := And.intro (d _ m) h.unit.exists_right_inv
  have := (congrArg norm i).ge.trans ((rank_mul_le_left ..).trans (norm_le_norm_add_norm_sub' θ c))
  simp only [mul_one] at e
  rw [e, OpField.norm_one] at this; linarith [rank_mul_le_left y z]

end Sections
end FormsAsCovers.Rate.Match
