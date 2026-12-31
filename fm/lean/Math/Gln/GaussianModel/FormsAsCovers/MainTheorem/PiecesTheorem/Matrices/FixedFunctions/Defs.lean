import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FreeSheaf

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model
open scoped ENNReal

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {u v : ℝ × ℝ} {ε δ r s n : ℝ} {x y z x' y' : Up F} {a : AmbientSpace K F}

theorem add_le_ofReal {a b : ℝ≥0∞} (h : a ≤ .ofReal r) (k : b ≤ .ofReal s) (p : 0 ≤ r := by positivity) (q : 0 ≤ s := by positivity) : a + b ≤ .ofReal (r + s) :=
  (add_le_add h k).trans (ENNReal.ofReal_add p q).ge

theorem Pads.norm_le (S : Pads K F) (y : Up F) (v) : .ofReal (‖y‖ * area v) ≤ Rk (S.O v) (times K y).ker := by
  obtain ⟨r, e⟩ := OpField.regular y
  have l := (congrArg norm e).ge.trans ((mul_assoc y r y).symm ▸ rank_mul_le_right y (r * y))
  have k := (Rk.add_of_le (inf_le_left (a := S.O v) (b := (times K y).ker)) bot_le).ge
  grw [S.even (y := 1 - r * y) (inf_le_left.trans (S.O_le v)) fun x m => ⟨x, by rw [sub_smul, mul_smul, show y • x = 0 from m.2, smul_zero, sub_zero, one_smul]⟩, S.Rk_O,
    Rk.self_inf, ← tsub_le_iff_right, ← ENNReal.ofReal_sub _ (mul_nonneg (norm_nonneg _) (area_nonneg v)), rank_one_sub (by rw [mul_assoc, ← mul_assoc y, e])] at k
  exact le_trans (ENNReal.ofReal_le_ofReal (by nlinarith [area_nonneg v])) k

namespace Exchange
variable (S : Exchange K F)

theorem Θ_zero : S.Θ 0 = 0 := by simpa using S.Θ_add (S.O 0).zero_mem (S.O 0).zero_mem

theorem Θ_sub {b} (m : a ∈ S.O v) (k : b ∈ S.O v) : S.Θ (a - b) = S.Θ a - S.Θ b := eq_sub_of_add_eq (by rw [← S.Θ_add (sub_mem m k) k, sub_add_cancel])

def mirror (v : ℝ × ℝ) (X : Submodule (Up K)ᵐᵒᵖ (AmbientSpace K F)) : Submodule (Up K)ᵐᵒᵖ (AmbientSpace K F) where
  carrier := {a | a ∈ S.O v ∧ S.Θ a ∈ X}
  zero_mem' := by simp [Θ_zero]
  add_mem' a b := ⟨add_mem a.1 b.1, S.Θ_add a.1 b.1 ▸ add_mem a.2 b.2⟩
  smul_mem' := MulOpposite.forall.2 fun t _ a => ⟨Submodule.smul_mem _ _ a.1, S.Θ_smul a.1 t ▸ X.smul_mem _ a.2⟩

theorem Rk_mirror (v X Y) : Rk (S.mirror v X) (S.mirror v Y) = Rk (S.O v ⊓ X) Y := by
  have k := Free.Rk_transport (M := S.O v) (N := S.O v) (X := (S.mirror v X).comap (S.O v).subtype) (Y := (S.mirror v Y).comap (S.O v).subtype)
    (X' := X.comap (S.O v).subtype) (Y' := Y.comap (S.O v).subtype) (MulSemiringAction.toRingEquiv 𝔖 (Up K) S.γ)
    ⟨Function.Involutive.toPerm (fun a => ⟨S.Θ a, S.Θ_mem a.2⟩) fun a => Subtype.ext (S.Θ_Θ a.2), fun a b => Subtype.ext (S.Θ_add a.2 b.2)⟩
    (fun c a => Subtype.ext (S.Θ_smul a.2 c)) (fun a => (and_iff_right a.2).symm) fun a => (and_iff_right a.2).symm
  rw [Rk.comap_comap, Rk.comap_comap, Submodule.range_subtype] at k
  rw [k, inf_of_le_right fun _ => And.left]

theorem Rk_le {X Y : Submodule (Up K)ᵐᵒᵖ (AmbientSpace K F)} (l : X ≤ S.O v) (h : ∀ a ∈ X, S.Θ a ∈ Y) : Rk X ⊥ ≤ Rk Y ⊥ :=
  le_trans (Rk.mono (fun a m => by exact ⟨l m, h a m⟩) fun a m => by rw [← S.Θ_Θ m.1, show S.Θ a = 0 from m.2]; exact S.Θ_zero)
    ((S.Rk_mirror v Y ⊥).trans_le (Rk.mono_left inf_le_right))

def agree (x y : Up F) (v : ℝ × ℝ) : Submodule (Up K)ᵐᵒᵖ (AmbientSpace K F) where
  carrier := {a | a ∈ S.O v ∧ x • a ∈ S.O v ∧ S.Θ (x • a) = y • S.Θ a}
  zero_mem' := by simp [Θ_zero]
  add_mem' := fun ⟨a, b, c⟩ ⟨p, q, r⟩ => ⟨add_mem a p, by rw [smul_add, S.Θ_add b q, S.Θ_add a p, c, r, smul_add]; exact ⟨add_mem b q, rfl⟩⟩
  smul_mem' := MulOpposite.forall.2 fun t _ ⟨a, b, c⟩ =>
    ⟨Submodule.smul_mem _ _ a, by rw [smul_comm, S.Θ_smul b, S.Θ_smul a, c, smul_comm y]; exact ⟨Submodule.smul_mem _ _ b, rfl⟩⟩

def Agrees (ε : ℝ) (x y : Up F) : Prop := 0 ≤ ε ∧ ∀ᶠ n : ℝ in atTop, Rk (S.O (n, n)) (S.agree x y (n, n)) ≤ .ofReal (ε * area (n, n))

variable {S}

namespace Agrees

theorem mono (h : S.Agrees ε x y) (l : ε ≤ δ) : S.Agrees δ x y := ⟨h.1.trans l, h.2.mono fun _ k => k.trans (by gcongr; exact area_nonneg _)⟩

theorem of {a b} (h : S.Agrees ε x y) (k : S.Agrees δ x' y') (l : ∀ v, Rk (S.O v) (S.agree a b v) ≤ Rk (S.O v) (S.agree x y v) + Rk (S.O v) (S.agree x' y' v)) :
    S.Agrees (ε + δ) a b :=
  ⟨add_nonneg h.1 k.1, (h.2.and k.2).mono fun _ m => (l _).trans (by rw [add_mul]; exact add_le_ofReal m.1 m.2 (mul_nonneg h.1 (area_nonneg _)) (mul_nonneg k.1 (area_nonneg _)))⟩

theorem sub (h : S.Agrees ε x y) (k : S.Agrees δ x' y') : S.Agrees (ε + δ) (x - x') (y - y') := h.of k fun v => le_trans (Rk.anti_right <| by
  rintro _ ⟨⟨a, b, c⟩, -, q, r⟩; exact ⟨a, by rw [sub_smul, S.Θ_sub b q, c, r, sub_smul]; exact ⟨sub_mem b q, rfl⟩⟩) (Rk.inf_le_add ..)

theorem mul (h : S.Agrees ε x y) (k : S.Agrees δ x' y') : S.Agrees (δ + ε) (x * x') (y * y') := k.of h fun v =>
  (Rk.triangle _ (S.agree x' y' v) _).trans <| add_le_add le_rfl <| le_trans (b := Rk (S.agree x' y' v) ((S.agree x y v).comap (times K x')))
    (le_trans (Rk.anti_right <| by rintro _ ⟨⟨a, -, c⟩, -, q, r⟩; exact ⟨a, by rw [mul_smul, mul_smul, ← c]; exact ⟨q, r⟩⟩) (Rk.self_inf ..).le)
      (le_trans (Rk.mono_left fun _ m => by exact m.2.1) (Rk.comap_le ..))

theorem inv {x y : (Up F)ˣ} (h : S.Agrees ε x y) : S.Agrees ε x⁻¹.1 y⁻¹.1 := ⟨h.1, h.2.mono fun n => le_trans <| by
  have l : (S.agree x y (n, n)).map (times K x.1) ≤ S.agree x⁻¹.1 y⁻¹.1 (n, n) := by
    rintro _ ⟨w, ⟨a, b, c⟩, rfl⟩
    exact ⟨b, by simp only [DistribSMul.toLinearMap_apply, c, ← mul_smul, Units.inv_mul, one_smul, a, and_self]⟩
  have low : S.agree x y (n, n) ≤ S.O (n, n) := fun _ => And.left
  have e := (Rk.add_of_le (X := S.O (n, n)) (l.trans fun _ => And.left) bot_le).trans (Rk.add_of_le low bot_le).symm
  rw [show Rk (Submodule.map ..) ⊥ = _ from (Submodule.map_bot (times K x.1)) ▸ Rk.map_eq (f := times K x.1) (MulAction.injective x) (S.agree x y (n, n)) ⊥] at e
  exact (Rk.anti_right l).trans (ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Rk.mono_left low).trans (S.Rk_O _).le)) e.le)⟩

theorem of_poly (p : S.IsPoly 0 x) (e : ∀ v, ∀ a ∈ S.O v, S.Θ (x • a) = y • S.Θ a) : S.Agrees 0 x y :=
  ⟨le_rfl, .of_forall fun n => (Rk.anti_right (Y' := S.O (n, n)) fun a m => by exact ⟨m, by simpa using p.mem m, e _ a m⟩).trans (by simp)⟩

end Agrees
end FormsAsCovers.Summit.Prime.Yoneda.Exchange
