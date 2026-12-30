import Gln.GaussianModel.SteinbergForms.Variety.Frames
import Gln.GaussianModel.MaassForms.RichFields.LimitsOfTypes
noncomputable section
namespace SteinbergForms.Variety
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {ι : Type} [Finite ι] {S : Variety Ω G P}
  {T : Frame Ω G P} {x : P} {N : SubField Ω} {ψ : Cell G}

namespace Ground
variable {F F' F'' : S.Ground}

theorem GroundFieldLe.trans (h : F.GroundFieldLe F') (h' : F'.GroundFieldLe F'') : F.GroundFieldLe F'' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem Generic.anti (h : F'.Generic x) (l : F.GroundFieldLe F') : F.Generic x := fun ι _ T ψ X m c => h ι T ψ X (fun i => l.frames (m i)) (l.const c)

theorem Rational.smul (h : F.Rational x) (g : G) : F.Rational (g • x) := fun T m ψ => T.K_smul g x ψ ▸ h T m _

variable (F)

theorem GroundFieldLe.refl : F.GroundFieldLe F := ⟨le_rfl, le_rfl⟩

theorem le_enlarge (N l r) : F.GroundFieldLe (F.enlarge N l r) := ⟨l, le_rfl⟩

theorem le_ground [IsRich Ω] : F.GroundFieldLe S.ground := ⟨le_top, F.subset⟩

abbrev kernels (x : P) (p : F.frames × Cell G) : Ω.Sub Unit := p.1.1.K x p.2

theorem adjoin_le : F.adjoin x ≤ N ↔ F.const ≤ N ∧ ∀ T ∈ F.frames, ∀ ψ, N (T.K x ψ) := by simp [adjoin, SubField.adjoin_le]

theorem const_le_adjoin (x) : F.const ≤ F.adjoin x := SubField.le_adjoin ..

theorem adjoin_K (m : T ∈ F.frames) (x ψ) : F.adjoin x (T.K x ψ) := (F.adjoin_le.1 le_rfl).2 T m ψ

@[simp] theorem adjoin_smul (g : G) (x : P) : F.adjoin (g • x) = F.adjoin x := by
  have l (g : G) (x : P) : F.adjoin (g • x) ≤ F.adjoin x := F.adjoin_le.2 ⟨F.const_le_adjoin x, fun T m ψ => T.K_smul g x ψ ▸ F.adjoin_K m x _⟩
  exact (l g x).antisymm (by simpa using l g⁻¹ (g • x))

variable {F}

theorem GroundFieldLe.adjoin_le (l : F.GroundFieldLe F') (x) : F.adjoin x ≤ F'.adjoin x :=
  F.adjoin_le.2 ⟨l.const.trans (F'.const_le_adjoin x), fun _ m => F'.adjoin_K (l.frames m) x⟩

theorem Rational.adjoin_eq (h : F.Rational x) : F.adjoin x = F.const := (F.adjoin_le.2 ⟨le_rfl, h⟩).antisymm (F.const_le_adjoin x)

end Ground

namespace Var
variable (v : S.Var)

theorem field_le : v.field ≤ N ↔ v.const ≤ N ∧ ∀ T ∈ v.frames, ∀ ψ, N (T.K v.pt ψ) := v.adjoin_le

theorem const_le : v.const ≤ v.field := v.const_le_adjoin _

theorem field_K {T} (m : T ∈ v.frames) (ψ) : v.field (T.K v.pt ψ) := v.adjoin_K m _ ψ

theorem field_block {T : ι → Frame Ω G P} (m : ∀ i, T i ∈ v.frames) (ψ) : v.field (Frame.block T ψ v.pt) :=
  v.field.toClass.pi fun i => v.field_K (m i) _

theorem exists_expr {A : Ω.Sub ι} (a : v.field A) {ε : ℝ} (p : 0 < ε) : ∃ (n : ℕ) (T : Fin n → Frame Ω G P) (ψ : Fin n → Cell G)
    (R : Ω.Sub (Fin n × Unit ⊕ ι)), (∀ i, T i ∈ v.frames) ∧ v.const R ∧ dist A (R.relImage (Frame.block T ψ v.pt)) < ε :=
  let ⟨n, g, q, R, c, d⟩ := SubField.exists_expr_pi a p
  ⟨n, fun i => (q i).1.1.move (g i), fun i => (q i).2, R, fun i => v.move_mem (q i).1.2 _, c, d⟩

abbrev Values (A : Ω.Sub ι) (Y : P → Ω.Sub ι) : Prop := Tracks S.generic (fun _ => .refl v.const) v.kernels (v.kernels v.pt) Y A

theorem values_const {A : Ω.Sub ι} (c : v.const A) : v.Values A fun _ => A := Tracks.const c

theorem values_K (m : T ∈ v.frames) (ψ) : v.Values (T.K v.pt ψ) (T.K · ψ) := Tracks.gen (A := v.kernels v.pt) (B := v.kernels) (⟨T, m⟩, ψ)

end Var
end SteinbergForms.Variety
