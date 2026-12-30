import Gln.GaussianModel.Ramanujan.HardFields.OrthogonalFlags
import Gln.GaussianModel.MaassForms.HardSubspace.Conditioning.Main

noncomputable section

namespace RamanujanBound.HardFields

open GaussianFoundations GaussianFoundations.TestsBoundedBy Lin.Sub Filter Equiv
open Maass.HardSubspace₂ (Letters)
open Maass.HardSubspace₂.Condition (Start Semistable)
open scoped Nat

variable {L : Lin} [Ranked L] {ι : Type} [Fintype ι] {T : Letters ι} {p : ℕ} {D B : ℝ}

local instance noHeights : Degrees L where
  divisors := ⟨Empty, ⊤, fun _ _ => trivial, 0, by simp⟩
  Bdl := ⊤
  ht _ := 0
  vol _ _ := 0
  dense := dense_univ
  closed c := isClosed_univ.inter (isClosed_const (p := (0 : ℝ) ≤ c))
  continuous_vol _ := continuous_const
  ht_nonneg := by simp
  ht_top := rfl
  ht_prod := by simp
  vol_zero := by simp
  vol_bot := by simp
  vol_add := by simp
  vol_prod := by simp
  vol_diagonal := by simp
  exact := by simp

theorem ends_neutral {a : AddMonoid.End L.M} (h : a ∈ ends ⊤) : a ∈ ends Neutral := h.imp fun _ h => ⟨h.1, trivial, rfl⟩

namespace Registers

variable (C : Registers L T D B)

def germ : TestsBoundedBy.Germ L where
  gen I := {a | (∃ s ∈ I, ∃ k, C.u s k = a) ∨ ∃ σ : finitary, (∀ s ∉ I, σ.1 s = s) ∧ C.θ σ = a}
  mono _ _ l _ := Or.imp (.imp fun s => .imp_left (@l s)) (.imp fun _ => .imp_left fun h s m => h s (mt (@l s) m))
  comm d := by
    have k (σ s a) (h : σ.1 s = s) : Commute (C.θ σ) (C.u s a) := (C.θ_u σ s a).trans (by rw [h])
    rintro (⟨s, m, a, rfl⟩ | ⟨σ, h, rfl⟩) (⟨t, m', b, rfl⟩ | ⟨τ, h', rfl⟩)
    exacts [C.u_u _ _ (d.forall_ne_finset m m'), (k τ s a (h' s (Finset.disjoint_left.1 d m))).symm, k σ t b (h t (Finset.disjoint_right.1 d m')),
      Commute.map (x := σ) (y := τ) (Subtype.ext (Perm.Disjoint.commute fun s => (not_or_of_imp (Finset.disjoint_left.1 d ·)).imp (h s) (h' s))) C.θ]
  mor := by rintro _ _ (⟨s, -, a, rfl⟩ | ⟨σ, -, rfl⟩); exacts [⟨0, mor_zero.2 (ends_neutral (C.u_mem ..))⟩, ⟨0, mor_zero.2 (ends_neutral (C.θ_mem σ))⟩]
  θ := (C.θ.codRestrict (ends Neutral) fun σ => ends_neutral (C.θ_mem σ)).toHomUnits
  θ_mem h := Subring.subset_closure (.inr ⟨_, h, rfl⟩)
  conj σ := by
    rintro (⟨s, m, a, rfl⟩ | ⟨τ, h, rfl⟩)
    · exact ⟨_, .inl ⟨_, Finset.mem_image_of_mem _ m, a, rfl⟩, C.θ_u ..⟩
    exact ⟨_, .inr ⟨σ * τ * σ⁻¹, fun s m => by simp [h (σ.1.symm s) fun h => m (Finset.mem_image.2 ⟨_, h, by simp⟩)], rfl⟩, (SemiconjBy.conj_mk σ τ).map C.θ⟩

def start : Start L where
  toGerm := C.germ
  κ := ι
  T := T
  B := B
  z := C.z
  neutral _ _ := ⟨trivial, rfl⟩
  scores s := Flag.lawSupportedIn_Icc_iff.2 ((C.near.bounded s).imp_right fun h _ l => bot_unique (((C.z s).antitone l.le).trans h.le))
  obeys := C.near.obeys
  semistable s := .of_unit (abs_nonpos_iff.1 (C.near.mean s)) (C.near.semistable s)
  orthogonal u n := C.near.meanOn_eq n u
  lives s u := Germ.lives_iff.2 <| by
    rintro J d _ (⟨r, -, a, rfl⟩ | ⟨σ, h, rfl⟩) x m
    exacts [C.u_z r a s u x m, h s (by simpa using d) ▸ C.θ_z σ s u x m]
  emb_z σ s u :=
    have k σ s : (C.germ.θ σ).emb (C.z s u) ≤ C.z (σ.1 s) u := (Auto.emb_le _).2 (C.θ_z σ s u)
    eq_of_le_of_rk_le (k σ s) (by simpa using rk_mono (k σ⁻¹ (σ.1 s)))

theorem hasUnits : (C.germ.rules 0 0).HasUnits := fun κ _ _ _ => by
  have ex (n : ℕ) : ∃ E : κ → κ → Matrix (Fin n !) (Fin n !) ℤ,
      Fintype.card κ ≤ n → ∑ i, E i i = 1 ∧ ∀ i j k l, E i j * E k l = if j = k then E i l else 0 := by
    by_cases l : Fintype.card κ ≤ n; swap; exact ⟨0, by simp [l]⟩
    obtain ⟨m, h⟩ := Nat.dvd_factorial Fintype.card_pos l
    have f : Matrix κ κ ℤ →+* Matrix (Fin n !) (Fin n !) ℤ := (Matrix.reindexAlgEquiv ℤ ℤ (Fintype.equivOfCardEq (by simp [h]))).toRingHom.comp
      ((Matrix.blockDiagonalRingHom κ (Fin m) ℤ).comp (Pi.constRingHom _ _))
    refine ⟨fun i j => f (.single i j 1), fun _ => ⟨by rw [← _root_.map_sum, Matrix.sum_single_one, f.map_one], fun i j k l => ?_⟩⟩
    rw [← f.map_mul]; split <;> simp [*]
  choose E h using ex
  have base : Site := (0 : ℝ)
  let u := (C.u base).codRestrict C.germ.ring fun a => C.germ.gen_mem (I := {base}) (.inl ⟨_, by simp, a, rfl⟩)
  refine ⟨fun i j => u (E · i j), fun i j => mor_zero.2 (ends_neutral (C.u_mem ..)), ?_, fun i j k l => ?_⟩
  · rw [← _root_.map_sum, ← u.map_one]; exact Subtype.ext (C.same _ ((eventually_ge_atTop _).mono fun n m => by simpa using (h n m).1))
  · rw [← u.map_mul, ← u.map_zero, ← apply_ite]
    exact Subtype.ext (C.same _ ((eventually_ge_atTop _).mono fun n m => ((h n m).2 i j k l).trans (by split <;> rfl)))

end Registers

end RamanujanBound.HardFields

namespace RamanujanBound.HardFields

open GaussianFoundations Maass.HardSubspace₂.Scales

theorem Registers.exists_flag_far_from_transpose {L : Lin} [Ranked L] {ι : Type} [Fintype ι] [Nonempty ι] {T : Maass.HardSubspace₂.Letters ι} {D B : ℝ} (p : ℕ) [h : HasChar L p]
    (C : Registers L T D B) : ∃ (L : Lin) (_ : World L) (_ : HasChar L p) (y : SubspaceFlag₂ L ι), (Neutral : Class L).HasSwaps ∧ (∀ t, Neutral (y t)) ∧
      Bounded y ∧ Maass.HardSubspace₂.Obeys T y ∧ D ≤ whole y ^ 2 := by
  let _ : Degrees L := noHeights
  obtain ⟨L', w, A, (y : SubspaceFlag₂ L' ι), neutral, scores, obeys, semi, le⟩ := C.start.exists_model_with_semistable_flag C.hasUnits
  obtain ⟨-, -, swaps, -⟩ := Maass.HardSubspace₂.Condition.exists_ends C.germ A
  obtain ⟨a, b⟩ := Flag.lawSupportedIn_Icc_iff.1 scores
  refine ⟨L', w, ⟨fun x => ?_⟩, y, swaps, neutral, ⟨_, top_unique (a.ge.trans (y.antitone (by simp))), b _ (lt_add_one _)⟩, obeys, ?_⟩
  · have : (p : C.germ.ring) = 0 := Subtype.ext (AddMonoid.End.ext _ h.nsmul_eq_zero)
    exact congr($((map_natCast A.op p).symm.trans ((congrArg A.op this).trans A.op.map_zero)) x)
  · have b := Maass.HardSubspace₂.SeparatingFlags₂.Flags.norm_le_whole (ι := ι) semi
    rw [Nat.card_eq_fintype_card] at b
    exact le_of_mul_le_mul_right (((C.near.norm _).trans le).trans b) (by simp [Fintype.card_pos])

end RamanujanBound.HardFields
