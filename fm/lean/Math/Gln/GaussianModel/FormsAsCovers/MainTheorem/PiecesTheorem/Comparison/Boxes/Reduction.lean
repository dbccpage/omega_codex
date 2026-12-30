import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.WithLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.Powers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.CellHypotheses

set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal Model Model.Over Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)
open scoped Grand.Volume
open Fintype (card)
open FormsAsCovers.Summit.Products (xs)

local notation "I" => ℕ × ℕ × ℕ

section
variable {K F α β : Type} [OpField K] [OpField F] [Consts K F] [Fintype α] [Fintype β] {Q : Boxed K F} {C : Reduction (Up F)}

structure Boxed.HasPower (Q : Boxed K F) {Λ : Type} [OpField Λ] {R : Subring (Up F)} (ρ : R →+* Λ) : Prop where
  proj {α β : Type} [Fintype α] [Fintype β] (z : Matrix α β F) : ∃ w : Matrix β α F, z * w * z = z ∧ ∀ i j, (z * w) i j ∈ Q.ring
  lim {α β : Type} [Fintype α] [Fintype β] (a : I → Matrix α β Q.ring) : ∃ x : Matrix α β R, x.map R.subtype = limitMatrix (a · |>.map Q.ring.subtype) ∧
    Tendsto (fun q => Mx.rk ((a q).map Q.ρ)) tripleUltrafilter (𝓝 (Mx.rk (x.map ρ)))

theorem Boxed.HasPower.exists_proj {Λ : Type} [OpField Λ] {R : Subring (Up F)} {ρ : R →+* Λ} (h : Q.HasPower ρ) (z : Matrix α β (Up F)) :
    ∃ (π : I → Matrix α α Q.ring) (w : Matrix β α (Up F)), z * w * z = z ∧ z * w = limitMatrix (π · |>.map Q.ring.subtype) ∧ ∀ q, π q * π q = π q := by
  choose a e using fun i j => mk₃_surjective (z i j)
  obtain rfl : limitMatrix (fun q => .of (a · · q)) = z := Matrix.ext e
  choose w reg mem using fun q => h.proj (.of (a · · q))
  have mul {α β γ : Type} [Fintype β] (x : I → Matrix α β F) (y : I → Matrix β γ F) : limitMatrix x * limitMatrix y = limitMatrix fun q => x q * y q :=
    Matrix.ext fun i j => by simp only [limitMatrix, Matrix.mul_apply, Matrix.of_apply, ← map_mul, ← map_sum, Finset.sum_fn]; rfl
  refine ⟨fun q => .of (⟨_, mem q · ·⟩), limitMatrix w, by simp only [mul, reg], mul .., fun q => Matrix.map_injective Q.ring.subtype_injective (Matrix.map_mul.trans ?_)⟩
  exact (Matrix.mul_assoc (Matrix.of (a · · q) * w q) _ (w q)).symm.trans (congrArg (· * w q) (reg q))

theorem IsBezout.hasPower {B : Ground} {φ ψ : F →+* B.E} (h : IsBezout K φ) {s : B.SplitsAt tripleUltrafilter} {Λ R : Type} [OpField Λ] [OpField R] {loc : s.ring →+* Λ} {ρ : B.ring →+* R} (le)
    (power : IsPowerOf loc ρ) (conj : ∀ x : ℕ → F, ∃ θ : B.Eˣ, θ.1 ∈ B.consts ∧ θ⁻¹.1 ∈ B.consts ∧ ∀ n, θ * φ (x n) * θ⁻¹.1 = ψ (x n)) :
    Boxed.HasPower (K := K) ⟨B.ring.comap φ, h.const, R, ρ.comp (φ.restrict _ _ fun _ => id), le⟩ (loc.comp ((limHom ψ).restrict (s.ring.comap (limHom ψ)) _ fun _ => id)) := by
  classical
  refine ⟨h.exists_proj, fun {α β} _ _ a => ?_⟩
  have each (q : I) : ∃ b : Matrix α β B.ring, (∀ i j, (b i j).1 = ψ (a q i j)) ∧ Mx.rk (b.map ρ) = Mx.rk (((a q).map (φ.restrict _ B.ring fun _ => id)).map ρ) := by
    obtain ⟨x, sub⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range fun p : α × β => (a q p.1 p.2).1)
    obtain ⟨θ, m₁, m₂, e⟩ := conj x
    let o : B.ringˣ := ⟨⟨_, B.le m₁⟩, ⟨_, B.le m₂⟩, Subtype.ext θ.mul_inv, Subtype.ext θ.inv_mul⟩
    have le (o : B.ringˣ) (b : Matrix α β B.ring) : Mx.rk ((b.map (o.1 * · * o⁻¹.1)).map ρ) ≤ Mx.rk (b.map ρ) :=
      le_trans (le_of_eq (congrArg _ (Matrix.ext (by simp)))) ((Mx.rk_mul_le_left _ (.diagonal fun _ : β => ρ o⁻¹.1)).trans (rk_smul_le (ρ o) _).1)
    refine ⟨_, fun i j => ?_, (le o _).antisymm (le_trans (le_of_eq (congrArg _ (Matrix.ext fun _ _ => congrArg ρ (by simp [mul_assoc])))) (le o⁻¹ _))⟩
    obtain ⟨n, (k : x n = (a q i j).1)⟩ := sub ⟨(i, j), rfl⟩
    exact (k ▸ e n :)
  choose b val rank using each
  have e (i j) : UltraPower.mk tripleUltrafilter (b · i j |>.1) = limHom ψ (mk₃ (a · i j |>.1)) := (congrArg _ (funext (val · i j))).trans (limHom_mk ..).symm
  exact ⟨.of fun i j => ⟨mk₃ (a · i j |>.1), s.mem_ring.2 (e i j ▸ s.isLocal ⟨_, B.mem_seqs.2 (b · i j |>.2)⟩)⟩, rfl, (power b _ fun i j => (e i j).symm).congr rank⟩

theorem Boxed.rk_idem {π : Matrix α α Q.ring} (e : π * π = π) : Mx.rk (π.map Q.ρ) = Mx.rk (π.map Q.ring.subtype) := by
  classical
  have a := Mx.rk_add_le (π.map Q.ρ) ((1 - π).map Q.ρ); have b := Mx.rk_sylvester (π.map Q.ring.subtype) ((1 - π).map Q.ring.subtype)
  rw [← Matrix.map_add _ (map_add _), add_sub_cancel, Matrix.map_one _ (map_zero _) (map_one _), Mx.rk_one] at a
  rw [← Matrix.map_mul, mul_one_sub, e, sub_self, Matrix.map_zero _ (map_zero _), Mx.rk_zero] at b
  linarith [Q.rk_le π, Q.rk_le (1 - π)]

abbrev Boxed.HasPower.reduction {Λ : Type} [OpField Λ] {R : Subring (Up F)} {ρ : R →+* Λ} (h : Q.HasPower ρ) : Reduction (Up F) := ⟨R, Λ, ρ, fun z => by
  obtain ⟨π, w, reg, e, idem⟩ := h.exists_proj z
  obtain ⟨x, val, lim⟩ := h.lim π
  refine ⟨x, by rw [val, ← e, reg], ⟨w, e.trans val.symm⟩, (tendsto_nhds_unique (lim.congr fun q => Boxed.rk_idem (idem q)) (tendsto_limitMatrix _)).trans ?_⟩
  rw [← e]; exact (Mx.rk_mul_le_left ..).antisymm ((congrArg Mx.rk reg).ge.trans (Mx.rk_mul_le_left ..))⟩

theorem toReal_rank_img_eq_rank_sub {γ : Type} [Fintype γ] (a : Matrix α β K) (b : Matrix α γ K) : (Rk (Mx.img a) (Mx.img b)).toReal = Mx.rk (a.fromCols b) - Mx.rk b := by
  rw [eq_sub_iff_add_eq, ← ENNReal.toReal_ofReal (Mx.rk_nonneg b), ← ENNReal.toReal_ofReal (Mx.rk_nonneg (a.fromCols b)), ← Mx.Rk_img, ← Mx.Rk_img, Mx.img_fromCols,
    ← ENNReal.toReal_add (Rk_pi_ne_top _ _) (Rk_pi_ne_top _ _), ← Rk.sup_self, Rk.add_of_le le_sup_right bot_le]

theorem Reduction.red_of {z : Matrix α β (Up F)} {w : Matrix β α (Up F)} {π : Matrix α α C.ring} (reg : z * w * z = z) (e : π.map C.ring.subtype = z * w) : C.red z = Mx.img (π.map C.ρ) := by
  obtain ⟨a, ⟨v, b⟩, -⟩ := (C.proj z).choose_spec
  refine le_antisymm (Mx.img_le_img.2 ⟨(C.proj z).choose.map C.ρ, ?_⟩) (Mx.img_le_img.2 ⟨π.map C.ρ, ?_⟩) <;> rw [← Matrix.map_mul] <;>
    refine congrArg (Matrix.map · _) (Matrix.map_injective C.ring.subtype_injective (.trans ?_ Matrix.map_mul.symm)) <;> beta_reduce
  exacts [by rw [e, ← b, ← Matrix.mul_assoc, reg], by rw [e, ← Matrix.mul_assoc, a]]

end
end FormsAsCovers.Summit.Prime.Yoneda
