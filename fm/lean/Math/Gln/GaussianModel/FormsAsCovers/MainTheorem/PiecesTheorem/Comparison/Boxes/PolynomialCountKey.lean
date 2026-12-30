import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.BalancedPolynomials

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model Matrix
open Fintype (card)
open Submodule (span)
open scoped ENNReal

local notation "I" => ℕ × ℕ × ℕ
variable {K F α β γ ι : Type} [OpField K] [OpField F] [Consts K F] [Fintype α] [Fintype β] [Fintype γ] [Fintype ι] {c k μ δ : ℝ} {v : ℝ × ℝ}

theorem Rk_img_le (A : Matrix α ι K) (B : Matrix α β K) (T : Matrix β ι K) : Rk (Mx.img A) (Mx.img B) ≤ .ofReal (Mx.rk (A - B * T)) := by
  rw [← Mx.Rk_img]
  refine (Rk.mono_left (X' := Mx.img (A - B * T) ⊔ Mx.img B) ?_).trans ((Rk.sup_self ..).trans_le (Rk.anti_right bot_le))
  rintro _ ⟨x, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨x, rfl⟩, _, ⟨T *ᵥ x, rfl⟩, by simp [Mx.lin_apply, sub_mulVec]⟩

theorem Rk_pi_ne_top (X Y : Submodule Kᵐᵒᵖ (α → K)) : Rk X Y ≠ ∞ := by
  classical exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Rk.mono (le_top.trans Mx.img_one.ge) bot_le).trans (Mx.Rk_img (1 : Matrix α α K)).le)

variable [Serves K F]

variable (K) in
theorem exists_mover (J : Site ↪ Site) {s : Set F} (count : s.Countable) : ∃ θ : Kˣ, ∀ x ∈ s, emb K F θ * QuaternionForms.move J x = x * emb K F θ := by
  obtain ⟨x, sub⟩ := Set.countable_iff_exists_subset_range.1 count
  obtain ⟨g, e⟩ := exists_move_on J count
  obtain ⟨_, ⟨θ, rfl⟩, -, k⟩ := Serves.out (K := K) g⁻¹ ∅ (g • x) Set.countable_empty nofun
  refine ⟨θ, fun _ m => ?_⟩
  obtain ⟨n, rfl⟩ := sub m
  rw [e _ m]
  exact (k n).trans (congrArg (· * _) (inv_smul_smul ..))

variable (K) in
theorem exists_slices {s : Set F} (count : s.Countable) (κ : ℕ) : ∃ a b : Fin κ → K, (∀ x ∈ s, ∀ j, emb K F (a j) * ev x = x * emb K F (a j)) ∧
    ∀ i j, b i * a j = if i = j then od (corner K κ) else 0 := by
  obtain ⟨θ, e⟩ := exists_mover K TestsBoundedBy.even count
  obtain ⟨P, -⟩ := Mx.exists_packing (ι := Fin κ) (e := corner K κ) corner_spec.1 (by simp [corner_spec.2, mul_inv_le_one])
  refine ⟨fun j => θ * od (P.inj j), fun i => od (P.proj i) * θ⁻¹.1, fun x m j => ?_, fun i j => ?_⟩
  · rw [_root_.map_mul, map_oddEmbedding, mul_assoc, ← (evenEmbedding_apart_oddEmbedding x _).commute.eq, ← mul_assoc, ← mul_assoc]; exact congrArg (· * _) (e x m)
  rw [mul_assoc, θ.inv_mul_cancel_left, ← _root_.map_mul]
  split_ifs with h
  exacts [h ▸ congrArg od (P.proj_inj i), by rw [P.proj_inj_of_ne h, map_zero]]

namespace Boxed
variable (Q : Boxed K F)

theorem move_mem (J) {x} (m : x ∈ Q.ring) : QuaternionForms.move J x ∈ Q.ring := by
  obtain ⟨θ, e⟩ := exists_mover K J (Set.countable_singleton x)
  simpa [← e x rfl, ← mul_assoc, ← _root_.map_mul] using mul_mem (Q.mem θ⁻¹.1) (mul_mem m (Q.mem θ))

def vecs : AddSubgroup (AmbientSpace K F) := ((vec K).comp (Q.ring.subtype.toAddMonoidHom.compLeft I)).range

def Vanishes (h : F) (δ : ℝ) : Prop := ∀ {α ι : Type} [Fintype α] [Fintype ι] (A T : Matrix α ι Q.ring),
  Mx.rk (A.map Q.ρ) ≤ Mx.rk (A.map Q.ring.subtype - h • T.map Q.ring.subtype) + card α * δ

theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.rk_smul_le (x : K) (A : Matrix α ι K) : Mx.rk (x • A) ≤ Mx.rk A ∧ Mx.rk (x • A) ≤ card α * ‖x‖ := by
  classical rw [smul_eq_diagonal_mul]; exact ⟨Mx.rk_mul_le_right .., (Mx.rk_mul_le_left ..).trans (by simp [Mx.rk_diagonal])⟩

variable {Q} in
theorem Vanishes.move {h : F} (k : Q.Vanishes h δ) (J) : Q.Vanishes (QuaternionForms.move J h) δ := fun A T => by
  obtain ⟨θ, e⟩ := exists_mover K J (Set.countable_singleton h)
  refine le_trans (le_trans (le_of_eq (congrArg _ (Matrix.ext fun i j => ?_))) (rk_smul_le (Q.ρ (Q.const θ⁻¹.1)) _).1)
    ((k (Q.const θ • A) (Q.const θ • T)).trans (add_le_add_left (le_trans (le_of_eq (congrArg _ (Matrix.ext fun i j => ?_))) (rk_smul_le (emb K F θ) _).1) _))
  · simp only [Matrix.smul_apply, map_apply, smul_eq_mul, ← _root_.map_mul, ← mul_assoc, θ.inv_mul, _root_.map_one, one_mul]
  · simp [mul_sub, ← mul_assoc, e h rfl]

theorem term_le {n κ : ℕ} (pos : 0 < κ) {E : Fin n → Q.ring} {V : K} {C : Matrix (α × Fin n) ι K} (B : γ → Matrix α β Q.ring) {h : F} (δ0 : 0 ≤ δ) (van : Q.Vanishes h δ) (u : F)
    (bal : ∀ P : Matrix (α × Fin n) (ι × Fin κ) K, (∀ i j, V * P i j = P i j) → k * (Mx.rk P / κ) - c ≤ Mx.rk ((of fun a b => ∑ l, E l * Q.const (P (a, l) b)).map Q.ρ))
    (cut : ∀ i j, ev V * C i j = C i j ∧ od (corner K κ) * C i j = C i j) (eq : ∀ g j, ∃ t : β → Q.ring, ∀ a, ∃ t' : Q.ring,
      ev u ∣ ∑ l, ev (E l).1 * emb K F (C (a, l) j) - (∑ b, ev (B g a b).1 * (t b).1 + ev h * t'.1)) :
    k * Mx.rk C ≤ (Rk (⨅ g, Mx.img ((B g).map Q.ρ)) ⊥).toReal + c + card γ * (card α * (‖u‖ + δ)) := by
  classical
  obtain ⟨s, s', conj, orth⟩ := exists_slices K (((((Set.countable_range fun l => (E l).1).union
    (Set.countable_range fun p : γ × α × β => (B p.1 p.2.1 p.2.2).1)).insert (emb K F V)).insert h).insert u) κ
  simp only [Set.forall_mem_insert, Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Prod.forall] at conj
  obtain ⟨cu, ch, cV, cE, cB⟩ := conj
  let P : Matrix (α × Fin n) (ι × Fin κ) K := of fun i j => s j.2 * C i j.1
  specialize bal P fun i j => (mul_assoc ..).symm.trans <| by
    rw [← show s j.2 * ev V = V * s j.2 from (emb K F).injective (by simpa [map_ev] using cV j.2), mul_assoc, (cut ..).1]; rfl
  have size : Mx.rk P = κ * Mx.rk C := by
    refine .trans (b := Mx.rk (blockDiagonal fun _ : Fin κ => C)) (le_antisymm ?_ ?_) (by
      rw [← kronecker_one, Mx.rk_kronecker (Apart.of_fixed fun g => Matrix.ext fun a b => by simp [Matrix.one_apply]).symm, Mx.rk_one, Fintype.card_fin, mul_comm])
    · exact le_trans (le_of_eq (congrArg _ (Matrix.ext fun i j => by rw [mul_apply, Fintype.sum_prod_type]; simp [P, blockDiagonal_apply])))
        (Mx.rk_mul_le_right (of fun i (j : _ × Fin κ) => if i = j.1 then s j.2 else 0) _)
    refine le_trans (le_of_eq (congrArg _ (Matrix.ext fun i j => ?_))) (Mx.rk_mul_le_right (of fun (i : _ × Fin κ) j => if i.1 = j then s' i.2 else 0) P)
    simp [mul_apply, P, blockDiagonal_apply, ← mul_assoc, orth, cut]
  rw [size, mul_div_cancel_left₀ _ (by positivity)] at bal
  generalize eZ : (of fun a b => ∑ l, E l * Q.const (P (a, l) b)) = Z at bal
  have each (g) : Rk (Mx.img (Z.map Q.ρ)) (Mx.img ((B g).map Q.ρ)) ≤ .ofReal (card α * (‖u‖ + δ)) := by
    choose t t' w e using eq g
    let T : Matrix β (ι × Fin κ) Q.ring := of fun b j => Q.const (s j.2) * t j.1 b
    let T' : Matrix α (ι × Fin κ) Q.ring := of fun a j => Q.const (s j.2) * t' j.1 a
    have small : (Z - B g * T).map Q.ring.subtype - h • T'.map Q.ring.subtype = u • of fun a (j : ι × Fin κ) => emb K F (s j.2) * w j.1 a := by
      refine Matrix.ext fun a j => ?_
      have := congrArg (emb K F (s j.2) * ·) (e j.1 a)
      simp only [mul_sub, mul_add, Finset.mul_sum, ← mul_assoc, cu, ch, cE, cB] at this
      simpa [← eZ, mul_apply, P, T, T', mul_assoc, sub_sub] using this
    refine (Rk_img_le _ _ (T.map Q.ρ)).trans (ENNReal.ofReal_le_ofReal ?_)
    grw [← Matrix.map_mul, ← Matrix.map_sub _ (map_sub _), van _ T', small, (rk_smul_le ..).2, mul_add]
  have total := (Rk.triangle _ _ ⊥).trans (add_le_add ((Rk.iInf_le_sum ..).trans (Finset.sum_le_sum fun g _ => each g)) (ENNReal.ofReal_toReal (Rk_pi_ne_top _ _)).ge)
  rw [Mx.Rk_img, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  linarith

end Boxed

namespace Pads.IsBalanced
variable {S : Pads K F} {Q : Boxed K F} (bal : S.IsBalanced Q μ)
include bal

theorem mem_vecs {x} : x ∈ S.upTo v → x ∈ Q.vecs | ⟨c, _, e⟩ => ⟨fun q => ⟨comb K (ev <| S.E q ·) (c q),
  by rw [comb_eq]; exact sum_mem fun _ _ => mul_mem (Q.move_mem _ (bal.mem ..)) (Q.mem _)⟩, e⟩

theorem Rk_le (p₁ : 0 < v.1) (p₂ : 0 < v.2) (B : γ → Matrix α β Q.ring) {h : I → F} (δ0 : 0 ≤ δ) (small : ∀ q, Q.Vanishes (h q) δ) (e : Up F) (x : ι → α → AmbientSpace K F)
    (mem : ∀ j a, x j a ∈ S.upTo v) (low : ∀ g j, ∃ t : β → AmbientSpace K F, (∀ b, t b ∈ Q.vecs) ∧
      ∀ a, ∃ t' ∈ Q.vecs, ∃ w : AmbientSpace K F, x j a = ∑ b, mk₃ (fun _ => (B g a b).1) • t b + mk₃ h • t' + e • w) :
    weight μ v * (Rk (span (Up K)ᵐᵒᵖ (.range x)) ⊥).toReal ≤ (Rk (⨅ g, Mx.img ((B g).map Q.ρ)) ⊥).toReal + card α * (v.2 / μ) + card γ * (card α * (‖e‖ + δ)) := by
  classical
  choose c has ec using mem
  choose t m t' m' w eq using low
  choose T eT using m
  choose T' eT' using m'
  choose W eW using fun g j a => vec_surjective (w g j a)
  obtain ⟨e, rfl⟩ := mk₃_surjective e
  obtain ⟨u, s, null, one, dvd⟩ := exists_share (K := K) (z := fun (p : γ × ι × α) q => comb K (ev <| S.E q ·) (c p.2.1 p.2.2 q) -
      (∑ b, ev (B p.1 p.2.2 b).1 * (T p.1 p.2.1 b q).1 + ev (h q) * (T' p.1 p.2.1 p.2.2 q).1 + ev (e q) * W p.1 p.2.1 p.2.2 q)) fun ⟨g, j, a⟩ => by
    refine (map_sub (vec K) (fun q => comb K (ev <| S.E q ·) (c j a q)) _).trans (sub_eq_zero.2 ((ec j a).trans ((eq g j a).trans ?_)))
    simp only [← eT, ← eT', ← eW, AddMonoidHom.comp_apply, smul_vec, ← map_sum, ← map_add, Finset.sum_fn]; rfl
  choose U p p' le using fun q => exists_gcd (e q) (u q)
  let C (q) : Matrix (α × Fin (S.n q)) ι K := of fun i j => c j i.1 q i.2 * s q
  choose C' reg _ using fun q => Mx.regular (C q)
  have wpos := weight_pos bal.pos p₁ p₂
  have size : (Rk (span (Up K)ᵐᵒᵖ (.range x)) ⊥).toReal ≤ Mx.rk (limitMatrix fun q => C' q * C q) := by
    refine ENNReal.toReal_le_of_le_ofReal (Mx.rk_nonneg _) (le_trans (le_trans (Rk.mono (Submodule.span_le.2 ?_) (by simp))
      (Rk.map_le (Free.comb (C := Up K) x) ..)) (Mx.Rk_img _).le)
    rintro _ ⟨j, rfl⟩
    refine ⟨_, Mx.img_le.1 le_rfl j, funext fun a => ?_⟩
    have k (j) : x j a = S.out fun q => op (s q) • c j a q := by rw [← op_out, one, op_one, one_smul, ec]
    simp only [Free.comb_apply, Finset.sum_apply, Pi.smul_apply, k, limitMatrix, of_apply, op_out, ← map_sum]
    refine congrArg _ (funext₂ fun q l => .trans ?_ (congrFun₂ (reg q) (a, l) j))
    rw [Matrix.mul_assoc, mul_apply]; simp [C]
  grw [size]
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt pos (card α)
  refine (le_of_tendsto_of_tendsto ((tendsto_limitMatrix _).const_mul _) ((((((tendsto_mk₃ e).add (mk₃_eq_zero.1 null)).add_const δ).const_mul (card α : ℝ)).const_mul
    (card γ : ℝ)).const_add ((Rk (⨅ g, Mx.img ((B g).map Q.ρ)) ⊥).toReal + card α * (v.2 / μ + η))) ((bal.le p₁ p₂ η0).mono fun q k => ?_)).trans (by linarith)
  dsimp only
  grw [Mx.rk_mul_le_right, ← le q]
  refine Q.term_le (S.pos q) B δ0 (small q) (U q) k (fun i j => ?_) fun g j => ⟨fun b => T g j b q * Q.const (s q), fun a => ⟨T' g j a q * Q.const (s q), ?_⟩⟩
  · have k : S.cut q v * C q i j = C q i j := (has j i.1).smul s q i.2
    refine ⟨V_mul k, ?_⟩
    rw [← k, cut, ← mul_assoc, ← (evenEmbedding_apart_oddEmbedding (S.V q v) _).commute.left_comm, ← _root_.map_mul, corner_spec.1]
  convert ((map_dvd ev ⟨_, (p' q).symm⟩).trans (dvd (g, j, a) q)).add (((map_dvd ev ⟨_, (p q).symm⟩).mul_right (W g j a q)).mul_right (emb K F (s q))) using 1
  simp [C, sub_mul, add_mul, Finset.sum_mul, mul_assoc]; abel

end Pads.IsBalanced
end FormsAsCovers.Summit.Prime.Yoneda
