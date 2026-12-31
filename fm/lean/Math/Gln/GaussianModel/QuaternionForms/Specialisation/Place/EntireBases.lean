import Gln.GaussianModel.QuaternionForms.Specialisation.Place.EntireOperators

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology Special.Place

variable {L : Type} [CField L] {p : L} {R : CSubring L}

namespace Special.Place

theorem exists_unit {e : Const L} (m : p ∈ entire L) (i : p * p = p) (j : e * e = e) (r : ‖e‖ = ‖p‖) :
    ∃ γ : Const L, IsUnit γ ∧ ∃ u : Lˣ, ↑u ∈ entire L ∧ ↑u⁻¹ ∈ entire L ∧ u * p = e * γ * p ∧ (e : L) * u = e * γ * p := by
  lift p to Entire L using m
  obtain ⟨f, hf⟩ : ∃ f, f = (entire L).ofConst e := ⟨_, rfl⟩
  obtain ⟨γ, h⟩ := (entire L).serves.exists_generic (toFinite ({f, p} ∪ {1 - f, 1 - p})).countable
  obtain ⟨u, k⟩ : IsUnit (f * (entire L).ofConst γ * p + (1 - f) * (entire L).ofConst γ * (1 - p)) := Entire.isUnit_iff.2 fun τ => by
    obtain ⟨E, _, x, rfl⟩ := τ.exists_eq_type
    have A := (image_pair x _ _ ▸ (h.mono subset_union_left).map x).rank_mul
    have B := (image_pair x _ _ ▸ (h.mono subset_union_right).map x).rank_mul
    replace i : p * p = p := mod_cast i
    have I : x p * x p = x p := by rw [← map_mul, i]
    have J : x f * x f = x f := by simp only [hf, ← map_mul, j]
    have : ‖x f‖ = ‖x p‖ := by rw [rank_map_idem (resolves_entire L) x i, ← r, hf]; exact (x.comp _).rank_map e
    simp only [RankType.rank_type_hom, map_add, map_mul, map_sub, map_one, NHom.comp_apply] at A B ⊢
    rw [rank_add_of_blocks (e := x f) (f := x p), A, B, rank_one_sub I, rank_one_sub J, this] <;> simp [← mul_assoc, mul_sub, sub_mul, J, assoc I]
  replace j : (e : L) * e = e := mod_cast j
  refine ⟨γ, h.isUnit, Units.map ((entire L).incl : Entire L →* L) u, CSubring.Ty.mem _, CSubring.Ty.mem _, ?_⟩
  simp [k, hf, ← mul_assoc, mul_add, add_mul, mul_sub, sub_mul, j, assoc i]

theorem exists_conj {e : Const L} (l : entire L ≤ R) (m : p ∈ R) (i : p * p = p) (j : e * e = e) (r : ‖e‖ = ‖p‖) :
    ∃ u : Lˣ, ↑u ∈ R ∧ ↑u⁻¹ ∈ R ∧ u * p * ↑u⁻¹ = e := by
  obtain ⟨q, k, d, -⟩ := exists_image (resolves_entire L) p
  have I := idem_image k d
  obtain ⟨γ, -, u, m₁, m₂, A, B⟩ := exists_unit q.mem I j (r.trans (rank_image k d).symm)
  have c : p * q = q := by obtain ⟨y, d⟩ := d; rw [d, ← mul_assoc, i]
  have := l q.mem
  let w : Lˣ := .mkOfMulEqOne (1 + p - q) (1 - p + q) (by linear_combination (norm := noncomm_ring) k + c - i - I)
  refine ⟨u * w, mul_mem (l m₁) (by change 1 + p - q ∈ R; member), mul_mem (by change 1 - p + q ∈ R; member) (l m₂), (Units.mul_inv_eq_iff_eq_mul _).2 ?_⟩
  simp only [Units.val_mul, w, Units.val_mkOfMulEqOne]; linear_combination (norm := noncomm_ring) (A - B) * (1 + p - q) + u * (i - k - k + I)

theorem exists_row (a b : L) : ∃ (α β : Const L) (x y : Entire L), a = (a * α + b * β) * x ∧ b = (a * α + b * β) * y ∧ (x * α + y * β : L) = 1 := by
  obtain ⟨δ, h⟩ := (CField.serves L).exists_generic (toFinite {a, b}).countable
  obtain ⟨c, e⟩ : a + b * δ ∣ b := h.row.2
  obtain ⟨ε, m, ρ, n, r⟩ := resolves_entire L c
  lift ε to Const L using m
  have k : (b - (a + b * δ) * ε) * ρ = a + b * δ := by linear_combination (norm := noncomm_ring) e * ρ + (a + b * δ) * r
  refine ⟨-ε, 1 - δ * ε, .mk (ρ - (1 + ρ * ε) * δ) (by member), .mk (1 + ρ * ε) (by member), ?_, ?_, ?_⟩ <;> dsimp
  · linear_combination (norm := noncomm_ring) k * (ε * δ - 1 : L)
  · linear_combination (norm := noncomm_ring) -k * (ε : L)
  · noncomm_ring

theorem exists_column {ι : Type} [Fintype ι] (a : ι → L) (S : Finset ι) : ∃ c : ι → Const L, ∀ j ∈ S, ∃ x ∈ entire L, a j = x * ∑ i, c i * a i := by
  classical induction S using Finset.induction with
  | empty => simp
  | insert j S _ h =>
    obtain ⟨c, h⟩ := h
    generalize hd : ∑ i, (c i : L) * a i = d at h
    obtain ⟨δ, g⟩ := (CField.serves L).exists_generic (toFinite {d, a j}).countable
    obtain ⟨-, y, -, e : _ = y * (d + δ * a j)⟩ := g.column
    obtain ⟨ε, m, ρ, n, r⟩ := resolves_entire L y
    lift ε to Const L using m
    have k : ρ * (a j - ε * (d + δ * a j)) = d + δ * a j := by linear_combination (norm := noncomm_ring) ρ * e + mul_eq_one_symm r * (d + δ * a j)
    use fun i => (if i = j then 1 - ε * δ else 0) - ε * c i
    rw [show ∑ _, _ = (1 - ε * δ) * a j - ε * d by simp [sub_mul, apply_ite Const.val, ← hd, Finset.mul_sum, mul_assoc], Finset.forall_mem_insert]
    refine ⟨⟨1 + ε * ρ, by member, by linear_combination (norm := noncomm_ring) -(ε : L) * k⟩, fun i m => ?_⟩
    obtain ⟨x, m, e⟩ := h i m
    exact ⟨x * (ρ - δ * (1 + ε * ρ)), by member, by linear_combination (norm := noncomm_ring) e + x * (δ * ε - 1) * k⟩

end Special.Place

theorem exists_entire_idem (a : L) : ∃ p ∈ entire L, p * a = a ∧ a ∣ p ∧ ∃ e ∈ consts L, p * e = p ∧ e * p = e := by
  obtain ⟨q, k, d, -⟩ := exists_image (resolves_entire L) a
  obtain ⟨e, j, r⟩ := exists_const_idem (Const L) (q : L)
  obtain ⟨γ, w, u, _, _, A, B⟩ := exists_unit q.mem (idem_image k d) j r
  obtain ⟨δ, i⟩ := w.exists_right_inv
  replace i : (γ : L) * δ = 1 := mod_cast i
  replace j : (e : L) * e = e := mod_cast j
  have c : ↑u⁻¹ * (e : L) = q * ↑u⁻¹ := by rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, A, ← B]; simp
  refine ⟨↑u⁻¹ * e * γ, by member, ?_, d.trans (by simp [c, mul_assoc]), δ * e * γ, (δ * e * γ).mem, ?_, ?_⟩
  · rw [← k, ← mul_assoc, assoc' A.symm]; simp
  · simp [← mul_assoc, assoc i, assoc j]
  · simp [c, ← mul_assoc, assoc' B.symm]

theorem exists_entire_matrix {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix ι κ L) :
    ∃ p : Matrix ι ι L, (∀ i j, p i j ∈ entire L) ∧ p * a = a ∧ ∃ b : Matrix κ ι L, p = a * b := by
  classical
  suffices ∀ S : Finset κ, ∃ b : Matrix κ ι L, (∀ i j, (a * b) i j ∈ entire L) ∧ ∀ j ∈ S, ∀ i, ((1 - a * b : Matrix ι ι L) * a) i j = 0 by
    obtain ⟨b, m, e⟩ := this .univ
    exact ⟨_, m, Matrix.ext fun i j => .symm (by simpa [Matrix.sub_mul, sub_eq_zero] using e j (by simp) i), b, rfl⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert j S _ h =>
    obtain ⟨b, m, h⟩ := h
    have n (i k) : (1 - a * b : Matrix ι ι L) i k ∈ entire L := sub_mem (by rw [Matrix.one_apply]; split <;> member) (m i k)
    generalize hr : 1 - a * b = r at h n
    obtain ⟨c, k⟩ := exists_column ((r * a) · j) .univ
    generalize hd : ∑ i, (c i : L) * (r * a) i j = d at k
    choose x o k using fun i => k i (Finset.mem_univ i)
    obtain ⟨q, e, ⟨y, f⟩, -⟩ := exists_image (resolves_entire L) d
    obtain ⟨t, ht⟩ : ∃ t : Matrix κ ι L, ∀ i l, (r * a * t) i l = x i * q * c l :=
      ⟨.of fun i l => if i = j then y * c l else 0, fun i l => by rw [Matrix.mul_apply]; simp [k, f, mul_assoc]⟩
    use b + (1 - b * a) * t * r
    rw [show a * (b + (1 - b * a) * t * r) = a * b + r * a * t * r by
      nth_rw 2 [← hr]; simp [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]]
    refine ⟨fun i l => add_mem (m i l) (sum_mem fun s _ => mul_mem (by have := o i; simp only [ht]; member) (n s l)), fun l m i => ?_⟩
    rw [← sub_sub, hr, Matrix.sub_mul, Matrix.mul_assoc _ r, Matrix.sub_apply, Matrix.mul_apply (M := r * a * t)]
    obtain rfl | m := Finset.mem_insert.1 m
    · simp only [ht, mul_assoc, ← Finset.mul_sum, hd, e]; rw [k, sub_self]
    · simp [h l m]

theorem exists_entire_row {ι : Type} [Fintype ι] (a : ι → L) : ∃ c : ι → Const L, ∀ j, ∃ x ∈ entire L, a j = (∑ i, a i * c i) * x := by
  suffices ∀ S : Finset ι, ∃ c : ι → Const L, ∀ j ∈ S, ∃ x ∈ entire L, a j = (∑ i, a i * c i) * x by simpa using this .univ
  intro S
  classical induction S using Finset.induction with
  | empty => simp
  | insert j S _ h =>
    obtain ⟨c, h⟩ := h
    generalize hd : ∑ i, a i * c i = d at h
    obtain ⟨α, β, x, y, A, B, -⟩ := exists_row d (a j)
    use fun i => c i * α + if i = j then β else 0
    rw [show ∑ _, _ = d * α + a j * β by simp [mul_add, apply_ite Const.val, ← hd, Finset.sum_mul, mul_assoc, Finset.sum_add_distrib],
      Finset.forall_mem_insert]
    exact ⟨⟨y, y.mem, B⟩, fun i m => let ⟨w, m, e⟩ := h i m; ⟨x * w, by member, by rw [← mul_assoc, ← A, e]⟩⟩

theorem eventually_entire_row (a b : L) : ∀ᶠ γ : Const L in generic (Const.incl L).toNHom, ∃ x ∈ entire L, b = (a + b * γ) * x := by
  obtain ⟨α, β, x, y, A, B, C⟩ := exists_row a b
  generalize a * α + b * β = d at A B
  filter_upwards [eventually_generic ((toFinite {x, y}).image (entire L).incl).countable] with γ h
  obtain ⟨u, k⟩ := IsUnit.exists_right_inv (a := x + y * (entire L).ofConst γ) <| Entire.isUnit_iff.2 fun τ => by
    obtain ⟨E, _, φ, rfl⟩ := τ.exists_eq_type
    obtain ⟨p, q⟩ := (image_pair φ x y ▸ (IsGeneric.of_map (c := (entire L).ofConst) (φ := (entire L).incl) (fun _ _ => CSubring.Ty.ext) h).map φ).row
    have : x * (entire L).ofConst α + y * (entire L).ofConst β = 1 := CSubring.Ty.ext C
    suffices φ _ ∣ 1 from isUnit_iff_rank.1 (.of_mul_eq_one _ this.choose_spec.symm)
    rw [← map_one φ, ← this]; simpa using (p.mul_right _).add (q.mul_right _)
  replace k : (x + y * γ : L) * u = 1 := congrArg CSubring.Ty.val k
  exact ⟨u * y, by member, by rw [A, B]; linear_combination (norm := noncomm_ring) -d * k * (y : L)⟩

theorem CSubring.exists_conj (l : entire L ≤ R) (h : p ∈ R) (i : p * p = p) : ∃ u : Lˣ, ↑u ∈ R ∧ ↑u⁻¹ ∈ R ∧ u * p * ↑u⁻¹ ∈ consts L :=
  let ⟨e, j, r⟩ := exists_const_idem (Const L) p
  let ⟨u, m, n, k⟩ := Special.Place.exists_conj l h i j r
  ⟨u, m, n, k ▸ e.mem⟩

end QuaternionForms
