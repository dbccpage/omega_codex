import Gln.GaussianModel.QuaternionForms.Rings.Action.Basic

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function

variable {A A' B D Z κ R R' : Type} [Ring A] [Ring A'] [Ring B] [Ring D] [Ring Z] [MulSemiringAction 𝔖 A] [MulSemiringAction 𝔖 A']
  [MulSemiringAction 𝔖 B] [MulSemiringAction 𝔖 D] [MulSemiringAction 𝔖 Z] [NRing R] [NRing R']
  {α γ δ : Type*} [MulAction 𝔖 α] [MulAction 𝔖 γ] [MulAction 𝔖 δ] {x : α} {z : γ} {w : δ}

namespace Act
variable {ρ ρ' τ : Act A B} {I J : RIdeal B} {e : B}

theorem exists_shift {f : Frame} (h : f ⫫ z) : ∃ (p : Frame) (j : Site ↪ Site), p ⫫ z ∧ range f ⊆ range p ∧ (∀ s, j s ∉ range f) ∧
    (∀ s ∉ range p, j s = s) ∧ ∀ g : 𝔖, (∀ s ∈ range p, g s = s) → ∀ s, j (g s) = g (j s) := by
  classical
  obtain ⟨g, e, d⟩ := h.exists_away f
  obtain ⟨p, rfl, k⟩ := Frame.exists_parts d.symm
  have u (n) : p.snd n ∈ range p := ⟨_, rfl⟩
  have t (n) : p.fst n ∈ range p := ⟨_, rfl⟩
  obtain ⟨j, a, b⟩ : ∃ j : Site → Site, (∀ n, j (p n) = p.snd n) ∧ ∀ s ∉ range p, j s = s :=
    ⟨extend p p.snd id, p.injective.extend_apply _ _, extend_apply' _ _⟩
  have i := p.snd.injective
  have d := Frame.apart_frame.1 p.fst_apart_snd
  refine ⟨p, ⟨j, fun s t => ?_⟩, Frame.apart_of_parts h (k ▸ e ▸ h.smul g), range_subset_iff.2 t, fun s => ?_, b, fun g f s => ?_⟩
  · by_cases s ∈ range p <;> by_cases t ∈ range p <;> grind
  · change j s ∉ _; by_cases s ∈ range p <;> grind
  change j _ = g (j _)
  by_cases m : s ∈ range p
  · rw [f s m]; obtain ⟨n, rfl⟩ := m; rw [a, f _ (u n)]
  · rw [b s m, b (g s) fun h => m (g.injective (f _ h) ▸ h)]

theorem exists_of_partial [Nominal A] (F : A → B) (h : w ⫫ z) (smul : ∀ g : 𝔖, g • w = w → ∀ a, a ⫫ w → F (g • a) = g • F a)
    (add : ∀ a b, a ⫫ w → b ⫫ w → F (a + b) = F a + F b) (mul : ∀ a b, a ⫫ w → b ⫫ w → F (a * b) = F a * F b) :
    ∃ τ : Act A B, τ ⫫ z ∧ τ 1 = F 1 ∧ (∀ a, a ⫫ w → a ⫫ τ → τ a = F a) ∧ ∀ a, ∃ g : 𝔖, g • a ⫫ w ∧ τ a = F (g • a) := by
  obtain ⟨f, h, l⟩ := h.exists_frame
  obtain ⟨p, j, h, s, off, fix, c⟩ := exists_shift h
  have m (a : A) : moveHom j a ⫫ w := l.of_frame (apart_frame_iff.2 ((lies_move j (Nominal.lies a)).mono (image_subset_iff.2 fun s _ => off s)))
  have e (g : 𝔖) (k : ∀ s ∈ range p, g s = s) (a) : F (moveHom j (g • a)) = g • F (moveHom j a) := by
    rw [← smul g ((l.mono s).fixed k) _ (m a)]; exact congrArg F (move_smul j (c g k) a)
  obtain ⟨τ, t⟩ : ∃ τ : Act A B, ∀ a, τ a = F (moveHom j a) :=
    ⟨of p (fun a => F (moveHom j a)) (fun a b => by rw [map_add, add _ _ (m a) (m b)]) (fun a b => by rw [map_mul, mul _ _ (m a) (m b)])
      fun g k => e g (forall_mem_range.2 (Frame.smul_eq_iff.1 k)), fun _ => rfl⟩
  refine ⟨τ, h.of fun g k => smul_eq_iff.2 fun a => ?_, by rw [t, _root_.map_one], fun a u v => ?_, fun a => ⟨_, m a, t a⟩⟩
  · rw [t, t, e g (forall_mem_range.2 (Frame.smul_eq_iff.1 k))]
  obtain ⟨g, k, d⟩ := (apart_prod.2 ⟨u, v⟩).exists_away p
  simp only [Prod.smul_mk, Prod.mk.injEq, smul_eq_iff] at k
  simpa [move_eq_self j (apart_frame_iff.1 d) fix, k.2, smul g k.1 a u] using t (g • a)

theorem exists_corner [Nominal A] (k : ρ ⫫ z) (l : e ⫫ z)
    (h : ∀ a b, a ⫫ (ρ, e) → b ⫫ (ρ, e) → e * (ρ a * ρ b) * e = e * ρ a * e * (e * ρ b * e)) : ∃ τ : Act A B, τ ⫫ z ∧ τ.IsCorner ρ e := by
  obtain ⟨τ, a, -, t, -⟩ := exists_of_partial (fun a => e * ρ a * e) (k.prod l)
    (by simp +contextual [smul_eq_iff]) (by simp [mul_add, add_mul]) (by simpa only [map_mul] using h)
  exact ⟨τ, a, fun a p _ _ => t a (by apart) p⟩

theorem Preserves.exists_sub [Nominal A] (h : ρ.Preserves (img e)) (i : e * e = e) (k : ρ ⫫ z) (l : e ⫫ z) :
    ∃ τ : Act A B, τ ⫫ z ∧ τ.IsCorner ρ e := exists_corner k l fun a b _ q => by
  have q := h.mul_idem i (a := b) (by apart!) (by apart!)
  linear_combination (norm := noncomm_ring) -(e * ρ a * q) - e * ρ a * i * (ρ b * e)

theorem Preserves.exists_quotient [Nominal A] (h : ρ.Preserves (img e)) (i : e * e = e) (k : ρ ⫫ z) (l : e ⫫ z) :
    ∃ τ : Act A B, τ ⫫ z ∧ τ.IsCorner ρ (1 - e) := exists_corner k (by obtain ⟨f, m, n⟩ := l.symm.exists_frame; exact n.of_frame (by apart)) fun a b p _ => by
  have p := h.mul_idem i (a := a) (by apart!) (by rw [← sub_sub_cancel 1 e]; generalize 1 - e = f at p; apart!)
  linear_combination (norm := noncomm_ring) -(p * (ρ b * (1 - e))) - (1 - e) * ρ a * i * (ρ b * (1 - e))

theorem exists_packed [Nominal A] [Fintype κ] [DecidableEq κ] (ρ : Act A (Matrix κ κ R)) {u : κ → κ → R}
    (m : ∀ i j k l, u i j * u k l = if j = k then u i l else 0) (h : u ⫫ ρ) (k : ρ ⫫ z) (l : u ⫫ z) :
    ∃ τ : Act A R, τ ⫫ z ∧ ∀ a, a ⫫ τ → a ⫫ ρ → a ⫫ u → τ a = ∑ i, ∑ j, u i j * ρ a i j := by
  obtain ⟨τ, a, -, t, -⟩ := exists_of_partial (fun a => ∑ i, ∑ j, u i j * ρ a i j) (k.prod l)
    (by simp +contextual [smul_eq_iff, funext_iff, Finset.smul_sum]) (by simp [mul_add, Finset.sum_add_distrib]) fun a b p _ => by
      have c (i j k l) : Commute (ρ a i j) (u k l) := ((((show ρ a ⫫ u by apart!).entry i j).symm.apply k).apply l).symm.comm
      simp only [Finset.sum_mul]
      simp only [map_mul, Matrix.mul_apply, Finset.mul_sum, (c _ _ _ _).mul_mul_mul_comm, m]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]; simp
  exact ⟨τ, a, fun a p _ _ => t a (by apart) p⟩

theorem exists_pieces {k : Type} [OpField k] {d : k} {n : ℕ} (i : d * d = d) (r : n * ‖d‖ = 1) (h : d ⫫ z) :
    ∃ x y : Fin n → k, ((∀ i j, y i * x j = if i = j then d else 0) ∧ ∑ i, x i * y i = 1 ∧ ∀ i, d * y i = y i) ∧ (x, y) ⫫ z := by
  have : NeZero n := ⟨by rintro rfl; simp at r⟩
  obtain ⟨E, m, s, e⟩ := exists_matrix_units k (Fin n)
  obtain ⟨a, b, ab, ba, -, af, -⟩ := exists_equivalent (f := E 0 0) i (by simp [m]) (by simpa [e] using eq_inv_of_mul_eq_one_right r)
  obtain ⟨⟨x, y⟩, ⟨p, q⟩, h⟩ := h.exists_fresh (P := fun x : (Fin n → k) × (Fin n → k) => (∀ i j, x.2 i * x.1 j = if i = j then d else 0) ∧ ∑ i, x.1 i * x.2 i = 1)
    ⟨(fun i => E i 0 * b, fun i => a * E 0 i), fun i j => by
      rw [← mul_assoc, mul_assoc a, m]; split <;> simp [af, ab], .trans (Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, mul_assoc _ b, ba]; simp [m]) s⟩
    fun g e x p => ⟨fun i j => by simpa [e] using congrArg (g • ·) (p.1 i j), by simpa [Finset.smul_sum] using congrArg (g • ·) p.2⟩
  exact ⟨x, y, ⟨p, q, fun i => by simpa [Finset.mul_sum, ← mul_assoc, p] using congrArg (y i * ·) q⟩, h⟩

theorem exists_unital [Nominal A] {k : Type} [OpField k] (c : k →ᵣ R) (ρ : Act A R) {e : k} (i : e * e = e) (n : e ≠ 0) (o : ρ 1 = c e)
    (h : ρ ⫫ z) (l : e ⫫ z) : ∃ (τ : Act A R) (q u u' : k), τ.Unital ∧ (τ, q, u, u') ⫫ z ∧ q ⫫ τ ∧ q * q = q ∧ ‖q‖ = ‖e‖ ∧ u * u' = q ∧ u' * u = e ∧
      ∀ a, a ⫫ (ρ, τ, q, u, u') → c q * τ a = c u * ρ a * c u' := by
  obtain ⟨f, hf, lf⟩ := (h.prod l).symm.exists_frame
  have pos := norm_pos_iff.2 n
  obtain ⟨n, big⟩ := exists_nat_ge (1 / ‖e‖)
  rw [div_le_iff₀ pos] at big
  obtain ⟨p, ⟨ip, rp⟩, hp⟩ := (apart_unit (z := (ρ, e, f))).symm.exists_fresh (exists_idempotent k (r := (n * ‖e‖)⁻¹) (by positivity) (inv_le_one_of_one_le₀ big))
    fun g _ p h => ⟨by rw [← smul_mul', h.1], by simp [h.2]⟩
  have pe : p ⫫ e := by apart!
  have rn : n * (‖p‖ * ‖e‖) = 1 := by rw [rp, mul_left_comm, inv_mul_cancel₀ (by linarith)]
  obtain ⟨x, y, ⟨yx, xy, dy⟩, hx⟩ := exists_pieces (z := f) (n := n) (IsIdempotentElem.mul_of_commute pe.comm ip i) (by rwa [pe.rank_mul]) (by apart!)
  have py (i) : p * y i = y i := by rw [← dy, ← mul_assoc, ← mul_assoc, ip]
  have key {x y x' y' : Fin n → k} {d} (m : ∀ i j, y i * x' j = if i = j then d else 0) (a b : R) :
      (∑ i, c (x i) * a * c (y i)) * ∑ i, c (x' i) * b * c (y' i) = ∑ i, c (x i) * (a * c d * b) * c (y' i) := by
    have m (i j r) : r * c (y i) * c (x' j) = if i = j then r * c d else 0 := by rw [mul_assoc, ← map_mul, m]; split <;> simp
    simp [Finset.sum_mul_sum, ← mul_assoc, m]
  obtain ⟨τ, hτ, one, t, -⟩ := exists_of_partial (fun a => ∑ i, c (x i) * ρ a * c (y i)) (show (ρ, p, x, y) ⫫ f by apart!)
    (by simp +contextual [smul_eq_iff, funext_iff, Finset.smul_sum, ← map_smul]) (by simp [mul_add, add_mul, Finset.sum_add_distrib]) fun a b _ _ => by
      rw [key yx, pe.comm.eq, map_mul c, ← o, ← mul_assoc, apply_mul_one, (show c p ⫫ ρ b by apart!).comm.right_comm]
      simp only [mul_assoc, ← map_mul c, py, map_mul ρ]
  obtain ⟨q, ⟨iq, rq⟩, hq⟩ := (apart_unit (z := (ρ, e, f, p, τ, x))).symm.exists_fresh (P := fun q : k => q * q = q ∧ ‖q‖ = ‖e‖) ⟨e, i, rfl⟩
    fun g _ p h => ⟨by rw [← smul_mul', h.1], by simp [h.2]⟩
  have pq : p ⫫ q := by apart!
  obtain ⟨x', y', ⟨yx', xy', dy'⟩, hx'⟩ := exists_pieces (z := (ρ, e, f)) (n := n) (IsIdempotentElem.mul_of_commute pq.comm ip iq) (by rwa [pq.rank_mul, rq]) (by apart!)
  have py' (i) : p * y' i = y' i := by rw [← dy', ← mul_assoc, ← mul_assoc, ip]
  have ey (j) : e * y j = y j := by rw [← dy, pe.comm.eq, ← mul_assoc, ← mul_assoc, i]
  have qx (i) : Commute q (x i) := ((show x ⫫ q by apart!).apply i).symm.comm
  refine ⟨τ, q, ∑ i, x i * y' i, ∑ i, x' i * y i, ⟨?_⟩, lf.of_frame ?_, by apart!, iq, rq, ?_, ?_, fun a ha => ?_⟩
  · simp only [one, o, mul_assoc, ← map_mul, ey, ← map_sum, xy, _root_.map_one]
  · exact hτ.prod (.prod (by apart!) (.prod (sum_apart fun i _ => mul_apart (.apply (by apart!) i) (.apply (by apart!) i))
      (sum_apart fun i _ => mul_apart (.apply (by apart!) i) (.apply (by apart!) i))))
  · have m (i j) : x i * y' i * (x' j * y j) = if i = j then q * (x i * y j) else 0 := by
      rw [mul_assoc, ← mul_assoc (y' i), yx', pq.comm.eq]; split <;> simp [mul_assoc, py, (qx i).left_comm]
    simp only [Finset.sum_mul_sum, m]; simp [← Finset.mul_sum, xy]
  · have m (i j) : x' i * y i * (x j * y' j) = if i = j then e * (x' i * y' j) else 0 := by
      rw [mul_assoc, ← mul_assoc (y i), yx, pe.comm.eq]; split <;> simp [mul_assoc, py', ((show x' ⫫ e by apart!).apply i).comm.left_comm]
    simp only [Finset.sum_mul_sum, m]; simp [← Finset.mul_sum, xy']
  refine ha.wlog (P := fun a => c q * τ a = c _ * ρ a * c _) (p, x, y, y') (fun g k r => ?_) fun a _ _ => ?_
  · simp only [Prod.smul_mk, Prod.mk.injEq, smul_eq_iff] at k
    apply MulAction.injective g; simpa only [smul_mul', ← map_smul c, k] using r
  have m (i) : Commute (c (y' i)) (ρ a) := (c.apart ((show y' ⫫ ρ a by apart!).apply i)).comm
  have := key (x := x) (y' := y) yx' (ρ a) 1
  simp only [mul_one, ← (m _).right_comm, ← Finset.sum_mul, ← map_mul c, ← map_sum] at this
  rw [this, t a (by apart!) (by apart!), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, ← map_mul c, pq.comm.eq, py]
  rw [((qx i).map c).left_comm, (show c q ⫫ ρ a by apart!).comm.left_comm, map_mul]

end Act

namespace IsBasisMod
variable [Fintype κ] {C : B →+* Z} {I : RIdeal Z} {e : κ → B} {ι : κ → Z}

theorem exists_act [Nominal A] [DecidableEq κ] (h : IsBasisMod C I e ι) (c : ∀ (g : 𝔖) b, g • C b = C (g • b)) {ρ : Act A Z} (p : ρ.Preserves I)
    (k : (ρ, I, e, ι) ⫫ z) : ∃ τ : Act A (Matrix κ κ B), τ ⫫ z ∧ τ 1 = h.matrix (ρ 1) ∧ ∀ a, a ⫫ (ρ, I, e, ι) → a ⫫ τ → τ a = h.matrix (ρ a) := by
  obtain ⟨τ, a, o, t, -⟩ := Act.exists_of_partial (fun a => h.matrix (ρ a)) k
    (fun g k a _ => by rw [h.smul_matrix c (congrArg (·.2) k), Act.smul_eq_iff.1 (congrArg (·.1) k)]) (by simp)
    fun a b _ _ => by rw [map_mul, h.matrix_mul (p (by apart!) (by apart!))]
  exact ⟨τ, a, o, t⟩

theorem exists_act₁ [Nominal A] [Unique κ] (h : IsBasisMod C I e ι) (c : ∀ (g : 𝔖) b, g • C b = C (g • b)) {ρ : Act A Z} (p : ρ.Preserves I)
    (k : (ρ, I, e, ι) ⫫ z) : ∃ τ : Act A B, τ ⫫ z ∧ τ 1 = h.matrix (ρ 1) default default ∧
      ∀ a, a ⫫ (ρ, I, e, ι) → a ⫫ τ → τ a = h.matrix (ρ a) default default := by
  obtain ⟨τ, a, o, t, -⟩ := Act.exists_of_partial (fun a => h.matrix (ρ a) default default) k
    (fun g k a _ => by rw [Act.smul_eq_iff.1 (congrArg (·.1) k), ← h.smul_matrix c (congrArg (·.2) k)]; rfl) (by simp)
    fun a b _ _ => by rw [map_mul, h.matrix_mul (p (by apart!) (by apart!))]; simp [Matrix.mul_apply]
  exact ⟨τ, a, o, t⟩

end IsBasisMod
end QuaternionForms
