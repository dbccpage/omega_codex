import Gln.GaussianModel.QuaternionForms.Stepanov.Jets
import Gln.GaussianModel.QuaternionForms.Disc.Equation.Theorems

noncomputable section
namespace QuaternionForms.Stepanov
open GaussianFoundations.Laurent Set Function
open PowerSeries (C)
open scoped ENNReal PowerSeries Pointwise
set_option linter.unusedSectionVars false

variable {F E D : Type} [VField F] [VComplete F] [VField E] [VComplete E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  {S : Scaling F D} (Δ : Disc S) {e : Const F →ᵣ 𝒪 E} {x y : Point e} {B B' P Q W : Profile D} {s ρ : ℝ} {m : ℕ} {z : ℕ → Point e}

variable (e) in
theorem exists_equation (h : B ⋐ B') : ∃ f : Point e → (𝒪 E)⟦X⟧, ∀ x, f x ∈ Δ.ker B x ∧ (∀ A, Δ.ker (A + B') x ≤ f x • Δ.ker A x) ∧
    ∀ P y, f x ∈ RIdeal.stab (Δ.ker P (y : Point e)) := by
  obtain ⟨a, -, h⟩ := Δ.exists_eqn h ()
  obtain ⟨k, l⟩ := exists_frame Δ.frames
  obtain ⟨g, q⟩ := exists_fresh_eq k 0 a
  have h := q ▸ PreDisc.isEqn_smul.2 h
  have p := l.of_frame (fresh_apart k 0 a)
  refine ⟨fun x => x.hom.series (Δ.pair (fresh k 0 a)), fun x => ⟨h.1.mem_ker p x, fun A => (RIdeal.push_le _).2 fun f m => ?_, fun P y => ?_⟩⟩
  · obtain ⟨f, n, rfl⟩ := RIdeal.mem_smul.1 (Δ.K_le_smul h.2 p A m)
    rw [map_mul]; exact RIdeal.mul_mem_smul _ (RIdeal.mem_push _ n)
  have this (i b) : x.hom.series (Δ.pair (fresh k 0 (ConfigurationRing.var F i b))) ∈ RIdeal.stab (Δ.ker P y) := by
    have p := l.of_frame (fresh_apart k 0 b)
    have q := (p.symm.apply 0).symm
    rw [show fresh k 0 (ConfigurationRing.var F i b) = ConfigurationRing.var F i (fresh k 0 b) by simp]
    match i with
    | 0 => rw [Δ.pair_fst q]; simpa [ SeriesSpace.actOver_apply] using Δ.actOver_mem_stab y (Δ.apart_frame p)
    | 1 =>
      obtain ⟨f, _, _, _, l, i, -⟩ := (Δ.isKernel P).exists_division
      rw [Δ.pair_snd q, PreDisc.ker, ← i, RIdeal.push_img]
      exact (x.hom.series.apart (Series.C_apart₁ (y.hom.series.apart ((lies_prod.1 l).1.of_frame q).symm).symm)).comm.mem_stab
  exact RTensor.mem (c := fun _ : Fin 2 => 𝒪.ofConst F)
    (Q := (RIdeal.stab (Δ.ker P y)).comap (x.hom.series.toRingHom.comp (Δ.pair.toRingHom.comp (moveHom (copySites k 0)))))
    (fun b => show x.hom.series (Δ.pair (fresh k 0 (ConfigurationRing.base F _ b))) ∈ _ by simpa using this 0 (𝒪.ofConst F b)) this a

theorem exists_near (h : P.mass < Q.mass) (d : x.depth ≠ 0) (d' : y.depth ≠ 0) : ∃ ε > 0, Δ.ker Q y ≤ Δ.ker P x ⊔ deep ε := by
  obtain ⟨P', p, h⟩ := P.exists_mass_outside h
  obtain ⟨Q', q, h⟩ := Q.exists_mass_inside h
  obtain ⟨β, n, p, q⟩ := ((Profile.thin_ne_zero 1).and (p.thin_right.and q.thin_right)).exists
  obtain ⟨ε, -, z, l⟩ := ENNReal.lt_iff_exists_real_btwn.1
    (show 0 < min (Δ.G β x (Δ.residue.origin e)) (Δ.G β (Δ.residue.origin e) y) by
      simp [Δ.G_origin_right, Δ.G_origin_left, n, pos_iff_ne_zero.2 d, pos_iff_ne_zero.2 d'])
  refine ⟨ε, ENNReal.ofReal_pos.1 z, (Δ.covering q.fits (lt_min_iff.1 l).2.le).trans (sup_le (le_trans ?_ (Δ.covering p.fits (lt_min_iff.1 l).1.le)) le_sup_right)⟩
  rw [Δ.ker_origin, Δ.ker_origin]; exact RIdeal.push_mono _ (Δ.order_anti h.le)

variable (h : B ⋐ B') (d : ∀ i < m, (z i).depth ≠ 0) (pρ : 0 ≤ ρ) (g : ∀ i < m, ∀ j < i, Δ.G (B.adj.conv B') (z i) (z j) ≤ .ofReal ρ)
include h d pρ g

theorem exists_product {k : ℕ} (l : k ≤ m) : ∃ f, (∀ j < k, f ∈ Δ.ker B (z j)) ∧ (∀ i < m, k ≤ i → SLen ⊤ (Δ.ker B (z i) ⊔ img f) ≤ k * .ofReal ρ) ∧
    ∀ (Q : Profile D) (y : Point e), y.depth ≠ 0 → k * B'.mass < Q.mass → ∃ ε > 0, Δ.ker Q y ≤ img f ⊔ deep ε := by
  obtain ⟨a, p⟩ := exists_equation Δ e h
  induction k with
  | zero => exact ⟨1, by simp, by simp, fun _ _ _ _ => ⟨1, by simp⟩⟩
  | succ k ih =>
    obtain ⟨f, u, v, w⟩ := ih (by omega)
    obtain ⟨p, q, r⟩ := p (z k)
    refine ⟨a (z k) * f, Nat.forall_lt_succ_right.2 ⟨fun j o => r _ _ _ (u j o), RIdeal.mul_mem p _⟩, fun i o t => ?_, fun Q y t o => ?_⟩
    · rw [Nat.cast_succ, add_one_mul, add_comm]
      refine (SLen.triangle _ (Δ.ker B (z i) ⊔ img (a (z k))) _).trans (add_le_add ?_ ?_)
      · refine le_trans ?_ ((Δ.len_crossing (d i o) (d k l)).trans_le (g i o k t))
        gcongr; simpa only [zero_add, Δ.ker_zero, ← img_one, smul_img, mul_one] using q 0
      · refine (SLen.sup_le_add ..).trans ?_
        rw [SLen.eq_zero le_sup_left, zero_add]
        refine le_trans (SLen.mono ?_ ?_) ((SLen.smul_le (a (z k)) _ _).trans (v i o (by omega)))
        · rw [← img_one, smul_img, mul_one]
        · rw [Submodule.smul_sup', smul_img]; exact sup_le_sup_right (RIdeal.smul_le.2 (r _ _)) _
    obtain ⟨c, i, j⟩ := exists_between (show k * B'.mass < Q.mass - B'.mass by push_cast at o; linarith)
    obtain ⟨A, rfl⟩ : ∃ A : Profile D, A.mass = c := by
      have := B'.mass_nonneg
      have p : 0 < c := lt_of_le_of_lt (by positivity) i
      have q : 0 < Q.mass := by linarith
      exact ⟨(c / Q.mass) • Q, by rw [Profile.mass_smul, max_eq_left (by positivity)]; field_simp⟩
    obtain ⟨ε, pε, w⟩ := w A (z k) (d k l) i
    obtain ⟨δ, pδ, n⟩ := exists_near Δ (P := A + B') (Q := Q) (by simp; linarith) (d k l) t
    refine ⟨min ε δ, lt_min pε pδ, n.trans (sup_le ((q A).trans ((smul_mono_right _ w).trans ?_)) (le_sup_of_le_right (deep_anti (min_le_right ..))))⟩
    rw [Submodule.smul_sup', smul_img]
    exact sup_le_sup_left (RIdeal.smul_le.2 fun b m => deep_anti (by simp) (mul_mem_deep (s := 0) (by simp [deep_of_nonpos]) m)) _

theorem le_len_jets {k : ℕ} (l : k ≤ m) :
    k * (.ofReal s * .ofReal B.mass) ≤ SLen ⊤ (⨅ j < k, Δ.ker B (z j) ⊔ deep s) + .ofReal (k ^ 2 / 2) * .ofReal ρ := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨f, u, v, -⟩ := exists_product Δ h d pρ g (k := k) (by omega)
    have t := SLen.triangle ⊤ (Δ.ker B (z k) ⊔ img f) (Δ.ker B (z k) ⊔ deep s)
    have a := Δ.len_ker (s := s) (d k l) B.zero_le
    rw [Δ.ker_zero, Profile.mass_zero, sub_zero] at a
    have b : img f ≤ ⨅ j < k, Δ.ker B (z j) ⊔ deep s := le_iInf₂ fun j o => img_le.2 (Submodule.mem_sup_left (u j o))
    grw [a, v k l le_rfl, SLen.sup_le_add, SLen.eq_zero le_sup_left, zero_add, b] at t
    have c : .ofReal (k ^ 2 / 2) + k ≤ ENNReal.ofReal ((k + 1 : ℕ) ^ 2 / 2) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by positivity) (by positivity)]; gcongr; push_cast; linarith
    grw [← c, Nat.iInf_lt_succ, SLen.inf_right, top_inf_eq, Nat.cast_succ, add_one_mul, ih (by omega), t]
    exact le_of_eq (by ring)

theorem vandermonde (w : W.mass ≤ 1) (b : B.mass ≤ 1) (o : m * B'.mass < W.mass) (t : y.depth ≠ 0) (l : 𝒪 E) (A : 𝒪 E)
    (k : ∀ i < m, ∃ c, z i (jet Δ B) * y (jet Δ W) * l = c * A) :
    m * (.ofReal s * .ofReal B.mass) ≤ len (l : E) + poleAt s (A : E) + .ofReal (m ^ 2 / 2) * .ofReal ρ := by
  refine (le_len_jets Δ h d pρ g le_rfl).trans (add_le_add ?_ le_rfl)
  obtain ⟨f, u, -, n⟩ := exists_product Δ h d pρ g le_rfl
  obtain ⟨ε, pε, n⟩ := n W y t o
  obtain ⟨τ, i⟩ := exists_within E (half_lt_self pε)
  lift τ to 𝒪 E using le_v_of_le i.le (half_pos pε).le
  set J := ⨅ j < m, Δ.ker B (z j) ⊔ deep s
  let U := e.series (poly Δ) * C (y (jet Δ W))
  have this (a) (N : ℕ) : ∃ r b, a - U * C r - b * C (τ ^ N) ∈ img f := by
    induction N with
    | zero => exact ⟨0, a, by simp⟩
    | succ N ih =>
      obtain ⟨r, b, p⟩ := ih
      obtain ⟨q, m⟩ := span Δ w t b
      obtain ⟨c, m, c', m', e⟩ := Submodule.mem_sup.1 (n m)
      obtain ⟨c', rfl⟩ := exists_mul_C i m'
      rw [← jet_part Δ w y, mul_assoc, eq_sub_iff_add_eq] at e
      generalize _ * q = q at e
      refine ⟨r + q * τ ^ N, c', ?_⟩
      convert add_mem p (RIdeal.mul_mem m (C (τ ^ N))) using 1
      simp only [← e, U, pow_succ', map_add, map_mul]; noncomm_ring
  have onto (a) : ∃ r, a - U * C r ∈ J := by
    obtain ⟨N, p⟩ := exists_lt_nsmul (half_pos pε) s
    obtain ⟨r, b, m⟩ := this a N
    refine ⟨r, (le_iInf₂ fun j o => sup_le_sup_right (img_le.2 (u j o)) (deep s) : _ ≤ J) ?_⟩
    simpa only [sub_add_cancel] using Submodule.add_mem_sup m (C_mem_deep (f := b) (r := τ ^ N) (s := s) (le_v_of_le (le_v_pow i.le N) (by simpa using p.le)))
  have a : SLen ⊤ J ≤ Len ⊤ ((J.colon U).pull C) := by
    rw [← show img U ⊔ J = ⊤ from top_unique fun a _ => mem_img_sup.2 (let ⟨r, m⟩ := onto a; ⟨_, m⟩), SLen.sup_self, SLen.img_left]
    exact (Len.along_eq_pull le_top fun a _ => (onto (U * a)).imp fun r m => by rwa [RIdeal.mem_colon, mul_sub]).trans_le (Len.mono_left le_top)
  grw [a, Len.triangle ⊤ (img l), Len_top_img, ← Len_img_mulϖ, Len.img_left, Len.img_left]
  gcongr; intro r p
  simp only [RIdeal.mem_colon, RIdeal.mem_pull, J, Submodule.mem_iInf, U, mul_assoc, ← map_mul, mem_mulϖ_top] at p ⊢
  intro j o
  obtain ⟨c, k⟩ := k j o
  rw [mem_ker_sup Δ b (d j o), ← 𝒪.coe_mul, ← mul_assoc, ← mul_assoc, k, mul_assoc]
  exact p.trans (v_le_mul_left c.v_nonneg _)

end QuaternionForms.Stepanov
