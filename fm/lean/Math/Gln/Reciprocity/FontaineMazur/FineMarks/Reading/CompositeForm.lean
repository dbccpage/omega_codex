import Gln.Reciprocity.FontaineMazur.FineMarks.Reading.MarkedPlaces
import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.Main

noncomputable section

open Function Set Real Filter CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped BigOperators RealInnerProductSpace

namespace FontaineMazurTheory.Fine.HalfLevelBoxReading

section

open Scale

variable {I : Type*} {S : Scale I} {D A A' R : I → Type} [∀ i, AddCommGroup (D i)] [∀ i, AddCommGroup (A i)]
  [∀ i, Finite (A i)] [∀ i, AddCommGroup (A' i)] [∀ i, Finite (A' i)] [∀ i, AddCommGroup (R i)] [∀ i, Finite (R i)]
  [a : S.Moderate A] [S.Moderate A'] [r : S.Moderate R]

theorem exists_subgroupPointNoise_add_le {P : I → Points} {x : ∀ i, (P i).Point (A i)} {y} (θ : ∀ i, A i →+ R i)
    (h : S.Arrow (fun i => θ i) x y) : ∃ e, S.Small e ∧ ∀ i (β : (P i).Pairing) [β.IsLocal] (K L K' L'),
    K ⊓ L.comap (θ i) = K' → AddSubgroup.map (θ i) K ⊔ L = L' →
    β.pair ((P i).subgroupPointNoise K) (x i) + β.pair ((P i).subgroupPointNoise L) (y i) ≤
      β.pair ((P i).subgroupPointNoise K') (x i) + β.pair ((P i).subgroupPointNoise L') (y i) + e i := by
  refine ⟨_, h.short.mul_sqrt (a.bounded.add r.bounded), ?_⟩
  rintro i β _ K L _ _ rfl rfl
  have := (P i).shearDist_nonneg (θ i) (x i) (y i)
  grw [β.subgroupPointNoise_add_le (θ i), log_natCast_mono K.card_le_card_addGroup, log_natCast_mono L.card_le_card_addGroup]

theorem exists_pole_le_add [BoundedPrimes A] [BoundedPrimes A'] [BoundedPrimes R] {M : I → Model} {m : S.Marked M} {X Y Z}
    {j : ∀ i p, (M i).Place p → D i →+ A i} {j' : ∀ i p, (M i).Place p → D i →+ A' i}
    {u : ∀ i p, (M i).Place p → D i → D i} {g h : ∀ i p, (M i).Place p → D i → R i}
    (hX : m.IsLower X fun i p v => range fun a => (j i p v a, j' i p v (u i p v a)))
    (hY : m.IsLower Y fun i p v => range fun a => (j' i p v a, g i p v a))
    (hZ : m.IsLower Z fun i p v => range fun a => (j i p v a, h i p v a)) (inj : ∀ i p v, Injective (j i p v))
    (hu : ∀ c : m.Choice, S.IsAlmostHom fun i => u i _ (c.v i)) (hh : ∀ c : m.Choice, S.IsAlmostHom fun i => h i _ (c.v i))
    (close : ∀ c : m.Choice, S.Close (fun i a => g i _ (c.v i) (u i _ (c.v i) a)) fun i => h i _ (c.v i)) :
    ∃ e, S.Small e ∧ ∀ i (β : (M i).Pairing) [β.IsLocal], pole β (Z i) ≤ pole β (X i) + pole β (Y i) + e i := by
  obtain ⟨J, hJ⟩ := m.exists_isLower (fun i p v => range fun a => (j i p v a, j' i p v (u i p v a), h i p v a))
    fun c => ((isAlmostHom _).prod (((isAlmostHom _).comp (hu c)).prod (hh c))).isApprox_range
  obtain ⟨e₁, s₁, le₁⟩ := exists_subgroupPointNoise_add_le (fun i => (AddMonoidHom.id (A i)).prodMap (.snd (A' i) (R i)))
    (hJ.arrow hZ (isAlmostHom _) fun c => maps_range_range (fun _ a => a) .rfl)
  obtain ⟨e₂, s₂, le₂⟩ := exists_subgroupPointNoise_add_le (fun i => (AddMonoidHom.id (A i)).prodMap (.fst (A' i) (R i)))
    (hJ.arrow hX (isAlmostHom _) fun c => maps_range_range (fun _ a => a) .rfl)
  obtain ⟨e₃, s₃, le₃⟩ := exists_subgroupPointNoise_add_le (fun i => AddMonoidHom.snd (A i) (A' i × R i))
    (hJ.arrow hY (isAlmostHom _) fun c => maps_range_range (fun i => u i _ (c.v i)) (Close.rfl.prod (close c).symm))
  refine ⟨_, ((s₁.add s₂).add s₃).add ((hJ.mass_range fun i p _ v _ _ e => inj i p v (congrArg Prod.fst e)).add
    (hZ.mass_range fun i p _ v _ _ e => inj i p v (congrArg Prod.fst e))), fun i β _ => ?_⟩
  have h₁ := le₁ i β ⊤ (AddMonoidHom.fst _ _).ker (.prod ⊥ ⊤) ⊤ (by ext; simp [AddSubgroup.mem_prod])
    (top_unique fun x _ => AddSubgroup.mem_sup_left ⟨(x.1, 0, x.2), trivial, rfl⟩)
  have h₂ := le₂ i β (.prod ⊥ ⊤) ⊥ (.prod ⊥ (.prod ⊥ ⊤)) (AddMonoidHom.fst _ _).ker
    (by ext ⟨x, y, z⟩; simp [AddSubgroup.mem_prod]) (by ext ⟨x, y⟩; simp [AddSubgroup.mem_prod, eq_comm])
  have h₃ := le₃ i β (.prod ⊥ (.prod ⊥ ⊤)) ⊥ ⊥ (AddMonoidHom.fst _ _).ker
    (by ext ⟨x, y, z⟩; simp [AddSubgroup.mem_prod]; tauto) (by ext ⟨x, y⟩; simp [AddSubgroup.mem_prod])
  simp only [Points.subgroupPointNoise_ker, Points.subgroupPointNoise_top, Points.subgroupPointNoise_bot, β.zero_pair, β.neg_pair,
    AddMonoidHom.coe_fst] at h₁ h₂ h₃
  unfold pole
  linarith [le_abs_self ((M i).mass (J i) + m.total * log (Nat.card (D i))),
    neg_le_abs ((M i).mass (Z i) + m.total * log (Nat.card (D i)))]

end

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} (T : Member B W)

private theorem lower_graph {A : Case T → Type} [∀ c, AddCommGroup (A c)] [∀ c, Finite (A c)]
    (h : ∀ c : Case T, ℕ → Γ → B.Digits c.k → A c)
    (hom : ∀ (p : Case T → ℕ) (g : Case T → Γ), (Case.scale T).IsAlmostHom fun c => h c (p c) (g c)) :
    (fibrePointNoiseMarked (Case.scale T) (fun c => c) fun _ => le_rfl).IsLower (fun c => T.graph c.S c.k c.X (h c))
      fun c p v => range fun a => (B.along c.k (T.ρ (c.S.frob v) T.vec) a, h c p (c.S.frob v) a) :=
  Scale.Marked.isLower _ (fun c => T.isBarycentre_lower c.S c.pos _) fun x =>
    FibrePointBoxesNoise.represents_graph _ _ (hom x.p fun c => c.S.frob (x.v c))

private theorem injective_line (k : ℕ) (g : Γ) : Injective (B.along k (T.ρ g T.vec)) :=
  LeftInverse.injective (g := B.atLevel k (T.coord g)) fun _ => by simp

theorem close_formSlope (p : Case T → ℕ) (g : Case T → Γ) (mem : ∀ c, p c ∈ window 1 c.X) (frob : ∀ c, W.IsFrob (p c) (g c)) :
    (Case.scale T).Close (fun c a => B.mul ((√c.X ^ T.w / ⌈c.X ^ T.w⌉₊) • B.emb (T.dualTrace (g c))) c.k c.k
        (T.χ (g c)⁻¹ ^ T.w • T.χ (g c) ^ T.w • B.mul ((⌈c.X ^ T.w⌉₊ / p c ^ T.w : ℝ) • 1) c.k c.k a))
      fun c => B.mul (T.formSlope c.X (p c) (g c)) c.k c.k := by
  have pos (c : Case T) : (0 : ℝ) < ⌈c.X ^ T.w⌉₊ := (pow_pos c.pos _).trans_le (Nat.le_ceil _)
  simp only [smul_smul, T.χ_inv_pow_mul, one_smul]
  refine Scale.close_mul_mul (k := Case.k) (fun _ z => z) (fun c => ?_) (.inl (Scale.mild_of_le (T.bound * √3 ^ T.w) fun c => ?_))
    (.inl (Scale.mild_of_le 1 fun c => ?_))
  · rw [smul_mul_smul_comm, mul_one, div_mul_div_cancel₀ (pos c).ne', Member.formSlope]
  · have := T.one_le_bound
    rw [_root_.norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (pos c)]
    grw [(T.dualTrace_spec (frob c)).2, c.isLarge.le_three_mul (mem c), ← Nat.le_ceil, sqrt_mul zero_le_three]
    conv_rhs => rw [← mul_self_sqrt c.pos.le]
    exact le_of_eq (by ring)
  · have : ⌈c.X ^ T.w⌉₊ ≤ p c ^ T.w := Nat.ceil_le.2 (by simpa using pow_le_pow_left₀ c.pos.le (mem_window.1 (mem c)).2.1 T.w)
    rw [B.mul_radix_pow_div_self, _root_.norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (mod_cast this) (by positivity)

theorem exists_pole_valueForm_le : ∃ e, (Case.scale T).Small e ∧ ∀ (c : Case T) (β : c.S.Pairing) [β.IsLocal],
    pole β (T.valueForm c.S c.k c.X) ≤ pole β (T.twist c.S c.k c.X) + pole β (T.dualForm c.S c.k c.X) + e c := by
  have := Scale.Bounded.moderate_level (n := Case.k) B (Case.scale T).bounded_size T.M
  have := Scale.Bounded.moderate_level (n := Case.k) B (Case.scale T).bounded_size B.Adic
  have mul (r : Case T → B.Space) := (Case.scale T).isAlmostHom_mul r Case.k Case.k
  have smul (a : Case T → B.Adic) : (Case.scale T).IsAlmostHom fun c (z : B.Digits c.k) => a c • z :=
    Scale.isAlmostHom_of_add fun _ => smul_add _
  have twist := lower_graph T (fun c p g a => B.along c.k (T.ρ g T.vec)
    (T.χ g ^ T.w • B.mul ((⌈c.X ^ T.w⌉₊ / p ^ T.w : ℝ) • 1) c.k c.k a)) fun _ _ => (Scale.isAlmostHom _).comp ((smul _).comp (mul _))
  have dual := lower_graph T (fun c _ g a => B.mul ((√c.X ^ T.w / ⌈c.X ^ T.w⌉₊) • B.emb (T.dualTrace g)) c.k c.k
    (T.χ g⁻¹ ^ T.w • a)) fun _ _ => (mul _).comp (smul _)
  have value := lower_graph T (fun c p g => B.mul (T.formSlope c.X p g) c.k c.k) fun _ _ => mul _
  have := exists_pole_le_add twist dual value (fun _ _ _ => injective_line T _ _) (fun _ => (smul _).comp (mul _)) (fun _ => mul _)
    fun x => close_formSlope T x.p (fun c => c.S.frob (x.v c)) x.mem fun c => c.isFrob (x.mem c) _
  unfold Member.valueForm Member.twist Member.dualForm
  exact this

theorem small_pole_valueForm : (Case.scale T).Small fun c =>
    𝔼 v : c.S.Place c.q, pole (c.S.atDepth v c.δ) (T.valueForm c.S c.k c.X) := by
  obtain ⟨e, small, le⟩ := exists_pole_valueForm_le T
  obtain ⟨a, C, lt, twist⟩ := T.exists_pole_twist_le
  obtain ⟨a', C', lt', dual⟩ := T.exists_pole_dualForm_le
  refine Case.small_of_eventually (((small_rpow C lt).add (small_rpow C' lt')).add small)
    (Case.eventually_iff.2 fun q prime good θ pos => ?_)
  filter_upwards [twist q prime good θ pos, dual q prime good θ pos]
  rintro _ twist dual c rfl rfl deep
  refine (Finset.expect_le_expect fun v _ => (c.S.pair_anti v (mul_pos pos c.pos) deep _ _).trans (le c _)).trans ?_
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Fintype.expect_const]
  exact add_le_add (add_le_add (twist _ c.sees _ c.k_pos c.k_le) (dual _ c.sees _ c.k_pos c.k_le)) le_rfl

theorem isTightFor_valueForm : (Case.scale T).IsTightFor (fun _ => .fst _ _) fun c => T.valueForm c.S c.k c.X := by
  have := Scale.Bounded.moderate_level (n := Case.k) B (Case.scale T).bounded_size T.M
  have := Scale.Bounded.moderate_level (n := Case.k) B (Case.scale T).bounded_size B.Adic
  have value := lower_graph T (fun c p g => B.mul (T.formSlope c.X p g) c.k c.k) fun _ _ => Scale.isAlmostHom_mul _ Case.k Case.k
  simp only [← Member.valueForm.eq_1] at value
  have mass := value.mass_range fun _ _ _ _ _ _ e => injective_line T _ _ (congrArg Prod.fst e)
  obtain ⟨a, C, lt, norm⟩ := T.exists_norm_graph_le
  refine ⟨fun _ => Prod.fst_surjective, value.self,
    Case.small_of_eventually ((small_rpow C lt).add (((small_pole_valueForm T).add mass).const_mul 2)) ?_⟩
  filter_upwards [Case.eventually_of_atTop norm] with c norm
  specialize norm c.S c.sees c.k c.k_pos c.k_le fun p g => B.mul (T.formSlope c.X p g) c.k c.k
  rw [← Member.valueForm, T.log_card_reg] at norm
  generalize T.valueForm c.S c.k c.X = Z at norm ⊢
  have inner := Finset.le_expect Finset.univ_nonempty fun (v : c.S.Place c.q) _ =>
    (c.S.atDepth v c.δ).inner_le_pair (c.S.noise Prod.fst) Z
  rw [Points.noise_inner_infoSubWhole_left, EuclideanCone.inner_comm] at inner
  rw [norm_coneAdd_sq, AddMonoidHom.coe_fst, c.S.norm_info_sq isUniform_fst, logRange_of_surjective Prod.fst_surjective,
    T.log_card_reg, B.log_card_digits]
  simp only [pole, fibrePointNoiseMarked]
  linarith [le_abs_self (c.S.mass Z + T.rank * (c.k * B.unit))]

end FontaineMazurTheory.Fine.HalfLevelBoxReading
