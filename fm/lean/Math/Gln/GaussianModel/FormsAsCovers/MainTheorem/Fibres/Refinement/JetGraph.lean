import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ProductJets

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open Grand.Limit

section
variable {R : Type} [Ring R] (Γ : Subring R)

def dens : Submonoid R := Γ.toSubmonoid ⊓ IsUnit.submonoid R ⊓ .centralizer Γ

variable {Γ} in
theorem commute_of_den {t p x : R} (d : t ∈ dens Γ) (m : t * p ∈ Γ) (c : ∀ q ∈ Γ, Commute x q) : Commute x p := by
  obtain ⟨⟨k, t, rfl⟩, -⟩ := d
  simpa using (c _ k).units_inv_right.mul_right (c _ m)

def fractions : Subring R where
  carrier := {p | ∃ t ∈ dens Γ, t * p ∈ Γ}
  zero_mem' := ⟨1, one_mem _, by simp⟩
  one_mem' := ⟨1, one_mem _, by simp⟩
  neg_mem' := .imp fun _ => .imp_right (by simp)
  add_mem' := fun {p q} ⟨s, a, x⟩ ⟨t, b, y⟩ => ⟨_, mul_mem a b, by
    rw [mul_add, mul_assoc s t q, b.2 s a.1.1, mul_assoc]; exact add_mem (Γ.mul_mem b.1.1 x) (Γ.mul_mem a.1.1 y)⟩
  mul_mem' := fun {p q} ⟨s, a, x⟩ ⟨t, b, y⟩ => ⟨_, mul_mem a b, (commute_of_den a x (b.2 · · |>.symm)).mul_mul_mul_comm s q ▸ mul_mem x y⟩

theorem le_fractions : Γ ≤ fractions Γ := fun _ m => ⟨1, one_mem _, by simpa⟩

end

variable {P P' A A' 𝔽 : Type} [Divisors P] [Divisors P'] [Ring A] [Ring A'] [Ring 𝔽] [Algebra ℚ A] [Algebra ℚ A'] [Algebra ℚ 𝔽] {d d' : ℕ}
  {F : Tests.Filtration (convex P) d A} {F' : Tests.Filtration (convex P') d' A'}

theorem Jets.Matches.add {J : Jets A' 𝔽 F} {D D' u u'} (m : J.Matches F' D D') (x : A'ˣ) (a : x.1 ∈ F'.sec (-u')) (k : x⁻¹.1 ∈ J.ring ∧ J.right x⁻¹.1 ∈ J.near u)
    (mul : ∀ s ∈ J.ring, ∀ t ∈ J.ring, s * t ∈ J.ring) : J.Matches F' (u + D) (u' + D') := fun s b => by
  replace b := m (sec_congr (F'.mul a b))
  rw [← x.inv_mul_cancel_left s, J.map_mul k.1 b.1]
  exact ⟨mul _ k.1 _ b.1, J.mul k.2 b.2⟩

theorem exists_jets (Γ : Subring (A' × 𝔽)) (single : ∀ p ∈ Γ, p.1 = 0 → p.2 = 0) (near : (P → ℝ) → AddSubgroup 𝔽)
    (mul : ∀ {D D' s t}, s ∈ near D → t ∈ near D' → s * t ∈ near (D + D')) (left : A →+* 𝔽) (mem : ∀ {D s}, s ∈ F.sec D → left s ∈ near D)
    (comm : ∀ s, ∀ p ∈ Γ, Commute (left s) p.2) : ∃ J : Jets A' 𝔽 F, J.near = near ∧ J.left = left ∧ (∀ s ∈ J.ring, ∀ t ∈ J.ring, s * t ∈ J.ring) ∧
      ∀ p ∈ fractions Γ, p.1 ∈ J.ring ∧ J.right p.1 = p.2 := by
  have : DivisibleBy 𝔽 ℤ := divisibleByOfSMulRightSurj _ _ fun {n} z x => ⟨(n : ℚ)⁻¹ • x, by dsimp only; rw [← Int.cast_smul_eq_zsmul ℚ, smul_inv_smul₀ (mod_cast z)]⟩
  obtain ⟨f, e⟩ := (Module.Baer.of_divisible 𝔽).extension_property_addMonoidHom ((RingHom.fst ..).comp (fractions Γ).subtype).toAddMonoidHom
    ((injective_iff_map_eq_zero _).2 fun ⟨p, t, d, m⟩ z => Subtype.ext (Prod.ext z ((IsUnit.map (RingHom.snd ..) d.1.2).mul_right_eq_zero.1 (single _ m (mul_eq_zero_of_right t.1 z)))))
      ((RingHom.snd ..).comp (fractions Γ).subtype).toAddMonoidHom
  replace e (p) (m : p ∈ fractions Γ) : f p.1 = p.2 := congr($e ⟨p, m⟩)
  refine ⟨⟨near, mul, left, mem, Prod.fst '' (fractions Γ : Set (A' × 𝔽)), f, e 1 (one_mem _), ?_, ?_⟩, rfl, rfl, ?_, fun p m => ⟨⟨p, m, rfl⟩, e p m⟩⟩
  · rintro _ _ ⟨p, a, rfl⟩ ⟨q, b, rfl⟩; rw [e p a, e q b]; exact e _ (mul_mem a b)
  · rintro s _ ⟨p, m, rfl⟩
    rw [e p m]
    exact congrArg Prod.snd (commute_of_den (x := (1, left s)) m.choose_spec.1 m.choose_spec.2 fun q k => .prod (.one_left _) (comm s q k))
  rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩; exact ⟨_, mul_mem a b, rfl⟩

end FormsAsCovers.Summit.Fibres.Finer
