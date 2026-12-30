import Gln.GaussianModel.RationalPoints.SquareVolumes.RankAndHeight

noncomputable section
namespace GaussianFoundations.Points.Square
open Lin.Sub Filter Rules Sum ComplexConjugate
variable {k : Type} [Field k] [Ground k] {I ι κ σ τ : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] {L L' : Lin} [World L] [World L'] [Sheaves L]
  [Places L] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L'] {Z : Flow} {c : Curve L Z} [c.C.toClass.HasScalars k] {Λ : Flat c L'}
  [Λ.emb.KeepsScalars k] {P : σ → Point k L'} {Q : τ → Point k L'} {ψ : Z → ℝ} {N : Herm (σ ⊕ τ)}

theorem map_tensor_perp {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {A : Submodule k (ι → k)} {B : Submodule k (κ → k)} {E : Submodule k (μ → k)}
    {f : Matrix (ι × κ) μ k} (h : ∀ v, v ∈ perp E ↔ act f v ∈ mixed A B) : (tensor (perp A) (perp B)).map (actₗ k f.transpose) = E := by
  rw [← perp_perp E, ← perp_perp (Submodule.map ..)]; congr 1; ext v
  rw [h, mem_perp]
  simp only [Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, actₗ_apply, act_eq_mulVec, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  generalize f.mulVec v = x
  constructor
  · refine fun z => mem_mixed_iff_perp.2 fun b m => mem_iff_perp.2 fun a n => .trans ?_ (z (fun p => a p.1 * b p.2) (mem_tensor.2
      ⟨fun j => by simpa only [mul_comm, Pi.smul_def, smul_eq_mul] using Submodule.smul_mem _ (b j) n, fun i => Submodule.smul_mem _ (a i) m⟩))
    simp [dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  · rintro ⟨a, p, b, q, rfl⟩ y m
    have u : y ⬝ᵥ a = 0 := (Fintype.sum_prod_type_right _).trans (Finset.sum_eq_zero fun j _ => mem_iff_perp.1 (p j) _ ((mem_tensor.1 m).1 j))
    have v : y ⬝ᵥ b = 0 := (Fintype.sum_prod_type _).trans (Finset.sum_eq_zero fun j _ => mem_iff_perp.1 (q j) _ ((mem_tensor.1 m).2 j))
    simp [u, v]

variable [c.Spectral] [c.spectrum.Growth] (h : Sharps Λ (Sum.elim P Q)) (s : Smooth ψ) (m : Model k N)
include h s

theorem Sharps.slopes_cut {l : Filter I} {F : I → Axis c} (o : Wide (Sum.elim P Q) l F) : ∃ a, ∀ᶠ i in l, SlopesGe 0 ⊥ (m.cut Λ P Q ψ (F i)) a := by
  obtain ⟨R, d, t, p⟩ := h.exists_point s o
  have b := m.bundle.comp _ morphism_elim
  obtain ⟨e⟩ := b.perp.nonempty_pres
  have := Fintype.ofFinite e.ι
  have := Fintype.ofFinite e.κ
  have := Fintype.ofFinite m.μ
  have q := R.image e.f.transpose ((e.bundle₁.perp.comp Prod.fst).tensor (e.bundle₂.perp.comp Prod.snd)) b fun p => map_tensor_perp (e.mem p.1 p.2)
  rw [p, t e.bundle₁.perp e.bundle₂.perp, auxiliaryTransform, auxiliaryTransform, ← germ_scalarMap, germ_eq] at q
  obtain ⟨a, g⟩ := h.left.slopes fun p => perp (e.E₁ p)
  obtain ⟨a', g'⟩ := h.right.slopes fun p => perp (e.E₂ p)
  obtain ⟨w, x⟩ := exists_ht_Γ_K e.ι Λ s a
  refine ⟨-(comass ψ + 2) + a', (q.and (o.tendsto.eventually_ge_atTop w)).mono fun i ⟨q, l⟩ => ?_⟩
  obtain ⟨b, -, -, g⟩ := x _ _ l (h.left.off (fun j => o.on i (inl j)) _) g
  have r := adds_tens_sub ⟨Bdl.bot, b, bot_le⟩ (h.right.bundle_pi fun p => perp (e.E₂ p)) ((GaussianFoundations.Apart _).prod (Class.bot _) (d _ _ i))
  rw [tens, show (⊥ : L'.Sub e.ι).left e.κ = ⊥ by ext; simp [funext_iff, forall_comm (α := e.κ)], bot_inf_eq] at r
  have q := congrArg (fun X => Sheaf.sat X) q
  simp only [Hom.map_scalarMap, Sheaf.sat_sheaf (h.bundle_cut s m _), Sheaf.sat_sheaf (Bdl.tens b (h.right.bundle_pi _))] at q
  have u : IsSubbundlePair ⊥ (m.cut Λ P Q ψ (F i)) := ⟨Bdl.bot, h.bundle_cut s m _, bot_le⟩
  have v := scalarMap_step_le_step _ r.isSubbundlePair_tensor u (scalarMap_bot _).le q.ge (-(comass ψ + 2) + a')
  rw [(step_eq_right r.isSubbundlePair_tensor).2 (r.ge g g'), ← q] at v
  exact (step_eq_right u).1 ((step_le u _).antisymm v)

theorem Sharps.theorem71 (compact : HasCompactSupport ψ) (p : ∀ j, Λ.Continuous (P j)) (q : ∀ j, Λ.Continuous (Q j)) :
    ∃ w, ∀ F G : Axis c, Axes P Q F G → w ≤ F.width → w ≤ G.width →
      F.width * G.width * rk (mix m.f (Λ.Γ F (Point.pi P m.E₁)) (Λ.Γ G (Point.pi Q m.E₂)) ⊓ (Λ.emb (G.Γ (F.K ψ))).pow m.μ) =
        (F.width - mass ψ - Point.degree P (block inl N)) * (G.width - comass ψ - Point.degree Q (block inr N)) -
          defect Λ P Q ψ fun j l => N (inl j) (inr l) := by
  by_contra! n
  choose F G a x y n using n
  obtain ⟨w, e⟩ := h.exists_ht_cut s compact p q m
  obtain ⟨t, g⟩ := h.slopes_cut s m ⟨tendsto_atTop_mono x tendsto_id, fun i => (a i).on⟩
  obtain ⟨i, g, l, l'⟩ := (g.and ((eventually_ge_atTop w).and (eventually_ge_atTop (-t)))).exists
  obtain ⟨r, e⟩ := e _ (l.trans (x i)) (a i).on
  have v := ((a i).crossed h m.E₁ m.E₂).rk_mix_T m.f ((F i).bundle_kernel s) le_rfl
  rw [g.h0_eq ⟨Bdl.bot, h.bundle_cut s m _, bot_le⟩ (by linarith [y i]), Axis.T_width, Lax.map_top, inf_of_le_left (b := pow _ ⊤) (by simp), ht_bot, rk_bot] at v
  exact n i (by linear_combination (F i).width * v + (G i).width * r - e)

omit s in
theorem Sharps.norm_Ω_le (p : ∀ j, Λ.Continuous (P j)) (q : ∀ j, Λ.Continuous (Q j)) (B : σ → τ → ℂ) :
    ‖∑ j, ∑ l, ∑ i, ∑ m, B j l * B i m * Ω Λ (P j) (P i) (Q l) (Q m)‖ ≤
      (∑ j, ∑ l, ∑ i, ∑ m, B j l * conj (B i m) * ((P j).pairing (P i) * (Q m).pairing (Q l))).re := by
  obtain ⟨u, n, e⟩ := Complex.exists_norm_eq_mul_self (∑ j, ∑ l, ∑ i, ∑ m, B j l * B i m * Ω Λ (P j) (P i) (Q l) (Q m))
  obtain ⟨a, r⟩ := IsAlgClosed.exists_eq_mul_self (-u)
  have o : a * conj a = 1 := by rw [Complex.mul_conj', ← Complex.ofReal_pow, ← norm_pow, sq, ← r]; simp [n]
  have := Square.defect_nonneg p q Smooth.zero .zero (fun j => (h.left.sharp j).toSharp) (fun j => (h.right.sharp j).toSharp) fun j l => a * B j l
  have x (b c : ℂ) : a * b * conj (a * c) = b * conj c := by rw [map_mul, mul_mul_mul_comm, o, one_mul]
  simp only [defect, index, x, mul_mul_mul_comm a, ← r, Finset.sum_add_distrib, mul_assoc (-u), ← Finset.mul_sum] at this
  rw [neg_mul, ← e] at this
  simpa [cross, -Complex.re_sum] using this

end GaussianFoundations.Points.Square
