import Gln.GaussianModel.QuaternionForms.ValuedField.GenericMaps.Subspaces

noncomputable section
namespace QuaternionForms.Valued.Generic
open GaussianFoundations.Laurent Set Function

variable {k R E : Type} [NRing k] [NRing R] [OpField E] {c : k →ᵣ R} {A : Set R} {j : k →ᵣ E} {X : Submodule Eᵐᵒᵖ (E × E)} {γ l u n t : E}
  {ε : ℝ} {g : 𝔖}

structure Gens (X : Submodule Eᵐᵒᵖ (E × E)) (γ l u : E) : Prop where
  ker : ∀ x ∈ X, l * (x.2 - γ * x.1) = 0
  im : (u, γ * u) ∈ X
  left (w : E) : (∀ x ∈ X, w * (x.2 - γ * x.1) = 0) → w * l = w
  right (w : E) : (w, γ * w) ∈ X → u * w = w

theorem exists_gens (f : X.FG) (γ : E) : ∃ l u, Gens X γ l u := by
  obtain ⟨m, i, e⟩ := exists_image f γ
  obtain ⟨⟨u, w⟩, ⟨o, z⟩, q⟩ := exists_generator (fg_ker f (rowMap (-γ) 1)) (.fst _ _ _)
  obtain rfl : γ * u = w := by simpa [rowMap_apply, neg_add_eq_zero] using z
  exact ⟨_, u, e, o, fun w h => by rw [mul_one_sub, h m i, sub_zero], fun w h => q _ ⟨h, by simp [rowMap_apply]⟩⟩

theorem Gens.error (h : Gens X γ l u) (z : n * n = 0) (r : ‖n‖ = 2⁻¹) (s : ∀ x ∈ X, (n * x.1, n * x.2) ∈ X)
    (aγ : n ⫫ γ) (aθ : n ⫫ t) (al : n ⫫ l) (au : n ⫫ u) : Error X (γ + n * t) (min ‖l‖ ‖u‖ - ‖l * t * u‖ / 2) := fun l' u' hl hu => by
  have cγ := aγ.commute.eq; have ct := aθ.commute.eq; have cl := al.commute.eq
  have half {a : E} (h : n ⫫ a) : ‖n * a‖ = ‖a‖ / 2 := by rw [h.rank_mul, r]; ring
  have ρ := half (a := l * t * u) (by apart)
  rw [← min_sub_sub_right]; apply min_le_min
  · have e := h.left (l' * n) fun x m => by
      have := hl _ (s x m); dsimp only at this
      linear_combination (norm := noncomm_ring) this - l' * cγ * x.1 - l' * n * ct * x.1 + l' * z * t * x.1
    have o : l' * (n * l) * (t * u) = 0 := by have := hl _ h.im; dsimp only at this; linear_combination (norm := noncomm_ring) e * t * u - this
    have p := rank_frobenius l' (n * l) (t * u)
    rw [o, ← mul_assoc, e, half al, show n * l * (t * u) = n * (l * t * u) by noncomm_ring, ρ, norm_zero] at p
    obtain ⟨y, o, b⟩ := exists_kill_left l' n
    have e := h.left (y * l') fun x m => by linear_combination (norm := noncomm_ring) y * hl x m + o * t * x.1
    have q := rank_frobenius (y * l') l n
    rw [e, o, ← cl, half al, norm_zero] at q; linarith
  · have e := h.right (n * u') (by convert s _ hu using 2; dsimp only; linear_combination (norm := noncomm_ring) -cγ * u' - z * t * u')
    have e : n * u * u' = n * u' := by rw [au.commute.eq, mul_assoc, e]
    have o : l * t * (n * u) * u' = 0 := by
      have := h.ker _ hu; dsimp only at this; linear_combination (norm := noncomm_ring) l * t * e + this - l * ct * u'
    have p := rank_frobenius (l * t) (n * u) u'
    rw [o, e, half au, ← (al.commute.mul_right aθ.commute).left_comm, ρ, norm_zero] at p
    obtain ⟨y, o, b⟩ := exists_kill_right n u'
    have e := h.right (u' * y) (by
      rw [show γ * (u' * y) = (γ + n * t) * u' * y by linear_combination (norm := noncomm_ring) -ct * u' * y - t * o]; exact X.smul_mem (.op y) hu)
    have q := rank_frobenius n u (u' * y)
    rw [mul_assoc, e, o, half au, norm_zero] at q; linarith

theorem mul_mem_span {ι : Type} {x : ι → E × E} (a : n ⫫ x) (y) (m : y ∈ Submodule.span Eᵐᵒᵖ (range x)) :
    (n * y.1, n * y.2) ∈ Submodule.span Eᵐᵒᵖ (range x) := by
  induction m using Submodule.span_induction with
  | mem y m =>
    obtain ⟨i, rfl⟩ := m
    have a := apart_prod.1 (a.symm.apply i).symm
    rw [a.1.commute.eq, a.2.commute.eq]
    exact Submodule.smul_mem _ (MulOpposite.op n) (Submodule.subset_span (mem_range_self (f := x) i))
  | zero => simp [Prod.mk_zero_zero]
  | add _ _ _ _ h k => simpa [mul_add] using add_mem h k
  | smul r _ _ h => simpa [mul_assoc] using Submodule.smul_mem _ r h

abbrev members (A : Set R) : A → R := Subtype.val

theorem one_mem_swapsOf (h : g • members A = members A) : (g, 1) ∈ swapsOf c A :=
  ⟨isUnit_one, fun a m => by simpa using (congrFun h ⟨a, m⟩).symm⟩

theorem Steady.error_of_smul (s : Steady c A j X) (e : g • members A = members A) (h : Error X (g • γ) ε) : Error X γ ε := fun l u hl hu => by
  simpa using h (g • l) (g • u) (fun x m => by simpa [twist, smul_sub] using congr(g • $(hl _ (s.mem _ (one_mem_swapsOf e) x m))))
    (by simpa [twist] using s.mem _ (one_mem_swapsOf (inv_smul_eq_iff.2 e.symm)) _ hu)

theorem Gens.steady {γ : k} (h : Gens X (j γ) l u) (s : Steady c A j X) (i : Injective c) :
    KerOn c (insert (c γ) A) j l ∧ ImOn c (insert (c γ) A) j u := by
  have e {p} (m : p ∈ swapsOf c (insert (c γ) A)) : j p.2 * j γ = p.1 • j γ * j p.2 := by
    simpa using congr(j $(@i (p.2 * γ) (p.1 • γ * p.2) (by simpa using m.2 _ (.inl rfl))))
  have s {p} (m : p ∈ swapsOf c (insert (c γ) A)) := s.mem p (swapsOf_anti (subset_insert ..) m)
  refine ⟨fun p m => ⟨_, (h.left _ fun x o => ?_).symm⟩, fun p m => ?_⟩
  · have := h.ker _ (s m x o)
    rw [← twist_mul (e m)] at this
    simpa [smul_sub, smul_twist, mul_sub, mul_assoc] using congr(p.1 • $this)
  · obtain ⟨q, m, f⟩ := exists_inverse (j := j) m
    exact ⟨twist j q u, by rw [mul_assoc, h.right _ (twist_mul (e m) ▸ s m _ h.im), (f u).2]⟩

theorem KerOn.le_rank [Countable A] {p} (hl : KerOn c A j l) (hu : ImOn c A j u) (m : p ∈ swapsOf c A) (a : p.1 • members A ⫫ members A) :
    ‖l‖ * ‖u‖ ≤ ‖l * j p.2 * u‖ := by
  obtain ⟨g, e, a⟩ := a.exists_copy (p.1 • u)
  obtain ⟨h, f, a⟩ := a.symm.exists_copy l
  obtain ⟨x, hx⟩ := hl _ (one_mem_swapsOf f)
  obtain ⟨y, hy⟩ := hu _ (one_mem_swapsOf (g := p.1⁻¹ * g * p.1) (by simp [mul_smul, e]))
  obtain ⟨z, hz⟩ := hu p m
  have hy : g • p.1 • u = j p.2 * u * z * p.1 • y := by rw [← hz]; simpa [mul_smul] using congr(p.1 • $hy)
  have r := a.rank_mul
  simp only [map_one, mul_one, rank_smul] at hx r
  rw [← r, hx, hy]
  simpa only [mul_assoc] using rank_mul_le_mid x (l * j p.2 * u) (z * p.1 • y)

def Nearly (c : k →ᵣ R) (A : Set R) (ε : ℝ) (γ : k) : Prop := ∀ (E : Type) [OpField E] (j : k →ᵣ E) X, Steady c A j X → Error X (j γ) ε

theorem Nearly.mono {γ δ} (h : Nearly c A δ γ) (l : δ ≤ ε) : Nearly c A ε γ := fun E _ j X s _ _ a b => (h E j X s _ _ a b).trans l

theorem Nearly.step {K : Type} [OpField K] {c : K →ᵣ R} {γ δ} (h : Nearly c A δ γ) (i : Injective c) (o : A.Countable) (t : K)
    (H : ∀ (E : Type) [OpField E] (j : K →ᵣ E) l u, KerOn c (insert (c γ) A) j l → ImOn c (insert (c γ) A) j u → min ‖l‖ ‖u‖ ≤ δ →
      min ‖l‖ ‖u‖ - ‖l * j t * u‖ / 2 ≤ ε) : ∃ γ', Nearly c A ε γ' ∧ dist γ γ' ≤ ‖t‖ := by
  have := o.to_subtype
  obtain ⟨n, z, r, a⟩ : ∃ n : K, n * n = 0 ∧ ‖n‖ = 2⁻¹ ∧ n ⫫ (members A, γ, t) := by
    obtain ⟨e, m, -, r⟩ := exists_matrix_units K (Fin 2)
    obtain ⟨g, a⟩ := exists_apart_copy (e 0 1) (members A, γ, t)
    exact ⟨_, by simp [← smul_mul', m], by simp [r], a⟩
  refine ⟨γ + n * t, fun E _ j X s => ?_, by simpa using rank_mul_le_right n t⟩
  obtain ⟨l, u, G⟩ := exists_gens s.fg (j γ)
  obtain ⟨d, x, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 s.fg
  obtain ⟨f, b⟩ := exists_apart_copy n ((members A, γ, t), x, l, u)
  obtain ⟨g, p, q⟩ := a.exists_glue (g := f) (h := 1) (by rw [one_smul]; exact (apart_prod.1 b).1)
  rw [← p] at b
  simp only [Prod.smul_mk, Prod.mk.injEq, one_smul] at q
  have b := j.apart b
  simp only [apart_prod] at b
  obtain ⟨⟨-, aγ, aθ⟩, ax, al, au⟩ := b
  have S := G.steady s i
  refine s.error_of_smul q.1 fun l' u' hl hu => le_trans ?_ (H E j l u S.1 S.2 (h E j X s l u G.ker G.im))
  rw [← map_smul, smul_add, smul_mul', q.2.1, q.2.2, map_add, map_mul] at hl hu
  subst e
  exact G.error (by simp [← smul_mul', ← map_mul, z]) (by simpa) (mul_mem_span ax) (j.apart aγ.symm).symm (j.apart aθ.symm).symm al au l' u' hl hu

end QuaternionForms.Valued.Generic
