import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.ExponentLattice

noncomputable section
namespace SteinbergForms.Filling.Cells.Mass
open SteinbergRankThree.Half Set SteinbergForms.Leaf
open Shtuka (mono)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (ring)
open Fintype (card)
open scoped Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {σ T : Type} [Fintype σ] {n k D : ℕ} {γ δ : SL(n, ℚ_[ℓ])} {Λ Λ' : AddSubgroup (Exp n)} {e : σ → Exp n} {f : Pt n → Cl} {U V : Set (Pt n)} {t : ℝ}

def monos (Λ : AddSubgroup (Exp n)) : Submodule Cl (Pt n → Cl) := .span _ ((fun t => mono (.of t)) '' (Λ : Set (Exp n)))

theorem mono_mem {t} (h : t ∈ Λ) : mono (.of t) ∈ monos Λ := Submodule.subset_span ⟨t, h, rfl⟩

theorem monos_le {A} (h : ∀ t ∈ Λ, mono (.of t) ∈ A) : monos Λ ≤ A := Submodule.span_le.2 (image_subset_iff.2 h)

theorem monos_bdd (h : f ∈ monos Λ) : ∃ B > 0, ∀ z, ‖f z‖ ≤ B := by
  have := monos_le (A := (closed univ (⊤ : Subalgebra Cl _)).toSubmodule) (fun t _ => closed.of_mem (B := 1) trivial (by simp)) h
  simpa using this.1

theorem mono_polys {t : Exp n} (m : t ∈ lat k 1) (𝕜) : mono (.of t) ∈ Stage.polys n (𝕜, k) :=
  Stage.mono_mem fun i j => (norm_le_pi_norm (t i) j).trans ((norm_le_pi_norm t i).trans (turn_one t ▸ mem_lat.1 m))

theorem monos_ofLevel (P) (h : f ∈ monos (lat k 1)) : f ∈ ofLevel k P :=
  monos_le (A := (ofLevel k P).toSubmodule) (fun _ m => mem_ofLevel.2 ⟨⊥, .of_polys (mono_polys m _)⟩) h

theorem ring_monos (h : f ∈ ring (zeta k)) : f ∈ monos (lat k 1) := by
  have one : 1 ∈ monos (n := n) (lat k 1) := Submodule.subset_span ⟨0, (lat k 1).zero_mem, funext fun z => z.mono_zero⟩
  refine Algebra.adjoin_le (S := (monos (lat k 1)).toSubalgebra one fun _ _ a b => ?_) (range_subset_iff.2 fun p => ?_) h
  · refine (Submodule.span_mul_span ..).trans_le (Submodule.span_le.2 ?_) (Submodule.mul_mem_mul a b)
    rintro _ ⟨_, ⟨s, a, rfl⟩, _, ⟨t, b, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨_, (lat k 1).add_mem a b, funext fun z => z.mono_add (.of s) (.of t)⟩
  refine Submodule.subset_span ⟨Pi.single p.2 (Pi.single p.1 ((ℓ : ℚ_[ℓ])⁻¹ ^ k)), by simp [mem_lat, Pi.norm_single], funext fun z => ?_⟩
  dsimp only
  rw [Shtuka.mono, Fintype.prod_eq_single p.2 fun _ e => by simp [e], Fintype.prod_eq_single p.1 fun _ e => by simp [e]]; simp [zeta]

theorem monos_smul (h : f ∈ monos (lat k (γ * δ))) : (fun z => f (γ • z)) ∈ monos (lat k δ) :=
  monos_le (A := (monos (lat k δ)).comap (LinearMap.funLeft Cl Cl (γ • ·))) (fun t m =>
    Submodule.subset_span ⟨turn γ t, mem_lat.2 (turn_turn γ δ t ▸ m), funext fun z => (z.mono_smul (.of t) γ.1).symm⟩) h

def Descends (Λ : AddSubgroup (Exp n)) (U : Set (Pt n)) : Prop := ∀ z ∈ U, ∀ w, (∀ t ∈ Λ, mono (.of t) w = mono (.of t) z) → w ∈ U

theorem descends (h : ∀ z ∈ U, ∀ w, (∀ p, zeta k p w = zeta k p z) → w ∈ U) (γ : SL(n, ℚ_[ℓ])) : Descends (lat k γ) (γ • U) := fun z m w e => by
  rw [mem_smul_set_iff_inv_smul_mem] at m ⊢
  exact h _ m _ fun p => monos_le (A := LinearMap.eqLocus (LinearMap.proj (R := Cl) (φ := fun _ => Cl) w) (.proj z)) e
    (monos_smul (f := zeta k p) (γ := γ⁻¹) (δ := γ) (inv_mul_cancel γ ▸ ring_monos (mem_ring _ p)))

theorem Ratio.smul (h : Ratio U V t fun z => f (γ • z)) : Ratio (γ • U) (γ • V) t f := fun B p l => forall_mem_image.2 (h B p (forall_mem_image.1 l))

theorem Upper.smul {P} (h : Upper (ofLevel k P).toSubmodule U V D t) (γ : SL(n, ℚ_[ℓ])) : Upper (monos (lat k γ)) (γ • U) (γ • V) D t :=
  let ⟨j, h⟩ := h; ⟨j ∘ₗ LinearMap.funLeft Cl Cl (γ • ·), fun _ m z => (h _ (monos_ofLevel P (monos_smul (by rwa [mul_one]))) z).smul⟩

theorem Lower.smul (h : Lower (ring (zeta k)).toSubmodule U V D t) (γ : SL(n, ℚ_[ℓ])) : Lower (monos (lat k γ)) (γ • U) (γ • V) D t :=
  let ⟨s, h⟩ := h; ⟨LinearMap.funLeft Cl Cl (γ⁻¹ • ·) ∘ₗ s, fun v => ⟨monos_smul (inv_mul_cancel γ ▸ ring_monos (h v).1), .smul (by simpa using (h v).2.1),
    fun z => (h v).2.2 fun x m => by simpa using z _ (smul_mem_smul_set m)⟩⟩

theorem exists_bound {χ : σ → T → Cl} (h : LinearIndependent Cl χ) : ∃ C > 0, ∀ (x : σ → Cl), ∀ B ≥ 0, (∀ b, ‖∑ a, χ a b * x a‖ ≤ B) → ∀ a, ‖x a‖ ≤ C * B := by
  classical
  have (v) (m : v ∈ Submodule.span Cl (range (flip χ))) : ∀ᶠ C in .atTop, ∀ (x : σ → Cl), ∀ B ≥ 0, (∀ b, ‖∑ a, χ a b * x a‖ ≤ B) → ‖v ⬝ᵥ x‖ ≤ C * B := by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 m
    filter_upwards [Filter.eventually_ge_atTop 0, c.support.eventually_all.2 fun b _ => Filter.eventually_ge_atTop ‖c b‖] with C p l x B q o
    rw [Finsupp.sum, sum_dotProduct]
    exact Local.sum_le (by positivity) fun b m => by rw [smul_dotProduct]; exact norm_mul_le_of_le (l b m) (o b)
  exact ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.2 fun a => this (Pi.single a 1) ((span_flip_eq_top_iff_linearIndependent.2 h).ge trivial))).exists.imp
    fun C => .imp_right fun k x B p l a => by simpa using k a x B p l

theorem Reps.separate (h : Reps (lat k γ) Λ e) : ∃ C > 0, ∀ U, Descends (lat k γ) U → ∀ g : σ → _, (∀ a, g a ∈ monos (lat k γ)) → ∀ B ≥ 0,
    (∀ z ∈ U, ‖∑ a, mono (.of (e a)) z * g a z‖ ≤ B) → ∀ a, ∀ z ∈ U, ‖g a z‖ ≤ C * B := by
  let χ (t : Exp n) : AddChar (Matrix (Fin n) (Fin n) ℚ_[ℓ]) Cl := (Roots.unity : Roots Cl).char.compAddMonoidHom ((Matrix.traceAddMonoidHom ..).comp (.mulLeft (.of t)))
  have ev (t b) : χ t b = (Roots.unity : Roots Cl) (Matrix.of t * b).trace := rfl
  clear_value χ
  let H : AddSubmonoid _ := ⟨⟨{b | ∀ t ∈ lat k γ, χ t b = 1}, fun a b t m => by rw [AddChar.map_add_eq_mul, a t m, b t m, mul_one]⟩, by simp⟩
  obtain ⟨C, p, l⟩ := exists_bound ((linearIndependent_monoidHom (Multiplicative H) Cl).comp (fun a => ((χ (e a)).compAddMonoidHom H.subtype).toMonoidHom)
    fun a b E => h.inj a b <| by
      have p := pow_pos Local.p_pos k
      have key (t i j) : χ t (γ.1 * .single j i (ℓ ^ k)) = 1 ↔ ‖turn γ t i j‖ ≤ (ℓ : ℝ) ^ k := by
        rw [ev, ← mul_assoc, ← of_turn, Matrix.trace_mul_single, Roots.unity_eq_one]; simp [mul_inv_le_iff₀ p]
      have mem (t) : t ∈ lat k γ ↔ ∀ i j, χ t (γ.1 * .single j i (ℓ ^ k)) = 1 := by simp only [mem_lat, key, pi_norm_le_iff_of_nonneg p.le]
      refine (mem _).2 fun i j => ?_
      have E : χ (e a) (γ.1 * .single j i (ℓ ^ k)) = χ (e b) (γ.1 * .single j i (ℓ ^ k)) := congr($E (.ofAdd ⟨_, fun t m => (mem t).1 m i j⟩))
      simp only [ev] at E ⊢
      rw [← Matrix.of_sub_of, sub_mul, Matrix.trace_sub, sub_eq_add_neg, Roots.apply_add, E, ← Roots.apply_add]; simp)
  refine ⟨C, p, fun U d g m B q o a z i => ?_⟩
  have E (t b) : mono (.of t) (z.shift b) = χ t b * mono (.of t) z := by
    have (f : Fin n → ℚ_[ℓ]) : (Roots.unity : Roots Cl) (∑ i, f i) = ∏ i, (Roots.unity : Roots Cl) (f i) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction <;> simp [Roots.apply_add, *]
    simp [ev, mono, Matrix.trace, Matrix.mul_apply, this, Finset.prod_mul_distrib, mul_comm]
  simpa using l (fun a => mono (.of (e a)) z * g a z) B q (fun b => by
    have same (t) (m : t ∈ lat k γ) : mono (.of t) (z.shift b.toAdd.1) = mono (.of t) z := by rw [E, b.toAdd.2 t m, one_mul]
    have G (a) : g a (z.shift b.toAdd.1) = g a z := monos_le (A := LinearMap.eqLocus (LinearMap.proj (R := Cl) (φ := fun _ => Cl) _) (.proj z)) same (m a)
    have := o _ (d z i _ same)
    simp only [E, G, mul_assoc] at this; exact this) a

theorem Reps.span (h : Reps Λ Λ' e) : ∃ π : (Pt n → Cl) →ₗ[Cl] σ → Pt n → Cl, ∀ f ∈ monos Λ', (∀ a, π f a ∈ monos Λ) ∧ ∀ z, f z = ∑ a, mono (.of (e a)) z * π f a z := by
  classical
  let G : Submodule Cl ((Pt n → Cl) × (σ → Pt n → Cl)) :=
    { carrier := {p | (∀ a, p.2 a ∈ monos Λ) ∧ ∀ z, p.1 z = ∑ a, mono (.of (e a)) z * p.2 a z}
      zero_mem' := by simp
      add_mem' a b := ⟨fun i => add_mem (a.1 i) (b.1 i), fun z => by simp [a.2, b.2, mul_add, Finset.sum_add_distrib]⟩
      smul_mem' c _ a := ⟨fun i => Submodule.smul_mem _ c (a.1 i), fun z => by simp [a.2, Finset.mul_sum, mul_left_comm]⟩ }
  refine (exists_section G).imp fun π k f m => k f ?_
  obtain ⟨p, o, rfl⟩ := monos_le (A := G.map (.fst ..)) (fun t m => (h.onto t m).elim fun a m => ⟨(mono (.of t), fun b => if b = a then mono (.of (t - e a)) else 0),
    ⟨fun b => by dsimp only; split; exacts [mono_mem m, zero_mem _], fun z => by simp [ite_apply, ← Shtuka.mono_add]⟩, rfl⟩) m
  exact ⟨p.2, o⟩

theorem Reps.ratio (h : Reps (lat k γ) Λ e) : ∃ C > 0, ∀ U, Descends (lat k γ) U → ∀ g : σ → _, (∀ a, g a ∈ monos (lat k γ)) →
    (∀ V, ∀ t ≥ 0, (∀ a, Ratio U V t (g a)) → Ratio U V (t * C) fun z => ∑ a, mono (.of (e a)) z * g a z) ∧
      ((∀ z ∈ U, ∑ a, mono (.of (e a)) z * g a z = 0) → ∀ a, ∀ z ∈ U, g a z = 0) :=
  h.separate.imp fun C ⟨p, H⟩ => ⟨p, fun U d g m => ⟨fun V t q r B o l z i => sum_le (by positivity) fun a => by
    simpa [mul_assoc] using r a _ (by positivity) (H U d g m B o l a) z i, by simpa using H U d g m 0 le_rfl⟩⟩

theorem Reps.induce (h : Reps (lat k γ) Λ e) (u : Descends (lat k γ) U) (w : Descends (lat k γ) V) : ∃ C > 0, ∀ D, ∀ t ≥ 0,
    (Upper (monos (lat k γ)) U V D t → Upper (monos Λ) U V (card σ * D) (t * C)) ∧ (Lower (monos (lat k γ)) U V D t → Lower (monos Λ) U V (card σ * D) (t * C)) := by
  refine h.ratio.imp fun C => .imp_right fun H D t p => ?_
  have E := LinearEquiv.ofFinrankEq (R := Cl) (σ → Fin D → Cl) (Fin (card σ * D) → Cl) (by simp [Module.finrank_pi_fintype])
  refine ⟨fun ⟨j, b⟩ => ?_, fun ⟨s, b⟩ => ?_⟩
  · obtain ⟨π, a⟩ := h.span
    refine ⟨E.toLinearMap ∘ₗ j.compLeft σ ∘ₗ π, fun f m z => ?_⟩
    rw [funext (a f m).2]
    exact (H U u _ (a f m).1).1 V t p fun i => b _ ((a f m).1 i) (congrFun (E.map_eq_zero_iff.1 z) i)
  refine ⟨⟨⟨fun v z => ∑ a, mono (.of (e a)) z * s (E.symm v a) z, fun _ _ => by ext; simp [mul_add, Finset.sum_add_distrib]⟩,
    fun _ _ => by ext; simp [Finset.mul_sum, mul_left_comm]⟩, fun v => ⟨?_, (H V w _ fun _ => (b _).1).1 U t p fun _ => (b _).2.1, fun z =>
      E.symm.map_eq_zero_iff.1 (funext fun a => (b _).2.2 ((H U u _ fun _ => (b _).1).2 z a))⟩⟩
  have := (monos Λ).sum_mem (t := .univ) fun a _ => monos_le (A := (monos Λ).comap (LinearMap.mulLeft Cl (mono (.of (e a))))) (fun t m =>
    Submodule.subset_span ⟨_, Λ.add_mem (h.mem a) (h.le m), funext fun z => z.mono_add (.of (e a)) (.of t)⟩) (b (E.symm v a)).1
  rwa [Finset.sum_fn] at this

end SteinbergForms.Filling.Cells.Mass
