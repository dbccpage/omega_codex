import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.EulerFactors.Statement
import Gln.Reciprocity.FontaineMazur.Character.Trace.Basic

noncomputable section

open Matrix Polynomial

namespace FontaineMazurTheory.Automorphy.Sharp

variable {k G A ι : Type} [Field k] [Group G] [Group A] {r n : ℕ}

section

variable {M M' : Matrix (Fin r) (Fin r) k} {U U' : Submodule k (Fin r → k)} {Q : k[X]}

open Classical in
def traceOn (M : Matrix (Fin r) (Fin r) k) (U : Submodule k (Fin r → k)) : k :=
  if h : ∀ v ∈ U, M.mulVecLin v ∈ U then LinearMap.trace k U (M.mulVecLin.restrict h) else 0

theorem traceOn_eq (T : Module.End k U) (h : ∀ v, (T v).val = M *ᵥ v) : traceOn M U = LinearMap.trace k U T :=
  (dif_pos fun v hv => show M *ᵥ v ∈ U from h ⟨v, hv⟩ ▸ (T _).2).trans (congrArg _ (LinearMap.ext fun v => Subtype.ext (h v).symm))

theorem traceOn_pow [IsAlgClosed k] (h : HasCharpolyOn M U Q) (j : ℕ) : traceOn (M ^ j) U = (Q.roots.map (· ^ j)).sum := by
  obtain ⟨keeps, rfl⟩ := h
  rw [traceOn_eq (M.mulVecLin.restrict keeps ^ j) fun v => ?_, LinearMap.trace_eq_matrix_trace k (Module.finBasis k U),
    ← LinearMap.toMatrix_pow, Character.Linear.trace_pow, LinearMap.charpoly_toMatrix]
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← ih]; rfl

theorem charpoly_eq (h : HasCharpolyOn M U Q) (top : ∀ v, v ∈ U) : M.charpoly = Q := by
  obtain ⟨keeps, rfl⟩ := h
  rw [← (LinearEquiv.ofTop U (Submodule.eq_top_iff'.2 top)).charpoly_conj, ← charpoly_mulVecLin]; rfl

theorem hasCharpolyOn_conj (h : HasCharpolyOn M U Q) (C : GL (Fin r) k) (mem : ∀ v, C.val *ᵥ v ∈ U' ↔ v ∈ U)
    (comm : ∀ v ∈ U, M' *ᵥ C.val *ᵥ v = C.val *ᵥ M *ᵥ v) : HasCharpolyOn M' U' Q := by
  obtain ⟨keeps, rfl⟩ := h
  have onto := mulVec_surjective_iff_isUnit.2 C.isUnit
  let e : U ≃ₗ[k] U' := .ofBijective (C.val.mulVecLin.restrict fun v => (mem v).2)
    ⟨fun _ _ h => Subtype.ext (mulVec_injective_of_isUnit C.isUnit (congrArg Subtype.val h)),
      Subtype.forall.2 (onto.forall.2 fun v hv => ⟨⟨v, (mem v).1 hv⟩, rfl⟩)⟩
  refine ⟨onto.forall.2 fun v hv => ?_, (congrArg _ (LinearMap.ext (e.surjective.forall.2 fun v => ?_))).trans (e.charpoly_conj _)⟩
  · rw [mem] at hv
    rw [mulVecLin_apply, comm v hv, mem]; exact keeps v hv
  · rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]; exact Subtype.ext (comm v v.2)

end

theorem act_act (ρ : G →* GL (Fin r) k) (a b : G) (v) : (ρ a).val *ᵥ (ρ b).val *ᵥ v = (ρ (a * b)).val *ᵥ v := by simp

theorem mem_fixedVectors {ρ : G →* GL (Fin r) k} {I J : Subgroup G} {g : G} (conj : ∀ τ ∈ J, g⁻¹ * τ * g ∈ I) {v}
    (hv : v ∈ fixedVectors ρ I) : (ρ g).val *ᵥ v ∈ fixedVectors ρ J := fun τ mem => by
  rw [act_act, show τ * g = g * (g⁻¹ * τ * g) by group, ← act_act, hv _ (conj τ mem)]

private theorem trace_eq_sum [Fintype ι] [DecidableEq ι] {V : Type} {W : ι → Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [∀ t, AddCommGroup (W t)] [∀ t, Module k (W t)] [∀ t, FiniteDimensional k (W t)] (e : V ≃ₗ[k] ∀ t, W t) (T : Module.End k V) :
    ∃ D : ∀ t, Module.End k (W t), (∀ t v, D t v = e (T (e.symm (Pi.single t v))) t) ∧
      LinearMap.trace k V T = ∑ t, LinearMap.trace k _ (D t) := by
  refine ⟨fun t => (.proj t ∘ₗ e.toLinearMap) ∘ₗ (T ∘ₗ e.symm.toLinearMap ∘ₗ .single k W t), fun _ _ => rfl, ?_⟩
  rw [Finset.sum_congr rfl fun t _ => LinearMap.trace_comp_comm' _ _, ← map_sum]
  congr 1; ext v
  simp [← map_sum, Finset.univ_sum_single]

structure IsInduction (i : A →* G) (ρ : A →* GL (Fin r) k) (R : G →* GL (Fin n) k) (Φ : (Fin n → k) →ₗ[k] G → Fin r → k) : Prop where
  injective : Function.Injective Φ
  left : ∀ u a y, Φ u (i a * y) = (ρ a).val *ᵥ Φ u y
  right : ∀ u g y, Φ ((R g).val *ᵥ u) y = Φ u (y * g)
  onto : ∀ F : G → Fin r → k, (∀ a y, F (i a * y) = (ρ a).val *ᵥ F y) → ∃ u, Φ u = F

structure AreOrbits (i : A →* G) (I : Subgroup G) (φ : G) (f : ι → ℕ) (g : ι → G) (J : ι → Subgroup A) (s : ι → A) : Prop where
  normal : ∀ (m : ℕ) τ, (φ ^ m)⁻¹ * τ * φ ^ m ∈ I ↔ τ ∈ I
  pos : ∀ c, 0 < f c
  mem : ∀ c a, a ∈ J c ↔ (g c)⁻¹ * i a * g c ∈ I
  period : ∀ c, (↑(g c * φ ^ f c) : G ⧸ I) = ↑(i (s c) * g c)
  cover : ∀ x : G, ∃ (c : ι) (m : ℕ) (a : A), (x : G ⧸ I) = ↑(i a * (g c * φ ^ m))
  unique : ∀ {c c' a} {m m' : ℕ}, (↑(g c * φ ^ m) : G ⧸ I) = ↑(i a * (g c' * φ ^ m')) → c = c' ∧ m ≡ m' [MOD f c]

variable {i : A →* G} {ρ : A →* GL (Fin r) k} {R : G →* GL (Fin n) k} {Φ : (Fin n → k) →ₗ[k] G → Fin r → k} {I : Subgroup G}
  {φ x y : G} {f : ι → ℕ} {g : ι → G} {J : ι → Subgroup A} {s : ι → A}

private theorem coset_left (a : A) {b : A} (h : (x : G ⧸ I) = ↑(i b * y)) : (↑(i a * x) : G ⧸ I) = ↑(i (a * b) * y) := by
  rw [map_mul, mul_assoc]; exact congrArg (i a • ·) h

theorem IsInduction.apply_eq (h : IsInduction i ρ R Φ) (u : fixedVectors R I) {a : A} (e : (x : G ⧸ I) = ↑(i a * y)) :
    Φ u x = (ρ a).val *ᵥ Φ u y := by
  rw [← h.left, ← mul_inv_cancel_left x (i a * y), ← h.right, u.2 _ (QuotientGroup.eq.1 e)]

namespace AreOrbits

variable (o : AreOrbits i I φ f g J s)
include o

theorem coset_right (m : ℕ) : (↑(x * φ ^ m) : G ⧸ I) = ↑(y * φ ^ m) ↔ (x : G ⧸ I) = y := by
  rw [QuotientGroup.eq, QuotientGroup.eq, ← o.normal m (x⁻¹ * y)]; simp only [_root_.mul_inv_rev, mul_assoc]

theorem mem_iff (c : ι) (m : ℕ) (a : A) : a ∈ J c ↔ (↑(g c * φ ^ m) : G ⧸ I) = ↑(i a * (g c * φ ^ m)) := by
  rw [← mul_assoc, o.coset_right, QuotientGroup.eq, o.mem, mul_assoc]

theorem reduce (c : ι) (m : ℕ) : (↑(g c * φ ^ m) : G ⧸ I) = ↑(i (s c ^ (m / f c)) * (g c * φ ^ (m % f c))) := by
  suffices h : ∀ q m : ℕ, (↑(g c * φ ^ (f c * q + m)) : G ⧸ I) = ↑(i (s c ^ q) * (g c * φ ^ m)) by rw [← h, Nat.div_add_mod]
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    intro m
    rw [Nat.mul_succ, add_assoc, ih, pow_succ]
    exact coset_left _ (by rw [pow_add, ← mul_assoc, ← mul_assoc, o.coset_right, o.period])

theorem exists_equiv (h : IsInduction i ρ R Φ) : ∃ e : fixedVectors R I ≃ₗ[k] ∀ t : Σ c, Fin (f c), fixedVectors ρ (J t.1),
    ∀ u t, (e u t).val = Φ u (g t.1 * φ ^ t.2.val) := by
  have cover (x : G) : ∃ (t : Σ c, Fin (f c)) (a : A), (x : G ⧸ I) = ↑(i a * (g t.1 * φ ^ t.2.val)) :=
    let ⟨c, m, a, e⟩ := o.cover x
    ⟨⟨c, m % f c, Nat.mod_lt _ (o.pos c)⟩, _, e.trans (coset_left a (o.reduce c m))⟩
  choose t a cover using cover
  refine ⟨.ofBijective (LinearMap.pi fun t : Σ c, Fin (f c) => (LinearMap.proj (g t.1 * φ ^ t.2.val) ∘ₗ Φ).restrict
    (p := fixedVectors R I) (q := fixedVectors ρ (J t.1)) fun u hu a ha =>
    (h.apply_eq ⟨u, hu⟩ ((o.mem_iff t.1 t.2 a).1 ha)).symm) ⟨fun u u' e => ?_, fun v => ?_⟩, fun _ _ => rfl⟩
  · refine Subtype.ext (h.injective (funext fun x => ?_))
    rw [h.apply_eq u (cover x), h.apply_eq u' (cover x)]
    exact congrArg (fun v => _ *ᵥ (v (t x)).val) e
  have same {t t' : Σ c, Fin (f c)} {a a'} (e : (↑(i a * (g t.1 * φ ^ t.2.val)) : G ⧸ I) = ↑(i a' * (g t'.1 * φ ^ t'.2.val))) :
      (ρ a).val *ᵥ v t = (ρ a').val *ᵥ v t' := by
    replace e := coset_left a⁻¹ e
    rw [map_inv, inv_mul_cancel_left] at e
    obtain rfl : t = t' := by
      obtain ⟨c, m⟩ := t; obtain ⟨c', m'⟩ := t'
      obtain ⟨rfl : c = c', mod⟩ := o.unique e
      exact congrArg _ (Fin.ext (mod.eq_of_lt_of_lt m.2 m'.2))
    rw [← mul_inv_cancel_left a a', ← act_act, (v t).2 _ ((o.mem_iff _ _ _).2 e)]
  obtain ⟨u, hu⟩ := h.onto (fun x => (ρ (a x)).val *ᵥ v (t x)) fun b x =>
    (same ((cover _).symm.trans (coset_left b (cover x)))).trans (act_act ..).symm
  refine ⟨⟨u, fun τ mem => h.injective (funext fun x => ?_)⟩, funext fun t' => Subtype.ext ((congrFun hu _).trans ?_)⟩
  · rw [h.right, hu]
    exact same (by rw [← cover, ← cover, QuotientGroup.mk_mul_of_mem _ mem])
  · exact (same (a' := 1) (t' := t') (by rw [← cover, map_one, one_mul])).trans (by simp)

theorem traceOn_eq [Fintype ι] (h : IsInduction i ρ R Φ) (j : ℕ) : traceOn (R (φ ^ j)).val (fixedVectors R I) =
    ∑ c, f c * if f c ∣ j then traceOn ((ρ (s c)).val ^ (j / f c)) (fixedVectors ρ (J c)) else 0 := by
  classical
  obtain ⟨e, he⟩ := o.exists_equiv h
  let T : Module.End k (fixedVectors R I) := (R (φ ^ j)).val.mulVecLin.restrict fun _ => mem_fixedVectors fun τ => (o.normal j τ).2
  obtain ⟨D, hD, sum⟩ := trace_eq_sum e T
  rw [Sharp.traceOn_eq T fun _ => rfl, sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => (Finset.sum_eq_card_nsmul fun m _ => ?_).trans (by rw [Finset.card_fin, nsmul_eq_mul])
  have value (m' : Fin (f c)) (mod : (m + j) % f c = m') (v) : (D ⟨c, m⟩ v).val =
      (ρ (s c)).val ^ ((m + j) / f c) *ᵥ (Pi.single (M := fun t : Σ c, Fin (f c) => fixedVectors ρ (J t.1)) ⟨c, m⟩ v ⟨c, m'⟩).val := by
    rw [hD, he]
    refine (h.right ..).trans ?_
    rw [Submodule.subtype_apply, mul_assoc, ← pow_add, h.apply_eq _ (o.reduce c _), mod, ← he _ ⟨c, m'⟩, e.apply_symm_apply,
      map_pow, Units.val_pow_eq_pow_val]
  have iff : (m + j) % f c = m ↔ f c ∣ j := by rw [← Nat.add_modEq_left_iff (a := m), Nat.ModEq, Nat.mod_eq_of_lt m.2]
  split_ifs with d
  · refine (Sharp.traceOn_eq _ fun v => ?_).symm
    rw [value m (iff.2 d), Pi.single_eq_same, Nat.add_div_of_dvd_left d, Nat.div_eq_of_lt m.2, zero_add]
  · rw [show D ⟨c, m⟩ = 0 from LinearMap.ext fun v => Subtype.ext ?_, map_zero]
    rw [value ⟨_, Nat.mod_lt _ (o.pos c)⟩ rfl, Pi.single_eq_of_ne fun e => d (iff.1 (congrArg (·.2.val) e))]
    exact mulVec_zero _

end AreOrbits

end FontaineMazurTheory.Automorphy.Sharp
