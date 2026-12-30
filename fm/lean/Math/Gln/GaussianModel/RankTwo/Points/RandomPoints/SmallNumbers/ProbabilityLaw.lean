import Gln.GaussianModel.RankTwo.Points.RandomPoints.SmallNumbers.Size

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations Maass Lattices Planes Finset Filter Topology NumberField Polynomial Function RankTwoForms.Points.Small
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Motives.Fields (layer layer_mono exists_mem_layer)
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L)

theorem Small.exists_roots {κ : Type} [Finite κ] {f : κ → FldInt[X]} {n} (p : 0 < n) (d : ∀ k, (f k).natDegree = n) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (e : K →+* Qbar) (g : Fld →+* K) (ρ : κ → Fin n → K),
      e.comp g = datum.emb ∧ ∀ k, Roots g (f k) (ρ k) := by
  have (k : κ) : ∃ ρ : Fin n → Qbar, Roots datum.emb (f k) ρ := by
    have s := IsAlgClosed.splits ((f k).map intEmb)
    have i : Injective intEmb := datum.emb.injective.comp RingOfIntegers.coe_injective
    obtain ⟨l, e⟩ : ∃ l : List Qbar, ((f k).map intEmb).roots = l := ⟨_, (Multiset.coe_toList _).symm⟩
    obtain rfl : n = l.length := by rw [← d k, ← natDegree_map_eq_of_injective i, s.natDegree_eq_card_roots, e]; rfl
    refine ⟨l.get, ne_zero_of_natDegree_gt (d k ▸ p), s.eq_prod_roots.trans ?_⟩
    rw [e, leadingCoeff_map_of_injective i]
    exact congrArg _ (Fin.prod_univ_fun_getElem l (X - C ·)).symm
  choose ρ h using this
  have mem x : ∀ᶠ N in atTop, x ∈ layer N := (exists_mem_layer x).elim fun N m => (eventually_ge_atTop N).mono fun _ l => layer_mono l m
  let b := Module.finBasis ℚ Fld
  obtain ⟨N, m, m'⟩ := ((eventually_all.2 fun k => eventually_all.2 fun i => mem (ρ k i)).and (eventually_all.2 fun i => mem (datum.emb (b i)))).exists
  refine ⟨layer N, _, inferInstance, algebraMap .., datum.emb.codRestrict (layer N) fun x => ?_, fun k i => ⟨_, m k i⟩, rfl, fun k => (roots_map (algebraMap _ Qbar)).1 (h k)⟩
  rw [← b.sum_repr x, map_sum]
  exact sum_mem fun i _ => by rw [Rat.smul_def, map_mul, map_ratCast]; exact mul_mem (SubfieldClass.ratCast_mem ..) (m' i)

theorem Small.exists_law : ∃ C > 0, ∀ᶠ P : ℕ in atTop, ∃ σ : {σ : Weight Qbar // σ.IsMean ∧ σ.IsFinite},
    (∀ᶠ z in σ.1.ae, ∀ B (s w : Leg), (w : ℝ) ≤ s → Problem.Size ⟨B, s, w, z⟩ (C * s * (Real.log (size B) + |Real.log (s / w / P)|))) ∧
    ∀ (p : RayPrime) J, P < p → p ≤ 2 * P → P ^ 2 * p.1 ^ J ≤ 2 ^ P → ∃ (κ : Type) (_ : Fintype κ) (V : κ → L.Div),
      Moduli W .univ V ∧ ∑ k, V k = power W p 1 ∧ ∀ k, ∃ r : Qbar → Fin (p.1 ^ J),
        (∀ ρ, σ.1.prob {z | r z = ρ} ≤ Real.exp (1 / P) / p.1 ^ J) ∧ ∀ᶠ z in σ.1.ae, Agree W (V k) p J z (r z : ℕ) := by
  obtain ⟨D, d, H⟩ := exists_smallNumber
  obtain ⟨C, c, size⟩ := Small.exists_size d
  refine ⟨C, c, ?_⟩
  filter_upwards [H, eventually_ge_atTop 1] with P ⟨n, κ, _, f, S⟩ big
  obtain ⟨K, _, _, e, g, ρ, comp, h⟩ := Small.exists_roots S.pos S.natDegree
  have := S.nonempty; have := NeZero.of_pos S.pos
  refine ⟨⟨(Weight.uniform (κ × Fin n)).map fun z => e (ρ z.1 z.2), inferInstance, inferInstance⟩, ?_⟩
  simp only [Weight.ae_map, eventually_map]
  refine ⟨.of_forall fun z => size comp big S (h _) _, fun p J a b l => ?_⟩
  obtain ⟨T, lies, m, sum⟩ := exists_parts W comp p
  refine ⟨T, _, _, m, sum, fun ⟨𝔭, t⟩ => ?_⟩
  obtain ⟨r, inj, root, few⟩ := S.large p.split a b
  obtain ⟨φ, norm⟩ := exists_padic 𝔭 (below_of_under 𝔭 (lies 𝔭 t) p.absNorm_above p.2)
  choose π eq using fun k => (h k).exists_perm 𝔭 (p := p.split) ((lies 𝔭 t).trans p.ideal_split.symm) norm (r := fun i => r k i)
    (Subtype.val_injective.comp (inj k)) fun i => (aeval_algebraMap_apply_eq_algebraMap_eval (A := ℚ_[p.1]) (r k i) _).trans (by rw [root, map_zero])
  obtain ⟨x, k⟩ : ∃ x : Qbar → ℤ_[p.1], ∀ k i, x (e (ρ k i)) = r k (π k i) :=
    ⟨fun z => invFun (fun x : ℤ_[p.1] => φ x) (FinitePlace.embedding 𝔭 (invFun e z)), fun k i => by
      simp only [leftInverse_invFun e.injective _, eq]; exact leftInverse_invFun (α := ℤ_[p.1]) (φ.injective.comp Subtype.val_injective) _⟩
  refine ⟨fun z => ⟨_, (x z).appr_lt J⟩, fun y => ?_, .of_forall fun z => agree W 𝔭 e (below_of_under 𝔭 (lies 𝔭 t) p.absNorm_above p.2) norm (by rw [k, eq]) J⟩
  obtain rfl | j := J.eq_zero_or_pos
  · exact (Weight.prob_le_one ..).trans (by simp)
  grw [Weight.prob_map, Set.preimage_ofPred_eq, Weight.uniform, Weight.prob_ofFinset, sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
    div_le_div_iff₀ (mod_cast Fintype.card_pos) (pow_pos (prime_pos _) _), Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← few J j l y,
    card_le_card_of_injOn _ (fun z m => ?_) (Equiv.prodCongrRight π).injective.injOn]
  exact mem_filter.2 ⟨mem_univ _, by simp only [← (mem_filter.1 m).2, k]; rfl⟩

theorem nonempty_smallNumbers : Nonempty (SmallNumbers W) := by
  obtain ⟨C, c, H⟩ := Small.exists_law W
  obtain ⟨σ, H⟩ := H.choice
  have := fun P => (σ P).2.1; have := fun P => (σ P).2.2
  refine (fun parts => ⟨{ law P := σ P, size := ⟨C, c, H.mono fun _ h => h.1⟩, parts, scattered ε e := ?_ }⟩) fun J ε e => ?_
  swap
  · filter_upwards [parts 2 1 one_pos, eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually_le_const e,
      tendsto_natCast_atTop_atTop.eventually ((RayPrime.tendsto_window one_le_two).eventually_ne (Real.log_pos one_lt_two).ne')] with P h o l n z
    obtain ⟨p, m⟩ := nonempty_of_sum_ne_zero n
    obtain ⟨b, a⟩ : p.1 ≤ 2 * P ∧ P < p.1 := by rify; simpa using m
    obtain ⟨κ, _, V, -, s, h⟩ := h p a b
    obtain ⟨k, -⟩ := nonempty_of_sum_ne_zero (s.trans_ne fun e => (modulus_power (W := W) (p := p) one_pos).pos.ne' (by rw [e, map_zero]))
    obtain ⟨r, h, -⟩ := h k
    refine (Weight.prob_mono _ (by simp)).trans ((h (r z)).trans ?_)
    grw [← l, ← a]; exact le_of_eq (by ring)
  filter_upwards [H, ((tendsto_pow_const_div_const_pow_of_one_lt (2 + J) one_lt_two).const_mul (2 ^ J)).eventually_le_const (u := 1) (by simp),
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).rexp.eventually_le_const (u := 1 + ε) (by simpa)] with P h l k p a b
  obtain ⟨κ, _, V, m, s, h⟩ := h.2 p J a b (by
    rw [mul_div, div_le_one (by positivity)] at l
    grw [b]; rify; exact le_of_eq_of_le (by ring) l)
  exact ⟨κ, _, V, m, s, fun i => (h i).imp fun r h => ⟨fun ρ => by grw [h.1, k], h.2⟩⟩

end RankTwoForms.Points
