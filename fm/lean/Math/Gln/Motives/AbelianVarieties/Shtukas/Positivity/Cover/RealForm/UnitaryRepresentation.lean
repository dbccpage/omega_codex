import Gln.Motives.AbelianVarieties.Covers.Curve.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.RealForm.WeilMatrices
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.RealForm.InducedMotiveOrder
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.RealForm.InducedUnitary

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ShtukaTheory.Positive.Realise
open Filter MeasureTheory Set Matrix AbelianMotives
open AbelianMotives.Cloth (Realised Almost above)
open GaussianFoundations (Lin Sheaves Places Flow)
open GaussianFoundations.Motives (IsFrobenius IsFrobMod inertia)
open GaussianFoundations.Crossings
open ShtukaTheory.Positive.Cover (URep)

def emb₂ : ℚ_[2] →+* ℂ := emb.comp (algebraMap ℚ_[2] _)

section
variable (m : Motive) {p : ℕ} {σ τ : GalQ} (hp : p.Prime) (hS : p ∉ m.V.S)
include hp hS

theorem inertia_le_G : inertia p ≤ m.V.G := by
  obtain ⟨k, _, S, G, -, -, good⟩ := exists_good_system m
  exact G ▸ (good p hp hS).inertia_le

theorem char_congr (h : τ⁻¹ * σ ∈ inertia p) (a b : GalQ) (j : ℕ) : char m (a * σ ^ j * b) = char m (a * τ ^ j * b) := by
  obtain ⟨k, _, S, -, e, -, good⟩ := exists_good_system m
  rw [← e]
  exact GaussianFoundations.SlidingFunctions.Systems.eq_of_mk_eq (GaussianFoundations.SlidingFunctions.Systems.Links.good_iff.1 (good p hp hS)).2.3 (by simp [QuotientGroup.eq.2 h])

theorem finite_traces : {x : ℕ → ℚ_[2] | ∃ σ, IsFrobMod p σ ∧ ∀ j, char m (σ ^ j) = x j}.Finite := by
  obtain ⟨t, ht, -⟩ := exists_transversal m
  obtain ⟨F, f⟩ := GaussianFoundations.Motives.exists_isFrobenius hp
  refine (finite_range fun a j => char m ((t a)⁻¹ * F ^ j * t a)).subset ?_
  rintro x ⟨σ, s, e⟩
  obtain ⟨g, i⟩ := f.mod.exists_conj hp s
  obtain ⟨a, k, -⟩ := ht g⁻¹
  refine ⟨a, funext fun j => ?_⟩
  have := char_congr m hp hS i 1 1 j
  rw [one_mul, mul_one, one_mul, mul_one, conj_pow] at this
  have q : (t a)⁻¹ * F ^ j * t a = (t a)⁻¹ * g⁻¹ * (g * F ^ j * g⁻¹) * ((t a)⁻¹ * g⁻¹)⁻¹ := by group
  change char m ((t a)⁻¹ * F ^ j * t a) = x j
  rw [← e, this, q, char_conj m k]

end

theorem weight_eq (m : Motive) {k : IntermediateField ℚ Qbar} [NumberField k] {S : GaussianFoundations.SlidingFunctions.System k 2}
    (G : k.fixingSubgroup = m.V.G) (e : S.f = char m) (good : ∀ p : ℕ, p.Prime → p ∉ m.V.S → S.Good p)
    {s : Multiset (GaussianFoundations.SlidingFunctions.Motive S emb₂)} (sum : ∀ σ, emb₂ (S.ρ σ).trace = (s.map fun U => (U.ρ σ).trace).sum)
    {U} (mem : U ∈ s) {w : ℤ} (h : U.HasWeight w) : w = 2 := by
  obtain ⟨F, ⟨p, hp, n, f⟩, inG⟩ := (GaussianFoundations.SlidingFunctions.Systems.Densities.chebotarev (Q := fun p => p ∉ m.V.S)
    (GaussianFoundations.SlidingFunctions.Systems.usual_of_eventually ((eventually_notMem m).mono fun _ n _ => n))).exists_mem_open m.V.isOpen_G ⟨1, one_mem _⟩
  obtain ⟨P, W⟩ := exists_isWeil m hp n f inG
  obtain ⟨𝔭, norm, fr⟩ := GaussianFoundations.SlidingFunctions.Systems.exists_degree_one hp f (G.ge inG)
  have roots : P.aroots ℂ = s.bind fun U => (U.ρ ⟨F, G.ge inG⟩).charpoly.roots := Weights.Rep.multiset_eq_of_sum_pow fun j => by
    obtain ⟨u, a, b⟩ := W.trace j
    have c : (S.ρ (⟨F, G.ge inG⟩ ^ j)).trace = u := ((dite_eq_left (pow_mem (G.ge inG) j)).symm.trans (congrFun e (F ^ j))).trans a
    rw [b, Multiset.map_bind, Multiset.sum_bind, ← map_intCast emb₂, ← c, sum]
    simp only [sum_roots, map_pow]
  obtain ⟨z, hz⟩ : ∃ z, z ∈ (U.ρ ⟨F, G.ge inG⟩).charpoly.roots := Multiset.card_pos_iff_exists_mem.1 (by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact U.irreducible.1)
  have a := h 𝔭 _ ⟨p, good p hp n, by rw [← norm]; exact 𝔭.asIdeal.absNorm_mem⟩ fr z hz
  rw [W.norm z (roots ▸ Multiset.mem_bind.2 ⟨U, mem, hz⟩), norm] at a
  have one : (1 : ℝ) < p := mod_cast hp.one_lt
  have b : (1 : ℝ) = w / 2 := (Real.rpow_right_inj (by positivity) one.ne').1 (by rwa [Real.rpow_one])
  have c : (w : ℝ) = 2 := by linarith
  exact_mod_cast c

variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {𝒵 : Flow} {c : GaussianFoundations.Curve L 𝒵} {γ : 𝒵 →ₜ* GalQ}

theorem ae_conj [Arith c] {p : Nat.Primes} {A : Set 𝒵} (cl : IsClosed A)
    (h : ∀ᵐ v ∂above c p, ∀ u ∈ c.stab v, 𝒵.pos u = Real.log p → u ∈ A) (g : 𝒵) :
    ∀ᵐ v ∂above c p, ∀ u ∈ c.stab v, 𝒵.pos u = Real.log p → g * u * g⁻¹ ∈ A := by
  rw [Cloth.ae_above_iff] at h ⊢
  have P := log_pos p
  have me : MeasurableSet (level 𝒵 (Real.log p) \ A) := (measurableSet_level _).diff cl.measurableSet
  have cont : Continuous fun z : 𝒵 => g * z * g⁻¹ := by fun_prop
  have z : c.κTotal (level 𝒵 (Real.log p) \ A) = 0 := by
    rw [total_apply c me]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h, ae_over c p] with v e o
    obtain z | z := (ord_nonneg c p v).eq_or_lt
    · exact measure_mono_null sdiff_subset ((measureReal_eq_zero_iff ((c.radon_κ v).level P.ne')).1 (by simp [← log_mul_ord, ← z]))
    · exact measure_mono_null (fun u k n => k.2 (e z u n k.1)) (o z).ae_mem
  rw [← c.crosses_total.conj g, Measure.map_apply cont.measurable me] at z
  filter_upwards [ae_null c (cont.measurable me) z, ae_over c p] with v z o pos u m e
  have h := o pos
  refine by_contra fun no => (h.pos m (fun z => one_notMem_level P.ne' (z ▸ e)) ?_).ne' z
  filter_upwards [(cl.preimage cont).compl_mem_nhds no, 𝒵.continuous_pos.continuousAt.eventually (eventually_abs_sub_lt _ P)]
    with z no lt k
  exact ⟨by simpa [e, sub_eq_zero] using h.length.short _ (div_mem k m) (by simpa), no⟩

theorem ae_isFrobMod [Arith c] (h : GaussianFoundations.Motives.Conductors.Matches γ c) (p : Nat.Primes) :
    ∀ᵐ v ∂above c p, ∀ u ∈ c.stab v, 𝒵.pos u = Real.log p → IsFrobMod p (γ u) := by
  rw [Cloth.ae_above_iff]
  filter_upwards [GaussianFoundations.Motives.Conductors.AllPrimes.out h, ae_over c p] with v a o pos u m e
  obtain ⟨σ, f, k⟩ := a p p.2 (o pos).length
  exact ⟨σ, f, k u m e⟩

variable (𝒵) in
@[reducible] def phases : QGroup where
  carrier := 𝒵.ker
  left := ⟨fun a => .of_dist_eq fun x y => dist_mul_left a.1 x.1 y.1⟩
  right := ⟨fun a => .of_dist_eq fun x y => dist_mul_right x.1 y.1 a.unop.1⟩

def phase : 𝒵 →* phases 𝒵 := 𝒵.phase.codRestrict 𝒵.ker 𝒵.pos_phase

theorem coe_phase (z : 𝒵) : (phase z).1 = 𝒵.phase z := rfl
theorem continuous_phase : Continuous (phase : 𝒵 → phases 𝒵) := 𝒵.continuous_phase.subtype_mk _
theorem phase_coe (g : phases 𝒵) : phase g.1 = g := Subtype.ext (by rw [coe_phase, 𝒵.phase_apply, 𝒵.mem_ker.1 g.2]; simp)
theorem phase_real (x : ℝ) : phase (𝒵.real x) = 1 := Subtype.ext (by rw [coe_phase, 𝒵.phase_apply, 𝒵.pos_real, 𝒵.real_neg]; exact inv_mul_cancel _)
theorem map_phase (z : 𝒵) : γ (phase z).1 = γ z := by rw [coe_phase, 𝒵.phase_apply]; simp

theorem exists_sum (real : Realised c γ) {k : IntermediateField ℚ Qbar} [NumberField k] {S : GaussianFoundations.SlidingFunctions.System k 2} {ι}
    {O : OpenSubgroup (phases 𝒵)} (mem : ∀ g ∈ O, γ g.1 ∈ k.fixingSubgroup) (s : Multiset (GaussianFoundations.SlidingFunctions.Motive S ι))
    (two : ∀ U ∈ s, ∀ w, U.HasWeight w → w = 2) : ∃ π : URep (part O), (s ≠ 0 → Nonempty π.ι) ∧
      Almost c fun p u => ∀ (n : ℕ) (g : part O) (σ : k.fixingSubgroup), g.1 = phase (u ^ n) → σ = γ (u ^ n) →
        (p : ℂ) ^ n * (π.σ g).trace = (s.map fun U => (U.ρ σ).trace).sum := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨⟨Empty, 1, continuous_const, by simp⟩, by simp, .of_forall fun _ => .of_forall (by simp)⟩
  | cons U s ih =>
    obtain ⟨b, -, hb⟩ := ih fun U h => two U (Multiset.mem_cons_of_mem h)
    obtain ⟨w, π, wt, h⟩ := real k S ι U
    obtain rfl := two U (Multiset.mem_cons_self ..) w wt
    let j : part O →* (𝒵.ker ⊓ k.fixingSubgroup.comap γ.toMonoidHom : Subgroup 𝒵) :=
      (𝒵.ker.subtype.comp O.toSubgroup.subtype).codRestrict _ fun g => ⟨g.1.2, mem g.1 g.2⟩
    have cj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    obtain ⟨a, ca, ia, ha⟩ : ∃ a : part O →* Matrix (Fin U.d) (Fin U.d) ℂ, Continuous a ∧ (∀ g, a g⁻¹ = (a g)ᴴ) ∧ ∀ g, a g = (π (j g)).1 :=
      ⟨(unitaryGroup _ ℂ).subtype.comp (π.toMonoidHom.comp j), continuous_subtype_val.comp ((map_continuous π).comp cj),
        fun g => congrArg Subtype.val (map_inv (π.toMonoidHom.comp j) g), fun _ => rfl⟩
    refine ⟨⟨Fin U.d ⊕ b.ι, ⟨⟨fun g => fromBlocks (a g) 0 0 (b.σ g), by simp⟩, by simp [fromBlocks_multiply]⟩,
      ca.matrix_fromBlocks continuous_const continuous_const b.continuous, by simp [fromBlocks_conjTranspose, ia, b.inv]⟩,
      fun _ => ⟨.inl ⟨0, U.irreducible.1⟩⟩, ?_⟩
    filter_upwards [h, hb] with p h hb
    filter_upwards [h, hb] with v h hb u m e n g σ e₁ e₂
    have r := congrArg Multiset.sum (h u m e n (j g) σ (congrArg Subtype.val e₁) e₂)
    have ne : (p : ℂ) ≠ 0 := mod_cast p.2.ne_zero
    have d (s : Multiset ℂ) (x : ℂ) : (s.map (· / x)).sum = s.sum / x := by rw [Multiset.sum_map_div, Multiset.map_id']
    rw [d, ← ha, ← trace_eq_sum_roots_charpoly (a g), ← trace_eq_sum_roots_charpoly (U.ρ σ)] at r
    have t : (fromBlocks (a g) 0 0 (b.σ g)).trace = (a g).trace + (b.σ g).trace := by simp [Matrix.trace]
    have q : (p : ℂ) ^ n * (a g).trace = (U.ρ σ).trace := by
      rw [r]
      simp [mul_div_cancel₀ _ (pow_ne_zero n ne)]
    exact (congrArg _ t).trans ((mul_add ..).trans ((congrArg₂ _ q (hb u m e n g σ e₁ e₂)).trans
      (by rw [Multiset.map_cons, Multiset.sum_cons])))

theorem exists_unitary [Arith c] (mat : GaussianFoundations.Motives.Conductors.Matches γ c) (real : Realised c γ) (m : Motive) :
    ∃ (O : OpenSubgroup (phases 𝒵)) (π : URep (part O)), (∀ g, g ∈ O ↔ γ g.1 ∈ m.V.G) ∧ Nonempty π.ι ∧ ∀ᶠ p : Nat.Primes in cofinite,
      p.1 ∉ m.V.S ∧ ∀ g : phases 𝒵, ∀ᵐ v ∂above c p, ∀ u ∈ c.stab v, 𝒵.pos u = Real.log p → ∀ j : ℕ,
        (p : ℂ) ^ j * (extend π (g⁻¹ * phase u ^ j * g)).trace = emb₂ (char m ((γ g.1)⁻¹ * γ u ^ j * γ g.1)) := by
  obtain ⟨k, _, S, G, e, pos, good⟩ := exists_good_system m
  obtain ⟨s, sum⟩ := GaussianFoundations.Fourth.basics.motives k 2 S emb₂
  obtain ⟨O, mem⟩ : ∃ O : OpenSubgroup (phases 𝒵), ∀ g, g ∈ O ↔ γ g.1 ∈ m.V.G :=
    ⟨⟨m.V.G.comap (γ.toMonoidHom.comp 𝒵.ker.subtype), m.V.isOpen_G.preimage ((map_continuous γ).comp continuous_subtype_val)⟩,
      fun _ => .rfl⟩
  obtain ⟨π, ne, h⟩ := exists_sum real (fun g h => G.ge ((mem g).1 h)) s fun U h w => weight_eq m G e good sum h
  refine ⟨O, π, mem, ne ?_, ?_⟩
  · rintro rfl
    simpa [pos.ne'] using sum 1
  have fin : ∀ᶠ p : Nat.Primes in cofinite, p.1 ∉ m.V.S :=
    Subtype.val_injective.tendsto_cofinite.eventually m.V.S.eventually_cofinite_notMem
  filter_upwards [h, fin] with p h n
  refine ⟨n, fun g => ?_⟩
  have c₁ (j : ℕ) : Continuous fun u : 𝒵 => char m (γ u ^ j) := (continuous_char m).comp' (by fun_prop)
  have c₂ (j : ℕ) : Continuous fun u : 𝒵 => (p : ℂ) ^ j * (extend π (phase u ^ j)).trace :=
    continuous_const.mul ((continuous_extend π).comp' ((continuous_pow j).comp' continuous_phase)).matrix_trace
  have cl := (finite_traces m p.2 n).isClosed_biUnion (f := fun x => ⋂ j : ℕ,
      {u : 𝒵 | char m (γ u ^ j) = x j} ∩ {u | (p : ℂ) ^ j * (extend π (phase u ^ j)).trace = emb₂ (x j)}) fun x _ =>
    isClosed_iInter fun j => (isClosed_eq (c₁ j) continuous_const).inter (isClosed_eq (c₂ j) continuous_const)
  refine (ae_conj cl ?_ g.1⁻¹).mono fun v h u i z j => ?_
  · filter_upwards [h, ae_isFrobMod mat p] with v h f u i z
    refine mem_biUnion (x := fun j => char m (γ u ^ j)) ⟨_, f u i z, fun _ => rfl⟩ (mem_iInter.2 fun j => ⟨rfl, ?_⟩)
    have iff := mem (phase (u ^ j))
    rw [map_phase] at iff
    change _ * _ = emb₂ (char m _)
    rw [← map_pow, ← map_pow]
    by_cases b : γ (u ^ j) ∈ m.V.G
    · rw [extend_mem π (iff.2 b), h u i z j _ ⟨_, G.ge b⟩ rfl rfl, ← sum]
      exact congrArg _ ((dite_eq_left (G.ge b)).symm.trans (congrFun e _))
    · simp [extend_notMem π (mt iff.1 b), char_notMem m b, -map_pow]
  · obtain ⟨x, -, k⟩ := mem_iUnion₂.1 (h u i z)
    obtain ⟨a, b⟩ := mem_iInter.1 k j
    simp only [mem_ofPred_eq, map_mul, map_inv, conj_pow] at a b
    rw [inv_inv] at a b
    rw [phase_coe g] at b
    exact b.trans (congrArg _ a.symm)

end ShtukaTheory.Positive.Realise
