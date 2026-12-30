import Gln.GaussianModel.SteinbergForms.Unitary.Building.Kernel

noncomputable section

namespace SteinbergForms.Unitary.Building

open Minors Finset Filter Topology Function

variable [Datum] {ι : Type} (a b : ι) {ψ : LeafGroup → ℝ} {f : ℕ → LeafGroup → ℝ} {K : LeafGroup × LeafGroup → ℝ} {C : ChamberTranslates (ι × Fin 2) → ℝ}

theorem continuous_sides (x z : LocalSL) : Continuous (x * · * z) := (continuous_const_mul x).mul_const z

def between (h : ChamberTranslates (ι × Fin 2)) : LocalSL := fun i => (h (b, i))⁻¹ * h (a, i)

def locals : Submodule ℝ (ChamberTranslates (ι × Fin 2) → ℝ) where
  carrier := {C | faceStabiliser .univ ≤ periods C ∧ (∀ (y : LocalSL) h, C (y ∘ Prod.snd * h) = C h) ∧ ∃ T, IsCompact T ∧ ∀ h, between a b h ∉ T → C h = 0}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ => rfl, ∅, by simp⟩
  add_mem' := fun ⟨p, c, _, s, u⟩ ⟨q, d, _, t, v⟩ => ⟨fun _ k h => congr($(p k h) + $(q k h)), by simp [c, d], _, s.union t, by simp +contextual [u, v]⟩
  smul_mem' r _ := fun ⟨p, c, _, s, u⟩ => ⟨p.trans (periods_comp (r * ·) _), by simp [c], _, s, by simp +contextual [u]⟩

theorem locals_swap : locals a b ≤ locals b a := fun _ ⟨p, c, T, s, u⟩ => ⟨p, c, T⁻¹, s.inv, fun h z => u h (by simpa [Pi.inv_def, between] using! z)⟩

variable [DecidableEq ι]

def poincare (ψ : LeafGroup → ℝ) (C : ChamberTranslates (ι × Fin 2) → ℝ) : Form ι := fun h g => ∑' γ, ψ (shift (g a) (g b) γ) * C (mats (Pi.mulSingle a γ) * h)

variable (f K) in
structure IsPair : Prop extends IsKernel f K where
  ne : a ≠ b
  all (i) : i = a ∨ i = b

variable {a b}

theorem isModule_locals : IsModule (locals a b) where
  level _ h := h.1
  stable s C := fun ⟨p, c, T, t, u⟩ => ⟨(faceStabiliser_anti (Set.subset_univ _)).trans (periods_mean p s), by simp only [mean_apply, mul_assoc, c, implies_true],
    _, isCompact_iUnion fun x => t.image (f := fun y => curry (step s x) b * y * (curry (step s x) a)⁻¹) (continuous_sides _ _), fun h z => by
      rw [mean_apply, sum_eq_zero, smul_zero]
      exact fun x _ => u _ fun k => z (Set.mem_iUnion.2 ⟨x, _, k, funext fun i => by simp [between, mul_assoc]⟩)⟩

namespace IsPair

variable (h : IsPair a b f K)
include h

theorem swap : IsPair b a (fun i u => f i u⁻¹) (K ∘ Prod.swap) := ⟨h.toIsKernel.swap, h.ne.symm, fun i => (h.all i).symm⟩

theorem eq_single (p : C ∈ locals a b) (δ : ι → Γ) (x) : C (mats δ * x) = C (mats (Pi.mulSingle a ((δ b)⁻¹ * δ a)) * x) := by
  refine (congrArg C (funext fun (c, i) => ?_)).trans (p.2.1 (Γ.toSL (δ b)) _)
  obtain rfl | rfl := h.all c <;> simp [mats_apply, h.ne.symm, mul_assoc]

theorem poincare_smul (p : C ∈ locals a b) (δ : ι → Γ) (x g) : poincare a b ψ C (mats δ * x) (δ • g) = poincare a b ψ C x g := by
  refine (((Equiv.mulLeft (δ b)).trans (.mulRight (δ a)⁻¹)).tsum_eq _).symm.trans (tsum_congr fun γ => congrArg₂ _ (congrArg ψ (shift_smul ..)) ?_)
  rw [← mul_assoc, ← map_mul, h.eq_single p]; simp [h.ne.symm]

theorem poincare_swap (p : C ∈ locals a b) : poincare b a (fun u => ψ u⁻¹) C = poincare a b ψ C := funext₂ fun x g =>
  (tsum_congr fun γ => by rw [h.eq_single p]; simp [h.ne, shift, mul_assoc]).trans ((Equiv.inv Γ).tsum_eq _)

theorem hasSum (p : C ∈ locals a b) (i x g) : HasSum (fun γ => f i (shift (g a) (g b) γ) * C (mats (Pi.mulSingle a γ) * x)) (poincare a b (f i) C x g) := by
  obtain ⟨T, t, u⟩ := p.2.2
  refine (summable_of_hasFiniteSupport <| (SteinbergForms.Lam.finite_toGc ((h.bump i).2.image (f := (g b * · * (g a)⁻¹)) (by fun_prop))
    (t.image (f := (curry x b * · * (curry x a)⁻¹)) (continuous_sides _ _))).subset fun γ z => ?_).hasSum
  exact ⟨⟨_, subset_tsupport _ (left_ne_zero_of_mul z), by simp [shift, mul_assoc]⟩, _, not_imp_comm.1 (u _) (right_ne_zero_of_mul z),
    funext fun i => by simp [between, mats_apply, h.ne.symm]⟩

theorem tendsto_one (p : C ∈ locals a b) {t : Finset Coset} (sub : ∀ γ : Γ, C (mats (Pi.mulSingle a γ)) ≠ 0 → ↑γ ∈ t) (g) :
    Tendsto (fun i => poincare a b (f i) C 1 g) atTop (𝓝 (∑ q ∈ t, K (g a, q.out⁻¹ • g b) * C (mats (Pi.mulSingle a q.out)))) := by
  refine (tendsto_finsetSum t fun q _ => (h.lim.tendsto_at _).mul_const _).congr fun i => ?_
  simp only [poincare, mul_one]
  refine (hasSum_cosets (h.bump i).2 (fun δ k γ => ?_) sub ..).tsum_eq.symm
  simp only [Pi.mulSingle_mul, map_mul]
  exact p.1 (fixes_of_deep (fun c => by rw [Pi.mulSingle_apply]; split; exacts [k, by simp]) _) _

theorem exists_cosets (p : C ∈ locals a b) : ∃ t : Finset Coset, ∀ γ : Γ, C (mats (Pi.mulSingle a γ)) ≠ 0 → ↑γ ∈ t := by
  obtain ⟨T, t, u⟩ := p.2.2
  have e {γ δ : Γ} : (Γ.toSL γ : LocalSL ⧸ deep.1) = Γ.toSL δ ↔ (γ : Coset) = δ := by simp [QuotientGroup.eq]
  have f := (finite_cosets deep.isOpen t).preimage (f := fun q : Coset => ↑(Γ.toSL q.out)) fun p _ q _ k => by simpa using e.1 k
  refine ⟨f.toFinset, fun γ z => f.mem_toFinset.2 ⟨Γ.toSL γ, ?_, e.2 (by simp)⟩⟩
  convert not_imp_comm.1 (u _) z; ext1; simp [between, mats_apply, h.ne.symm]

variable [Fintype ι]

theorem exists_limit (C : locals a b) (x g) : ∃ r, Tendsto (fun i => poincare a b (f i) C x g) atTop (𝓝 r) := by
  obtain ⟨δ, e⟩ := exists_mats x
  refine ⟨_, (h.tendsto_one C.2 (h.exists_cosets C.2).choose_spec (δ • g)).congr fun i => ?_⟩
  rw [← h.poincare_smul C.2 δ x]; simp only [poincare, mul_one, C.2.1 e _]

def form : locals a b →ₗ[ℝ] Form ι :=
  have t (C x g) := (h.exists_limit C x g).choose_spec
  { toFun C x g := (h.exists_limit C x g).choose
    map_add' C D := funext₂ fun x g => tendsto_nhds_unique (t ..) <| ((t C x g).add (t D x g)).congr fun i =>
      (((h.hasSum C.2 i x g).add (h.hasSum D.2 i x g)).congr_fun fun _ => mul_add ..).tsum_eq.symm
    map_smul' r C := funext₂ fun x g => tendsto_nhds_unique (t ..) <| ((t C x g).const_mul r).congr fun i =>
      tsum_mul_left.symm.trans (tsum_congr fun _ => mul_left_comm ..) }

theorem tendsto (C : locals a b) (x g) : Tendsto (fun i => poincare a b (f i) C x g) atTop (𝓝 (h.form C x g)) := (h.exists_limit C x g).choose_spec

theorem form_one (C : locals a b) {t : Finset Coset} (sub : ∀ γ : Γ, C.1 (mats (Pi.mulSingle a γ)) ≠ 0 → ↑γ ∈ t) :
    h.form C 1 = fun g => ∑ q ∈ t, K (g a, q.out⁻¹ • g b) * C.1 (mats (Pi.mulSingle a q.out)) :=
  funext fun g => tendsto_nhds_unique (h.tendsto ..) (h.tendsto_one C.2 sub g)

theorem form_mean (s C) : h.form (isModule_locals.op s C) = mean s (h.form C) := funext₂ fun x g => by
  rw [mean_apply, Pi.smul_apply, Finset.sum_apply]
  refine tendsto_nhds_unique (h.tendsto ..) (((tendsto_finsetSum _ fun t _ => h.tendsto C _ g).const_smul _).congr fun i => ?_)
  refine (((hasSum_sum fun t _ => h.hasSum C.2 i _ g).const_smul _).congr_fun fun γ => ?_).tsum_eq.symm
  simp only [IsModule.op_val, mean_apply, mul_smul_comm, mul_sum, mul_assoc]

theorem isForm (φ : h.form.range) : IsForm φ.1 := by
  obtain ⟨_, C, rfl⟩ := φ
  refine ⟨fun y k x => funext fun g => tendsto_nhds_unique (h.tendsto ..) ?_, fun δ x g => tendsto_nhds_unique (h.tendsto ..) ?_, ?_⟩
  · simpa only [poincare, ← mul_assoc, C.2.1 k _] using h.tendsto C x g
  · simpa only [h.poincare_smul C.2] using h.tendsto C x g
  · have := (of_finiteRank h.rank).1
    simp only [h.form_one C (h.exists_cosets C.2).choose_spec, SteinbergForms.Lam.smul_G]; fun_prop

theorem bounded (φ : h.form.range) : ∃ B, ∀ g, |φ.1 1 g| ≤ B := by
  obtain ⟨_, C, rfl⟩ := φ
  obtain ⟨⟨B, le⟩, t, sub⟩ := And.intro (of_finiteRank h.rank).2.1 (h.exists_cosets C.2)
  simp only [h.form_one C sub]
  exact ⟨_, fun g => norm_sum_le_of_le t fun q _ => norm_mul_le_of_le (α := ℝ) (le _) le_rfl⟩

theorem mem_columns (C g) : (fun y => h.form C 1 (update g a y)) ∈ columns K := by
  obtain ⟨t, sub⟩ := h.exists_cosets C.2
  simp only [h.form_one C sub, update_self, update_of_ne h.ne.symm, mul_comm (K _), ← sum_fn]
  exact sum_mem fun q _ => (columns K).smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)

theorem exists_columns (c) : ∃ f K, IsKernel f K ∧ ∀ (φ : h.form.range) g, (fun y => φ.1 1 (update g c y)) ∈ columns K := by
  obtain rfl | rfl := h.all c
  · exact ⟨_, _, h.toIsKernel, by rintro ⟨_, C, rfl⟩; exact h.mem_columns C⟩
  refine ⟨_, _, h.swap.toIsKernel, ?_⟩
  rintro ⟨_, C, rfl⟩ g
  convert h.swap.mem_columns ⟨C, locals_swap _ _ C.2⟩ g using 2
  exact tendsto_nhds_unique (by simpa only [h.poincare_swap C.2] using h.tendsto C _ _) (h.swap.tendsto ..)

theorem finite : FiniteDimensional ℝ h.form.range := by
  choose f K k mem using h.exists_columns
  choose s e using fun c => have := (k c).finite; exists_points (columns (K c))
  refine .of_injective (V₂ := Fintype.piFinset s → ℝ) (LinearMap.funLeft ℝ ℝ Subtype.val ∘ₗ .proj 1 ∘ₗ Submodule.subtype _) <|
    (injective_iff_map_eq_zero _).2 fun φ z => Subtype.ext ((h.isForm φ).eq_zero fun g => ?_)
  suffices ∀ (T : Finset ι) (g : ι → LeafGroup), (∀ c ∉ T, g c ∈ s c) → φ.1 1 g = 0 from this univ g (by simp)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun g p => congrFun z ⟨g, by simpa using p⟩
  | insert c T _ last =>
    intro g p
    simpa using e c _ (mem c φ g) (fun y q => last _ fun d z => by obtain rfl | e := eq_or_ne d c; exacts [by simpa, by simp [e, p, z]]) (g c)

theorem isModule : IsModule h.form.range := ⟨fun φ p => (h.isForm ⟨φ, p⟩).level, fun s _ ⟨C, e⟩ => ⟨_, e ▸ h.form_mean s C⟩⟩

theorem isHecke (j) : IsHecke ℓ fun k => h.isModule.op (j, k - 1) :=
  have := h.finite
  h.isModule.isHecke (h.isModule.exists_inner h.isForm j.1 j.2) fun φ e => Subtype.ext <| (h.isForm φ).eq_zero fun g => by
    obtain ⟨f, K, k, mem⟩ := h.exists_columns j.1
    have c := (h.isForm φ).const j.1 g (i := j.2) fun k => congrArg Subtype.val (e k)
    rw [← update_eq_self j.1 g, c]; simpa [c] using (k.mean_eq (mem φ g)).2

end IsPair

end SteinbergForms.Unitary.Building
